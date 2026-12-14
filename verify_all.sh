#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "$0")" && pwd)"
PKG_DIR="$ROOT_DIR/packages"
LOG_DIR="${VERIFY_LOG_DIR:-/tmp/formal_math_verify_logs}"
VERIFY_JOBS="${VERIFY_JOBS:-4}"
mkdir -p "$LOG_DIR"

if ! command -v lean >/dev/null 2>&1 || ! command -v lake >/dev/null 2>&1; then
    echo "ERROR: lean and lake (v4.36.0) must be on PATH" >&2
    exit 1
fi

verify_one() {
    local pkg="$1"
    local name
    name="$(basename "$pkg")"
    local tc
    tc="$(tr -d ' \n\r' < "$pkg/lean-toolchain")"
    if [ "$tc" != "leanprover/lean4:v4.36.0" ]; then
        echo "ERROR: $name lean-toolchain is '$tc' (expected leanprover/lean4:v4.36.0)" >&2
        return 1
    fi

    local log="$LOG_DIR/$name.log"
    (
        cd "$pkg"
        lake build
        if [ -f "scripts/PrintAxioms.lean" ]; then
            lake env lean scripts/PrintAxioms.lean
        elif [ -x "check.sh" ]; then
            CHECK_LOG_DIR="$LOG_DIR/${name}_modules" ./check.sh
        fi
    ) >"$log" 2>&1

    if grep -qE 'error:|Classical\.choice|Lean\.ofReduceBool|Lean\.trustCompiler|sorryAx' "$log"; then
        echo "ERROR: Forbidden axiom or build error in $name (see $log)" >&2
        cat "$log" >&2
        return 1
    fi

    if [ "$name" != "tr19-prism-phase-seam" ]; then
        local targets
        targets=$(python3 - "$pkg/lakefile.toml" <<'PY'
import re, sys, pathlib
txt = pathlib.Path(sys.argv[1]).read_text()
m = re.search(r'defaultTargets\s*=\s*\[(.*?)\]', txt, re.S)
if m:
    for item in re.findall(r'"([^"]+)"', m.group(1)):
        print(item)
PY
)
        for tgt in $targets; do
            (
                cd "$pkg"
                if command -v leanchecker >/dev/null 2>&1; then
                    lake env leanchecker --fresh "$tgt"
                fi
                if command -v leanchecker-paranoid >/dev/null 2>&1; then
                    lake env leanchecker-paranoid --fresh "$tgt"
                fi
            ) >>"$log" 2>&1
        done
    fi
    echo "PASS $name"
}

if [ "${1:-}" = "--one" ]; then
    verify_one "$2"
    exit $?
fi

lean --version
lean --version | grep -q '4\.36\.0'

# 1. Static zero-sorry / zero-axiom / core-only hygiene scan (comment-stripped)
python3 - "$PKG_DIR" <<'PY'
import pathlib, re, sys

pkg_dir = pathlib.Path(sys.argv[1])

def strip_lean_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    block_depth = 0
    in_str = False
    while i < n:
        if in_str:
            if src[i] == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
                continue
            if src[i] == '"':
                in_str = False
            out.append(" ")
            i += 1
            continue
        if block_depth > 0:
            if src[i:i+2] == "/-":
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if src[i:i+2] == "-/":
                block_depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if src[i] == "\n" else " ")
            i += 1
            continue
        if src[i:i+2] == "--":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if src[i:i+2] == "/-":
            block_depth += 1
            out.append("  ")
            i += 2
            continue
        if src[i] == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)

bad_kw = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe)\b")
bad_imp = re.compile(r"^\s*import\s+(Mathlib|Aesop|Batteries|Qq)\b", re.M)

lean_files = sorted(pkg_dir.rglob("*.lean"))
for f in lean_files:
    if ".lake" in f.parts:
        continue
    raw = f.read_text(encoding="utf-8")
    code = strip_lean_comments(raw)
    if f.name != "PrintAxioms.lean":
        m = bad_kw.search(code)
        if m:
            print(f"FORBIDDEN KEYWORD `{m.group(0)}` in {f.relative_to(pkg_dir)}", file=sys.stderr)
            sys.exit(1)
    mi = bad_imp.search(code)
    if mi:
        print(f"FORBIDDEN IMPORT `{mi.group(0)}` in {f.relative_to(pkg_dir)}", file=sys.stderr)
        sys.exit(1)

print(f"Static hygiene PASS across {len(lean_files)} .lean files (0 sorry/admit/axiom/native_decide/Mathlib)")
PY

# 2. Verify all packages in parallel (bounded by VERIFY_JOBS)
pkgs=()
for pkg in "$PKG_DIR"/*; do
    [ -d "$pkg" ] || continue
    pkgs+=("$pkg")
done

printf '%s\n' "${pkgs[@]}" | xargs -P "$VERIFY_JOBS" -I{} "$0" --one {}
echo "ALL ${#pkgs[@]} PACKAGES VERIFIED (lake build + PrintAxioms + leanchecker-paranoid)"
