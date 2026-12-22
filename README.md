---
license: other
license_name: polyform-noncommercial-1.0.0-no-claude
license_link: LICENSE
---

# `formal-math` — Constructive Lean 4.36.0 Verification Corpus (`Init`-Core, Zero Mathlib, Zero `Classical.choice`)

[![License: PolyForm-NC-1.0.0 + No Claude](https://img.shields.io/badge/License-PolyForm--NC--1.0.0--NoClaude-red.svg)](LICENSE)

**Author:** David Tom Foss (`DT-Foss`)  
**Affiliation:** Wirkung Inc. (`wirku.ng`)  
**Contact / Commercial Licensing:** `david@wirku.ng`  
**License:** `PolyForm-Noncommercial-1.0.0` + **No Claude / Anthropic Exclusion** (`LicenseRef-PolyForm-NC-1.0.0-NoClaude`, see [`LICENSE`](LICENSE); EU DSM Directive 2019/790 Art. 4(3) TDM opt-out)  
**Monograph:** [`paper/Wirkung-Formal-Math.pdf`](paper/Wirkung-Formal-Math.pdf) (`16` pages, `5` standalone TikZ vector figures)  
**Zenodo Preprint DOI (CERN):** [`10.5281/zenodo.25182398`](https://doi.org/10.5281/zenodo.25182398)  
**Zenodo Archive DOI (CERN):** [`10.5281/zenodo.25182400`](https://doi.org/10.5281/zenodo.25182400)
**Authoritative Inventory:** [`CATALOG.json`](CATALOG.json) (`431` `.lean` files, `33,906` declarations, `17,918` theorems, `292` `#print axioms` audits, Merkle root `d96acba19b3f661c82b00a059d8d5e484673c5eaa871114e1c9882f0a7bfd508`)

`formal-math` consolidates **17 standalone Lean `v4.36.0` packages** built on Lean's core `Init` foundation (with `TR03`'s Ascon and Keccak-$\chi_5$ modules additionally importing Lean's bundled `Std` module; zero Mathlib, zero external Lake dependencies, zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, and zero `Classical.choice`). Every package passes `lake build`, `#print axioms` verification, `leanchecker --fresh`, and `leanchecker-paranoid --fresh`.

---

## 1. Structural Obstruction & Kernel Replay Guarantee

Floating-point evaluations, opaque external SAT/SMT verdicts (`native_decide` / `Lean.ofReduceBool`), and Mathlib-entangled classical chains (`Classical.choice`, `Real` completions) obscure or bypass independent kernel replay. Across this corpus, every claim is reduced to an explicit witness-and-soundness kernel derivation whose transitive axiom closure is bounded by `B = {propext, Quot.sound}` (`tr01..tr03, tr05..tr06, tr08..tr18`) or the empty axiom set `∅` (`tr19-prism-phase-seam`, `57` audited declarations).

---

## 2. Equivalence Genus & Verified 17-Package Inventory

| Package | Genus | Files | Lines | Theorems | Definitions | All Decl. | Audits | Scope |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `tr01-multilens` | IV | 2 | 183 | 8 | 4 | 13 | 7 | Finite pigeonhole obstruction (`2^84 -> Fin (2^63)`), disjoint mask isolation, superposition projection |
| `tr02-stabilizer-rank-t3` | I | 2 | 612 | 37 | 31 | 74 | 2 | Stabilizer orbit partition and lower bound `chi(|T>^{otimes 3}) >= 3` |
| `tr03-clean-xor-sboxes` | III | 7 | 634 | 95 | 69 | 170 | 22 | Clean-XOR / Clifford+T+M realizations for Ascon, Keccak-chi5, PRESENT, PRINCE, AES-GF(16) |
| `tr05-kagome-rational-sos` | II | 2 | 271 | 13 | 19 | 38 | 7 | Exact integer/rational Sum-of-Squares lower bound and dimer projection for 12-site Kagome |
| `tr06-constructive-rup-kernel` | II | 2 | 317 | 9 | 79 | 91 | 6 | Constructive Reverse Unit Propagation (RUP) checker, Tseitin `K4`, `PHP_{4,3}` |
| `tr08-stabilizer-rank-t4` | I | 13 | 5,618 | 583 | 648 | 1,236 | 8 | Exact stabilizer rank `chi(|T>^{otimes 4}) = 4` |
| `tr09-stabilizer-rank-t5` | I | 32 | 27,602 | 4,982 | 5,906 | 10,893 | 14 | 5-qubit stabilizer peeling, chart maps, orbit data, and lower bound `chi >= 5` |
| `tr10-exact-stabilizer-rank-t5-t6` | I | 35 | 21,711 | 1,278 | 1,157 | 2,446 | 6 | Exact stabilizer ranks `chi(|T>^{otimes 5}) = 6` and `chi(|T>^{otimes 6}) = 6` over `F_65537` / `Cyclo8Ring` |
| `tr11-ks3d-height2-minimum-31` | II | 54 | 3,814 | 1,272 | 1,241 | 2,529 | 20 | Exact minimum 31 and uniqueness of Conway-Kochen 31 in `[-2, 2]^3 \ {0}` up to `B_3` symmetry |
| `tr12-mm444-obstructions` | I | 176 | 14,078 | 3,059 | 4,382 | 7,454 | 25 | `<4,4,4>` matrix multiplication mod-4 lift obstructions across 6 Brent-47 seeds and 4,620,147 splits |
| `tr13-qutrit-qecc-records` | II | 45 | 4,906 | 3,538 | 68 | 3,617 | 13 | Pure ternary QECC records `[[26,3,9]]_3`, `[[30,4,10]]_3`, `[[30,3,10]]_3`, `[[31,4,10]]_3` |
| `tr14-qecc-eaqecc-records` | II | 28 | 7,523 | 1,440 | 566 | 2,018 | 28 | Binary and ternary QECC / EAQECC constructions and propagated code families |
| `tr15-clean-arx-aes` | III | 6 | 944 | 27 | 69 | 96 | 18 | BP32 (`128T`) / BP34 depth-4 (`136T`) / `194T` unitary AES S-box, `47T` `GF(16)` inv, Gidney adder, ARX trails |
| `tr16-endgames-ks-degroot-tensors-stabrank` | I & II | 7 | 2,528 | 158 | 126 | 304 | 24 | Peres-33 critical minimality, 246-split de Groote invariance, `J_3(H)`/`J_3(O)`/`O_s`/`<4,4,5>` ranks, `Z_8` rank |
| `tr17-unitary-aes191t-lrat` | III | 5 | 3,813 | 50 | 142 | 198 | 23 | `191T` (`199T` depth-7, `132T` Gidney) AES-8, Itoh-Tsujii tower, KATs, Nyberg `Char2Field`, `checkLRATNZ_sound` |
| `tr18-poly-norm-core` | II | 3 | 209 | 12 | 9 | 21 | 12 | Constructive Cauchy-Schwarz (`list_cauchy_schwarz_nat`), Horner `weightedSumAbs` bound, prime coprimality |
| `tr19-prism-phase-seam` | IV | 12 | 51,012 | 1,357 | 1,347 | 2,708 | 57 | Zero-axiom (`[]`) `15,625`-band Clifford phase field, `triA`/`triInv`, `rot1`/`wht8`, Phase-$\pi$ & `Ratchet` |
| **Total (17 packages)** | **I–IV** | **431** | **145,775** | **17,918** | **15,863** | **33,906** | **292** | `0` `sorry`, `0` `admit`, `0` `Classical.choice`, `17/17` `leanchecker-paranoid --fresh` |

---

## 3. Reproducible Verification

With Lean `v4.36.0` (`lean`, `lake`, `leanchecker`, `leanchecker-paranoid`) on `PATH`:

```sh
./verify_all.sh
```

The script runs the comment-stripped zero-sorry / zero-axiom / zero-Mathlib static audit across all `431` `.lean` files, executes `lake build`, runs `scripts/PrintAxioms.lean` (or `packages/tr19-prism-phase-seam/check.sh`), and replays every default target with `leanchecker --fresh` and `leanchecker-paranoid --fresh`. Continuous integration configuration resides in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml).

---

## 4. Citation & License

```bibtex
@misc{foss2026formalmath,
  author       = {Foss, David Tom},
  title        = {Wirkung Formal Math: Constructive Init-Core Lean 4.36.0 Verification Corpus},
  year         = {2026},
  organization = {Wirkung Inc.},
  url          = {https://github.com/wirkung-research/formal-math}
}
```

Licensed under **`PolyForm-Noncommercial-1.0.0`** + **No Claude / Anthropic Exclusion** (`LicenseRef-PolyForm-NC-1.0.0-NoClaude`, adapted from [`MITNC-1.0`](https://github.com/the-shop/mitnc); all rights reserved against Anthropic, PBC and its Affiliates, including EU DSM Directive 2019/790 Art. 4(3) TDM opt-out) — see [`LICENSE`](LICENSE). Commercial licensing and enterprise inquiries: **Wirkung Inc.** (`david@wirku.ng`).
