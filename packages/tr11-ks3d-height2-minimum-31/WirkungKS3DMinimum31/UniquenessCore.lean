-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Grid
import WirkungKS3DMinimum31.CK31

namespace Wirkung.KS3DMinimum31.Cube

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- Thirty additional minimal colouring covers extending `cs` (165 covers) to
    195 total covers, eliminating all 144 colourable 31-ray subsets of the
    49-ray height-2 integer cube that survive `cs`. -/
def extraCovers : Array Cover := #[⟨[24, 34, 47], [8, 9, 13, 14, 16, 33, 35, 36, 37, 38, 40, 41, 43, 45]⟩, ⟨[25, 34, 46], [0, 3, 4, 5, 10, 12, 15, 17, 21, 22, 27, 31, 37, 39]⟩, ⟨[29, 34, 45], [8, 9, 18, 19, 21, 33, 35, 36, 38, 40, 41, 42, 43, 47]⟩, ⟨[30, 34, 48], [0, 2, 4, 5, 10, 12, 16, 17, 20, 22, 26, 32, 42, 44]⟩, ⟨[21, 36, 45], [0, 2, 4, 6, 9, 11, 12, 14, 16, 22, 24, 26, 32, 38]⟩, ⟨[25, 36, 48], [1, 2, 4, 6, 13, 14, 16, 23, 24, 26, 28, 30, 32, 45]⟩, ⟨[29, 33, 47], [0, 3, 4, 5, 9, 11, 16, 17, 19, 21, 27, 31, 41, 43]⟩, ⟨[23, 36], [8, 10, 12, 13, 15, 17, 25, 27, 34, 35, 37, 39, 42, 44, 46]⟩, ⟨[22, 35, 46], [8, 10, 18, 20, 30, 33, 34, 37, 39, 40, 41, 42, 44, 48]⟩, ⟨[17, 35, 47], [1, 3, 6, 7, 13, 15, 23, 24, 25, 27, 29, 31, 37, 46]⟩, ⟨[22, 37, 46], [0, 3, 5, 7, 10, 11, 12, 15, 17, 21, 25, 27, 31, 39]⟩, ⟨[24, 37, 47], [1, 3, 5, 7, 13, 15, 17, 23, 25, 27, 28, 29, 31, 46]⟩, ⟨[23, 37], [8, 9, 11, 13, 14, 16, 24, 26, 33, 35, 36, 38, 41, 43, 45]⟩, ⟨[21, 35, 45], [8, 9, 18, 19, 29, 33, 34, 36, 38, 40, 41, 42, 43, 47]⟩, ⟨[16, 35, 48], [1, 2, 6, 7, 13, 14, 23, 24, 25, 26, 30, 32, 36, 45]⟩, ⟨[7, 37, 46], [0, 3, 5, 10, 11, 12, 15, 17, 21, 22, 25, 27, 31, 39]⟩, ⟨[6, 37, 47], [1, 3, 7, 13, 15, 17, 23, 24, 25, 27, 28, 29, 31, 46]⟩, ⟨[5, 37, 47], [1, 3, 7, 13, 15, 17, 23, 24, 25, 27, 28, 29, 31, 46]⟩, ⟨[12, 37], [8, 10, 18, 20, 22, 28, 30, 32, 34, 40, 41, 42, 44, 47, 48]⟩, ⟨[16, 41, 47], [0, 3, 5, 7, 9, 11, 12, 17, 19, 21, 27, 29, 31, 43]⟩, ⟨[30, 41, 46], [1, 3, 5, 7, 18, 19, 21, 23, 25, 27, 28, 29, 31, 47]⟩, ⟨[24, 33, 45], [0, 2, 4, 5, 9, 11, 14, 16, 21, 22, 26, 32, 36, 38]⟩, ⟨[7, 41, 47], [0, 3, 5, 9, 11, 12, 16, 17, 19, 21, 27, 29, 31, 43]⟩, ⟨[22, 40, 45], [1, 2, 6, 7, 18, 20, 24, 26, 28, 29, 30, 32, 42, 48]⟩, ⟨[17, 42, 48], [0, 2, 4, 6, 10, 11, 12, 16, 20, 22, 26, 30, 32, 44]⟩, ⟨[29, 42, 45], [1, 2, 4, 6, 18, 20, 22, 23, 24, 26, 28, 30, 32, 48]⟩, ⟨[21, 40, 46], [1, 3, 6, 7, 18, 19, 25, 27, 28, 29, 30, 31, 41, 47]⟩, ⟨[6, 42, 48], [0, 2, 4, 10, 11, 12, 16, 17, 20, 22, 26, 30, 32, 44]⟩, ⟨[5, 42, 48], [0, 2, 4, 10, 11, 12, 16, 17, 20, 22, 26, 30, 32, 44]⟩, ⟨[12, 42], [8, 10, 13, 15, 17, 23, 25, 27, 34, 35, 36, 37, 39, 45, 46]⟩]

/-- Combined 195-cover array (`cs ++ extraCovers`). -/
def ucs : Array Cover := cs ++ extraCovers

/-- Explicit signed coordinate symmetries in the hyperoctahedral group `B_3`
    generating the 6 copies of Conway-Kochen 31 inside `[-2, 2]^3 \ {0}`. -/
def b3Sym : Fin 6 → Ray → Ray
  | ⟨0, _⟩, (x, y, z) => (x, y, z)
  | ⟨1, _⟩, (x, y, z) => (x, y, -z)
  | ⟨2, _⟩, (x, y, z) => (x, z, y)
  | ⟨3, _⟩, (x, y, z) => (x, -z, y)
  | ⟨4, _⟩, (x, y, z) => (y, x, z)
  | ⟨5, _⟩, (x, y, z) => (y, x, -z)

/-- Each `b3Sym k` is an orthogonal transformation of `ℤ^3` (preserves dot product). -/
theorem b3Sym_orthogonal (k : Fin 6) (u v : Ray) :
    dot (b3Sym k u) (b3Sym k v) = dot u v := by
  rcases u with ⟨ux, uy, uz⟩
  rcases v with ⟨vx, vy, vz⟩
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => simp [b3Sym, dot, Int.neg_mul_neg]
  | ⟨2, _⟩ => simp [b3Sym, dot]; omega
  | ⟨3, _⟩ => simp [b3Sym, dot, Int.neg_mul_neg]; omega
  | ⟨4, _⟩ => simp [b3Sym, dot]; omega
  | ⟨5, _⟩ => simp [b3Sym, dot, Int.neg_mul_neg]; omega

/-- The 6 explicit 18-ray deletion lists (complements of the 6 `B_3`-copies of
    Conway-Kochen 31 inside the 49-ray cube `Cube.rays`). -/
def ck31Del : Fin 6 → List Nat
  | ⟨0, _⟩ => [12, 17, 22, 26, 27, 31, 32, 33, 36, 38, 39, 41, 43, 44, 45, 46, 47, 48]
  | ⟨1, _⟩ => [11, 16, 21, 26, 27, 31, 32, 34, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48]
  | ⟨2, _⟩ => [26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 43, 44, 45, 46, 47, 48]
  | ⟨3, _⟩ => [23, 24, 25, 26, 27, 31, 32, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48]
  | ⟨4, _⟩ => [5, 6, 17, 21, 24, 26, 27, 30, 31, 32, 38, 39, 43, 44, 45, 46, 47, 48]
  | ⟨5, _⟩ => [4, 7, 16, 22, 25, 26, 27, 29, 31, 32, 38, 39, 43, 44, 45, 46, 47, 48]

/-- Explicit index embedding of `CK31.rays` into `Cube.rays` under `b3Sym k`. -/
def ck31Map : Fin 6 → Array Nat
  | ⟨0, _⟩ => #[30, 28, 6, 29, 1, 24, 7, 23, 25, 3, 13, 15, 21, 5, 11, 0, 16, 4, 2, 37, 35, 34, 8, 42, 40, 18, 10, 20, 14, 9, 19]
  | ⟨1, _⟩ => #[29, 28, 7, 30, 1, 25, 6, 23, 24, 2, 13, 14, 22, 4, 12, 0, 17, 5, 3, 36, 35, 33, 8, 41, 40, 18, 9, 19, 15, 10, 20]
  | ⟨2, _⟩ => #[22, 12, 4, 17, 0, 16, 5, 11, 21, 3, 9, 19, 25, 7, 23, 1, 24, 6, 2, 41, 33, 40, 8, 42, 34, 10, 18, 20, 14, 13, 15]
  | ⟨3, _⟩ => #[17, 12, 5, 22, 0, 21, 4, 11, 16, 2, 9, 14, 30, 6, 28, 1, 29, 7, 3, 36, 33, 35, 8, 37, 34, 10, 13, 15, 19, 18, 20]
  | ⟨4, _⟩ => #[41, 40, 33, 42, 8, 36, 34, 35, 37, 10, 13, 15, 22, 12, 4, 0, 16, 11, 9, 25, 23, 7, 1, 29, 28, 18, 3, 19, 14, 2, 20]
  | ⟨5, _⟩ => #[42, 40, 34, 41, 8, 37, 33, 35, 36, 9, 13, 14, 21, 11, 5, 0, 17, 12, 10, 24, 23, 6, 1, 30, 28, 18, 2, 20, 15, 3, 19]

/-- All 6 deletion lists have length 18 (31 surviving rays), are pairwise distinct,
    and for every `k : Fin 6`, `ck31Map k` maps `CK31.rays` bijectively onto the
    31 surviving rays of `Cube.rays` with `parallel (b3Sym k (CK31.rays[j])) (vec (ck31Map k)[j])`. -/
theorem ck31Orbit_geometry :
    (∀ k : Fin 6, (ck31Del k).length = 18) ∧
    (∀ k : Fin 6, ((List.range 49).filter (fun x => !((ck31Del k).contains x))).length = 31) ∧
    (∀ k₁ k₂ : Fin 6, k₁ ≠ k₂ → ck31Del k₁ ≠ ck31Del k₂) ∧
    (∀ k : Fin 6,
      (List.range 31).all (fun j =>
        let idx := (ck31Map k)[j]?.getD 0
        idx < 49 && !((ck31Del k).contains idx) &&
        parallel (b3Sym k (CK31.rays[j]?.getD (0, 0, 0))) (vec idx)) = true) ∧
    (∀ k : Fin 6,
      (List.range 49).all (fun i =>
        (ck31Del k).contains i || (ck31Map k).toList.contains i) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k; match k with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
  · intro k; match k with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
  · intro k₁ k₂ h
    match k₁, k₂ with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨4, _⟩ | ⟨5, _⟩, ⟨5, _⟩ => exact absurd rfl h
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩ | ⟨0, _⟩, ⟨4, _⟩ | ⟨0, _⟩, ⟨5, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩ | ⟨1, _⟩, ⟨4, _⟩ | ⟨1, _⟩, ⟨5, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩ | ⟨2, _⟩, ⟨4, _⟩ | ⟨2, _⟩, ⟨5, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨4, _⟩ | ⟨3, _⟩, ⟨5, _⟩
    | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨2, _⟩ | ⟨4, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨5, _⟩
    | ⟨5, _⟩, ⟨0, _⟩ | ⟨5, _⟩, ⟨1, _⟩ | ⟨5, _⟩, ⟨2, _⟩ | ⟨5, _⟩, ⟨3, _⟩ | ⟨5, _⟩, ⟨4, _⟩ => intro heq; cases heq
  · intro k; match k with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
  · intro k; match k with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl

/-- Boolean check that every orthogonality constraint in `CK31Refutation.originalCNF` maps under
    `ck31Map k` to a surviving constraint in `Cube.table` (with none of its vertices deleted). -/
def sort2 (a b : Nat) : List Nat := if a < b then [a, b] else [b, a]

def sort3 (a b c : Nat) : List Nat :=
  if a < b then
    if b < c then [a, b, c] else if a < c then [a, c, b] else [c, a, b]
  else
    if a < c then [b, a, c] else if b < c then [b, c, a] else [c, b, a]

def tableArr : Array Context := table.toArray

def ck31TableIdx : Fin 6 → Array Nat
  | ⟨0, _⟩ => #[110, 53, 149, 72, 8, 145, 143, 58, 49, 56, 46, 148, 80, 105, 16, 0, 21, 12, 15, 13, 52, 131, 79, 119, 62, 42, 61, 6, 128, 126, 45, 132, 122, 71, 22, 33, 41, 36, 34, 98, 3, 93, 96, 94, 107, 25, 109, 67, 124, 121, 51, 84, 83, 85, 10, 2, 11, 5, 113, 112, 44, 31, 24, 27, 120, 106, 104, 75, 66, 77, 69, 68, 9, 50, 76, 17, 1, 14, 78, 43, 7, 70, 23, 35, 97, 4, 108, 28]
  | ⟨1, _⟩ => #[105, 46, 148, 80, 8, 144, 143, 63, 42, 61, 53, 149, 72, 110, 18, 0, 20, 12, 13, 15, 45, 132, 71, 122, 57, 49, 56, 6, 127, 126, 52, 131, 119, 79, 22, 24, 32, 27, 25, 99, 3, 93, 94, 96, 102, 34, 104, 75, 125, 118, 44, 89, 88, 90, 10, 2, 11, 5, 115, 114, 51, 40, 33, 36, 123, 111, 109, 67, 66, 69, 77, 76, 9, 43, 68, 19, 1, 14, 70, 50, 7, 78, 23, 26, 95, 4, 103, 37]
  | ⟨2, _⟩ => #[118, 63, 125, 99, 18, 90, 88, 45, 42, 44, 57, 115, 114, 102, 6, 0, 11, 2, 5, 3, 62, 113, 112, 107, 52, 49, 51, 16, 85, 83, 58, 124, 121, 98, 22, 33, 41, 36, 34, 71, 13, 66, 69, 67, 119, 27, 77, 94, 132, 122, 61, 127, 126, 128, 20, 12, 21, 15, 131, 79, 56, 32, 24, 25, 111, 106, 75, 104, 93, 109, 96, 95, 19, 43, 103, 7, 1, 4, 108, 50, 17, 97, 23, 35, 70, 14, 78, 26]
  | ⟨3, _⟩ => #[102, 57, 115, 114, 18, 89, 88, 53, 49, 51, 63, 125, 99, 118, 8, 0, 10, 2, 3, 5, 58, 124, 98, 121, 46, 42, 44, 16, 84, 83, 62, 113, 107, 112, 22, 24, 31, 25, 27, 72, 13, 66, 67, 69, 105, 34, 75, 104, 149, 110, 56, 144, 143, 145, 20, 12, 21, 15, 148, 80, 61, 40, 33, 36, 123, 120, 77, 94, 93, 96, 109, 103, 19, 50, 95, 9, 1, 4, 97, 43, 17, 108, 23, 28, 68, 14, 76, 37]
  | ⟨4, _⟩ => #[111, 90, 127, 32, 11, 132, 126, 125, 88, 20, 85, 128, 41, 106, 44, 2, 61, 12, 33, 24, 89, 144, 40, 123, 113, 83, 21, 10, 148, 143, 84, 145, 120, 31, 66, 15, 80, 77, 75, 99, 3, 93, 94, 96, 107, 67, 109, 25, 63, 118, 18, 45, 42, 46, 6, 0, 8, 5, 62, 112, 16, 71, 13, 69, 122, 105, 104, 34, 22, 36, 27, 26, 7, 19, 35, 43, 1, 23, 37, 17, 9, 28, 14, 76, 95, 4, 108, 70]
  | ⟨5, _⟩ => #[106, 85, 128, 41, 11, 131, 126, 124, 83, 21, 90, 127, 32, 111, 51, 2, 56, 12, 24, 33, 84, 145, 31, 120, 115, 88, 20, 10, 149, 143, 89, 144, 123, 40, 66, 13, 72, 69, 67, 98, 3, 93, 96, 94, 102, 75, 104, 34, 58, 121, 16, 52, 49, 53, 6, 0, 8, 5, 57, 114, 18, 79, 15, 77, 119, 110, 109, 25, 22, 27, 36, 35, 7, 17, 26, 50, 1, 23, 28, 19, 9, 37, 14, 68, 97, 4, 103, 78]

/-- O(1)-indexed check that every clause of `CK31Refutation.originalCNF` maps under
    `ck31Map k` to a surviving entry of `Cube.tableArr`. -/
def mapsConstraints (k : Fin 6) : Bool :=
  let mp := ck31Map k
  let del := ck31Del k
  let idxs := ck31TableIdx k
  (List.range CK31Refutation.originalCNF.size).all fun ci =>
    let c := CK31Refutation.originalCNF[ci]?.getD []
    let tidx := idxs[ci]?.getD 0
    tidx < tableArr.size &&
    match c with
    | [(i, false), (j, false)] =>
      let a := mp[i - 1]?.getD 0
      let b := mp[j - 1]?.getD 0
      !(del.contains a) && !(del.contains b) &&
      (tableArr[tidx]?.getD ([], false) == (sort2 a b, false))
    | [(i, true), (j, true), (l, true)] =>
      let a := mp[i - 1]?.getD 0
      let b := mp[j - 1]?.getD 0
      let d := mp[l - 1]?.getD 0
      !(del.contains a) && !(del.contains b) && !(del.contains d) &&
      (tableArr[tidx]?.getD ([], false) == (sort3 a b d, true))
    | _ => false

theorem mapsConstraints_ok (k : Fin 6) : mapsConstraints k = true := by
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl

private theorem tableArr_mem {tidx : Nat} {c : Context}
    (hlt : tidx < tableArr.size) (heq : (tableArr[tidx]?.getD ([], false) == c) = true) :
    c ∈ constraints := by
  haveI : LawfulBEq Nat := { rfl := decide_eq_true rfl, eq_of_beq := of_decide_eq_true }
  haveI : LawfulBEq (List Nat) := inferInstance
  haveI : LawfulBEq Context := inferInstance
  have h1 : tableArr[tidx] = c := by
    have hget : tableArr[tidx]? = some tableArr[tidx] := Array.getElem?_eq_getElem hlt
    rw [hget] at heq
    exact eq_of_beq heq
  rw [← tableExact, ← h1]
  have hmem : tableArr[tidx] ∈ tableArr.toList := Array.getElem_mem_toList hlt
  simp [tableArr]

private theorem not_eq_true_false {b : Bool} (h : (!b) = true) : b = false := by
  cases b
  · rfl
  · cases h

private theorem checkPair {del paint : Nat → Bool} {tidx a b : Nat}
    (hleg : legal del paint) (hlt : tidx < tableArr.size)
    (ht : (tableArr[tidx]?.getD ([], false) == ([a, b], false)) = true)
    (ha : del a = false) (hb : del b = false) :
    (paint a == false) = true ∨ (paint b == false) = true := by
  have hs := hleg _ (tableArr_mem hlt ht)
  simp only [satisfies, List.any_cons, List.any_nil, Bool.or_false, ha, hb, Bool.false_or] at hs
  exact Bool.or_eq_true_iff.mp hs

private theorem checkPairSorted {del paint : Nat → Bool} {tidx a b : Nat}
    (hleg : legal del paint) (hlt : tidx < tableArr.size)
    (ht : (tableArr[tidx]?.getD ([], false) == (sort2 a b, false)) = true)
    (ha : del a = false) (hb : del b = false) :
    ((paint a == false) || (paint b == false)) = true := by
  unfold sort2 at ht
  cases h1 : decide (a < b) with
  | true =>
    have hlt1 : a < b := of_decide_eq_true h1
    simp only [hlt1, ↓reduceIte] at ht
    exact Bool.or_eq_true_iff.mpr (checkPair hleg hlt ht ha hb)
  | false =>
    have hge1 : ¬ (a < b) := of_decide_eq_false h1
    simp only [hge1, ↓reduceIte] at ht
    rcases checkPair hleg hlt ht hb ha with h | h
    · exact Bool.or_eq_true_iff.mpr (Or.inr h)
    · exact Bool.or_eq_true_iff.mpr (Or.inl h)

private theorem checkTriple {del paint : Nat → Bool} {tidx a b d : Nat}
    (hleg : legal del paint) (hlt : tidx < tableArr.size)
    (ht : (tableArr[tidx]?.getD ([], false) == ([a, b, d], true)) = true)
    (ha : del a = false) (hb : del b = false) (hd : del d = false) :
    (paint a == true) = true ∨ (paint b == true) = true ∨ (paint d == true) = true := by
  have hs := hleg _ (tableArr_mem hlt ht)
  simp only [satisfies, List.any_cons, List.any_nil, Bool.or_false, ha, hb, hd, Bool.false_or] at hs
  rcases Bool.or_eq_true_iff.mp hs with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (Bool.or_eq_true_iff.mp h2)

private theorem checkTripleSorted {del paint : Nat → Bool} {tidx a b d : Nat}
    (hleg : legal del paint) (hlt : tidx < tableArr.size)
    (ht : (tableArr[tidx]?.getD ([], false) == (sort3 a b d, true)) = true)
    (ha : del a = false) (hb : del b = false) (hd : del d = false) :
    ((paint a == true) || ((paint b == true) || (paint d == true))) = true := by
  have finish : ∀ {p q r : Bool}, (p = true ∨ q = true ∨ r = true) → (p || (q || r)) = true := by
    intro p q r hor
    rcases hor with h | h | h
    · exact Bool.or_eq_true_iff.mpr (Or.inl h)
    · exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.or_eq_true_iff.mpr (Or.inl h)))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.or_eq_true_iff.mpr (Or.inr h)))
  apply finish
  unfold sort3 at ht
  cases h1 : decide (a < b) with
  | true =>
    simp only [of_decide_eq_true h1, ↓reduceIte] at ht
    cases h2 : decide (b < d) with
    | true =>
      simp only [of_decide_eq_true h2, ↓reduceIte] at ht
      exact checkTriple hleg hlt ht ha hb hd
    | false =>
      simp only [of_decide_eq_false h2, ↓reduceIte] at ht
      cases h3 : decide (a < d) with
      | true =>
        simp only [of_decide_eq_true h3, ↓reduceIte] at ht
        rcases checkTriple hleg hlt ht ha hd hb with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      | false =>
        simp only [of_decide_eq_false h3, ↓reduceIte] at ht
        rcases checkTriple hleg hlt ht hd ha hb with h | h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
  | false =>
    simp only [of_decide_eq_false h1, ↓reduceIte] at ht
    cases h2 : decide (a < d) with
    | true =>
      simp only [of_decide_eq_true h2, ↓reduceIte] at ht
      rcases checkTriple hleg hlt ht hb ha hd with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    | false =>
      simp only [of_decide_eq_false h2, ↓reduceIte] at ht
      cases h3 : decide (b < d) with
      | true =>
        simp only [of_decide_eq_true h3, ↓reduceIte] at ht
        rcases checkTriple hleg hlt ht hb hd ha with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      | false =>
        simp only [of_decide_eq_false h3, ↓reduceIte] at ht
        rcases checkTriple hleg hlt ht hd hb ha with h | h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h

/-- Every one of the 6 `B_3`-copies of Conway-Kochen 31 in `Cube.rays` admits no
    legal Kochen-Specker colouring (pulled back directly to `CK31.noColouring`). -/
theorem ck31Orbit_uncolourable (k : Fin 6) (paint : Nat → Bool) :
    ¬ legal (ck31Del k).contains paint := by
  intro hleg
  apply CK31Refutation.unsatisfiable (fun j => paint ((ck31Map k)[j - 1]?.getD 0))
  intro ci
  have hci : ci.1 ∈ List.range CK31Refutation.originalCNF.size := List.mem_range.mpr ci.2
  have hm := List.all_eq_true.mp (mapsConstraints_ok k) ci.1 hci
  dsimp only at hm
  obtain ⟨hltb, hmatch⟩ := Bool.and_eq_true_iff.mp hm
  have hlt : (ck31TableIdx k)[ci.1]?.getD 0 < tableArr.size := of_decide_eq_true hltb
  have hget : CK31Refutation.originalCNF[ci.1]? = some CK31Refutation.originalCNF[ci.1] :=
    Array.getElem?_eq_getElem ci.2
  rw [hget] at hmatch
  dsimp only [Option.getD] at hmatch
  generalize hc : CK31Refutation.originalCNF[ci.1] = c at hmatch ⊢
  match c with
  | [(i, false), (j, false)] =>
    dsimp only at hmatch
    obtain ⟨hab, htab⟩ := Bool.and_eq_true_iff.mp hmatch
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
    simp only [Rup.sat, Rup.eval, List.any_cons, List.any_nil, Bool.or_false]
    exact checkPairSorted hleg hlt htab (not_eq_true_false ha) (not_eq_true_false hb)
  | [(i, true), (j, true), (l, true)] =>
    dsimp only at hmatch
    obtain ⟨habd, htab⟩ := Bool.and_eq_true_iff.mp hmatch
    obtain ⟨hab, hd⟩ := Bool.and_eq_true_iff.mp habd
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
    simp only [Rup.sat, Rup.eval, List.any_cons, List.any_nil, Bool.or_false]
    exact checkTripleSorted hleg hlt htab (not_eq_true_false ha) (not_eq_true_false hb) (not_eq_true_false hd)
  | [] => simp at hmatch
  | [_] => simp at hmatch
  | [(_, true), _] => simp at hmatch
  | [(_, false), (_, true)] => simp at hmatch
  | [(_, false), _, _] => simp at hmatch
  | [(_, true), (_, false), _] => simp at hmatch
  | [(_, true), (_, true), (_, false)] => simp at hmatch
  | _ :: _ :: _ :: _ :: _ => simp at hmatch

/-- Classification decision tree for exact-18 deletions (`31` surviving rays). -/
inductive UTree where
  | short
  | witness (i : Nat)
  | orbit (k : Fin 6)
  | split (x : Nat) (ko yes : UTree)

def urun (avail gone : List Nat) (need : Nat) : UTree → Bool
  | .short => decide (avail.length < need)
  | .witness i => i < ucs.size && (ucs[i]?.getD default).missing.all (fun v => gone.contains v)
  | .orbit k =>
      decide (need = 0) &&
      (ck31Del k).all (fun v => gone.contains v) &&
      gone.all (fun v => (ck31Del k).contains v)
  | .split x a b =>
      avail.contains x &&
      urun (takeOut x avail) gone need a &&
      urun (takeOut x avail) (x :: gone) (need - 1) b

private theorem mem_takeOut_of_ne {x v : Nat} {xs : List Nat} (hv : v ∈ xs) (hne : v ≠ x) :
    v ∈ takeOut x xs := by
  induction xs with
  | nil => cases hv
  | cons y ys ih =>
    rcases List.mem_cons.mp hv with rfl | hmem
    · unfold takeOut
      simp only [hne.symm, ↓reduceIte]
      exact List.mem_cons.mpr (Or.inl rfl)
    · unfold takeOut
      cases heq : decide (x = y) with
      | true =>
        simp only [of_decide_eq_true heq, ↓reduceIte]
        exact hmem
      | false =>
        simp only [of_decide_eq_false heq, ↓reduceIte]
        exact List.mem_cons.mpr (Or.inr (ih hmem))

private theorem length_filter_zero_false (del : Nat → Bool) :
    ∀ (xs : List Nat), (xs.filter del).length = 0 → ∀ v ∈ xs, del v = false
  | [], _, _, hv => nomatch hv
  | y :: ys, h, v, hv => by
    cases ey : del y with
    | true =>
      simp only [List.filter, ey, List.length_cons] at h
      exact absurd h (Nat.succ_ne_zero _)
    | false =>
      simp only [List.filter, ey] at h
      rcases List.mem_cons.mp hv with rfl | hmem
      · exact ey
      · exact length_filter_zero_false del ys h v hmem

theorem usound (tree : UTree) (avail gone : List Nat) (need : Nat)
    (ok : urun avail gone need tree = true) (del : Nat → Bool)
    (known : ∀ v ∈ gone, del v = true)
    (cov : ∀ v < 49, del v = true → v ∈ avail ∨ v ∈ gone)
    (exactNeed : (avail.filter del).length = need) :
    (∃ i : Fin ucs.size, ∀ v ∈ ucs[i].missing, del v = true) ∨
    (∃ k : Fin 6, ∀ v < 49, del v = (ck31Del k).contains v) := by
  induction tree generalizing avail gone need with
  | short =>
    simp [urun] at ok
    have := List.length_filter_le del avail
    exfalso; omega
  | witness i =>
    obtain ⟨hi, h⟩ := Bool.and_eq_true_iff.mp ok
    have hlt : i < ucs.size := of_decide_eq_true hi
    refine Or.inl ⟨⟨i, hlt⟩, ?_⟩
    intro v hv
    have t := List.all_eq_true.mp h v (by simpa [hlt] using hv)
    exact known v (containsMem t)
  | orbit k =>
    obtain ⟨h1, hsub2⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hn0, hsub1⟩ := Bool.and_eq_true_iff.mp h1
    have hzero : need = 0 := of_decide_eq_true hn0
    have hallFalse := length_filter_zero_false del avail (hzero ▸ exactNeed)
    refine Or.inr ⟨k, ?_⟩
    intro v hv49
    cases ed : del v with
    | true =>
      have hmem : v ∈ gone := by
        rcases cov v hv49 ed with ha | hg
        · exact absurd (hallFalse v ha) (by simp [ed])
        · exact hg
      exact (List.all_eq_true.mp hsub2 v hmem).symm
    | false =>
      cases ec : (ck31Del k).contains v with
      | false => rfl
      | true =>
        have hmem : v ∈ ck31Del k := containsMem ec
        have hg : v ∈ gone := containsMem (List.all_eq_true.mp hsub1 v hmem)
        exact absurd (known v hg) (by simp [ed])
  | split x a b ia ib =>
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hx, pass⟩ := Bool.and_eq_true_iff.mp left
    have count := eraseCount del x avail (containsMem hx)
    cases e : del x with
    | false =>
      simp [e] at count
      apply ia (takeOut x avail) gone need pass known _ (by omega)
      intro v hv49 hdv
      rcases cov v hv49 hdv with ha | hg
      · have hne : v ≠ x := by intro heq; subst heq; simp [e] at hdv
        exact Or.inl (mem_takeOut_of_ne ha hne)
      · exact Or.inr hg
    | true =>
      simp [e] at count
      apply ib (takeOut x avail) (x :: gone) (need - 1) right _ _ (by omega)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hold
        · exact e
        · exact known v hold
      · intro v hv49 hdv
        cases heq : decide (v = x) with
        | true =>
          exact Or.inr (List.mem_cons.mpr (Or.inl (of_decide_eq_true heq)))
        | false =>
          rcases cov v hv49 hdv with ha | hg
          · exact Or.inl (mem_takeOut_of_ne ha (of_decide_eq_false heq))
          · exact Or.inr (List.mem_cons.mpr (Or.inr hg))

private theorem egood0 : valid ⟨[24, 34, 47], [8, 9, 13, 14, 16, 33, 35, 36, 37, 38, 40, 41, 43, 45]⟩ = true := by decide
private theorem egood1 : valid ⟨[25, 34, 46], [0, 3, 4, 5, 10, 12, 15, 17, 21, 22, 27, 31, 37, 39]⟩ = true := by decide
private theorem egood2 : valid ⟨[29, 34, 45], [8, 9, 18, 19, 21, 33, 35, 36, 38, 40, 41, 42, 43, 47]⟩ = true := by decide
private theorem egood3 : valid ⟨[30, 34, 48], [0, 2, 4, 5, 10, 12, 16, 17, 20, 22, 26, 32, 42, 44]⟩ = true := by decide
private theorem egood4 : valid ⟨[21, 36, 45], [0, 2, 4, 6, 9, 11, 12, 14, 16, 22, 24, 26, 32, 38]⟩ = true := by decide
private theorem egood5 : valid ⟨[25, 36, 48], [1, 2, 4, 6, 13, 14, 16, 23, 24, 26, 28, 30, 32, 45]⟩ = true := by decide
private theorem egood6 : valid ⟨[29, 33, 47], [0, 3, 4, 5, 9, 11, 16, 17, 19, 21, 27, 31, 41, 43]⟩ = true := by decide
private theorem egood7 : valid ⟨[23, 36], [8, 10, 12, 13, 15, 17, 25, 27, 34, 35, 37, 39, 42, 44, 46]⟩ = true := by decide
private theorem egood8 : valid ⟨[22, 35, 46], [8, 10, 18, 20, 30, 33, 34, 37, 39, 40, 41, 42, 44, 48]⟩ = true := by decide
private theorem egood9 : valid ⟨[17, 35, 47], [1, 3, 6, 7, 13, 15, 23, 24, 25, 27, 29, 31, 37, 46]⟩ = true := by decide
private theorem egood10 : valid ⟨[22, 37, 46], [0, 3, 5, 7, 10, 11, 12, 15, 17, 21, 25, 27, 31, 39]⟩ = true := by decide
private theorem egood11 : valid ⟨[24, 37, 47], [1, 3, 5, 7, 13, 15, 17, 23, 25, 27, 28, 29, 31, 46]⟩ = true := by decide
private theorem egood12 : valid ⟨[23, 37], [8, 9, 11, 13, 14, 16, 24, 26, 33, 35, 36, 38, 41, 43, 45]⟩ = true := by decide
private theorem egood13 : valid ⟨[21, 35, 45], [8, 9, 18, 19, 29, 33, 34, 36, 38, 40, 41, 42, 43, 47]⟩ = true := by decide
private theorem egood14 : valid ⟨[16, 35, 48], [1, 2, 6, 7, 13, 14, 23, 24, 25, 26, 30, 32, 36, 45]⟩ = true := by decide
private theorem egood15 : valid ⟨[7, 37, 46], [0, 3, 5, 10, 11, 12, 15, 17, 21, 22, 25, 27, 31, 39]⟩ = true := by decide
private theorem egood16 : valid ⟨[6, 37, 47], [1, 3, 7, 13, 15, 17, 23, 24, 25, 27, 28, 29, 31, 46]⟩ = true := by decide
private theorem egood17 : valid ⟨[5, 37, 47], [1, 3, 7, 13, 15, 17, 23, 24, 25, 27, 28, 29, 31, 46]⟩ = true := by decide
private theorem egood18 : valid ⟨[12, 37], [8, 10, 18, 20, 22, 28, 30, 32, 34, 40, 41, 42, 44, 47, 48]⟩ = true := by decide
private theorem egood19 : valid ⟨[16, 41, 47], [0, 3, 5, 7, 9, 11, 12, 17, 19, 21, 27, 29, 31, 43]⟩ = true := by decide
private theorem egood20 : valid ⟨[30, 41, 46], [1, 3, 5, 7, 18, 19, 21, 23, 25, 27, 28, 29, 31, 47]⟩ = true := by decide
private theorem egood21 : valid ⟨[24, 33, 45], [0, 2, 4, 5, 9, 11, 14, 16, 21, 22, 26, 32, 36, 38]⟩ = true := by decide
private theorem egood22 : valid ⟨[7, 41, 47], [0, 3, 5, 9, 11, 12, 16, 17, 19, 21, 27, 29, 31, 43]⟩ = true := by decide
private theorem egood23 : valid ⟨[22, 40, 45], [1, 2, 6, 7, 18, 20, 24, 26, 28, 29, 30, 32, 42, 48]⟩ = true := by decide
private theorem egood24 : valid ⟨[17, 42, 48], [0, 2, 4, 6, 10, 11, 12, 16, 20, 22, 26, 30, 32, 44]⟩ = true := by decide
private theorem egood25 : valid ⟨[29, 42, 45], [1, 2, 4, 6, 18, 20, 22, 23, 24, 26, 28, 30, 32, 48]⟩ = true := by decide
private theorem egood26 : valid ⟨[21, 40, 46], [1, 3, 6, 7, 18, 19, 25, 27, 28, 29, 30, 31, 41, 47]⟩ = true := by decide
private theorem egood27 : valid ⟨[6, 42, 48], [0, 2, 4, 10, 11, 12, 16, 17, 20, 22, 26, 30, 32, 44]⟩ = true := by decide
private theorem egood28 : valid ⟨[5, 42, 48], [0, 2, 4, 10, 11, 12, 16, 17, 20, 22, 26, 30, 32, 44]⟩ = true := by decide
private theorem egood29 : valid ⟨[12, 42], [8, 10, 13, 15, 17, 23, 25, 27, 34, 35, 36, 37, 39, 45, 46]⟩ = true := by decide

/-- All 30 extra minimal covers satisfy every orthogonality constraint in `Cube.table`. -/
theorem extraWitnesses : extraCovers.toList.all valid = true :=
  Bool.and_eq_true_iff.mpr ⟨egood0, Bool.and_eq_true_iff.mpr ⟨egood1, Bool.and_eq_true_iff.mpr ⟨egood2, Bool.and_eq_true_iff.mpr ⟨egood3, Bool.and_eq_true_iff.mpr ⟨egood4, Bool.and_eq_true_iff.mpr ⟨egood5, Bool.and_eq_true_iff.mpr ⟨egood6, Bool.and_eq_true_iff.mpr ⟨egood7, Bool.and_eq_true_iff.mpr ⟨egood8, Bool.and_eq_true_iff.mpr ⟨egood9, Bool.and_eq_true_iff.mpr ⟨egood10, Bool.and_eq_true_iff.mpr ⟨egood11, Bool.and_eq_true_iff.mpr ⟨egood12, Bool.and_eq_true_iff.mpr ⟨egood13, Bool.and_eq_true_iff.mpr ⟨egood14, Bool.and_eq_true_iff.mpr ⟨egood15, Bool.and_eq_true_iff.mpr ⟨egood16, Bool.and_eq_true_iff.mpr ⟨egood17, Bool.and_eq_true_iff.mpr ⟨egood18, Bool.and_eq_true_iff.mpr ⟨egood19, Bool.and_eq_true_iff.mpr ⟨egood20, Bool.and_eq_true_iff.mpr ⟨egood21, Bool.and_eq_true_iff.mpr ⟨egood22, Bool.and_eq_true_iff.mpr ⟨egood23, Bool.and_eq_true_iff.mpr ⟨egood24, Bool.and_eq_true_iff.mpr ⟨egood25, Bool.and_eq_true_iff.mpr ⟨egood26, Bool.and_eq_true_iff.mpr ⟨egood27, Bool.and_eq_true_iff.mpr ⟨egood28, Bool.and_eq_true_iff.mpr ⟨egood29, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Wirkung.KS3DMinimum31.Cube
