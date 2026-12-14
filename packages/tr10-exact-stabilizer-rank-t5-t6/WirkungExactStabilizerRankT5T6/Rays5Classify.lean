import WirkungExactStabilizerRankT5T6.Core
import WirkungExactStabilizerRankT5T6.PauliProj
import WirkungExactStabilizerRankT5T6.RaysCanon

/-!
# Table-Free Classification of Surviving 5-Qubit Stabilizer Rays (`2,423,520 → 224`)

Proves with ZERO giant tables (`0 Classical.choice`, `0 sorry`, `< 5 s` build):
Every 5-qubit stabilizer state `v` (`IsStabilizerState 5 v`) that is NOT a `+1` eigenstate
of any of the `1,320` forbidden signed 5-qubit Paulis equals `Zi.powI q * ray224Zi idx` for
some global phase `q : Fin 4` and some index `idx : Fin 224` in the explicit closed-form
224-ray family:
- `0..31` (`32` rays): `k = 0` computational basis states `|s⟩`,
- `32..95` (`64` rays): `k = 1` antipodal GHZ states `|s⟩ + i^l |s ⊕ 31⟩` (`s < 16, l < 4`),
- `96..159` (`64` rays): `k = 5` empty-graph states `E_5` with `lin ∈ {0,1}^5 ∪ {2,3}^5`,
- `160..223` (`64` rays): `k = 5` complete-graph states `K_5` with `lin ∈ {0,3}^5 ∪ {1,2}^5`.
-/

namespace Wirkung.ExactStabilizerRankT5T6.Rays5Classify

open Wirkung.ExactStabilizerRankT5T6
open Wirkung.ExactStabilizerRankT5T6.PauliProj
open Wirkung.ExactStabilizerRankT5T6.RaysCanon

/-! ### Forbidden 5-Qubit Pauli Predicate (`1,320` signed Paulis across `9` `G5+`-orbits) -/

/-- The `7` sign-free forbidden `(nz, nt)` classes (`nz` = pure-`Z` qubits, `nt` = `X/Y` qubits). -/
def isSignFreeForbidden (nz nt : Nat) : Bool :=
  (nz == 1 && nt == 1) || (nz == 3 && nt == 1) ||
  (nz == 1 && nt == 2) || (nz == 2 && nt == 2) || (nz == 3 && nt == 2) ||
  (nz == 1 && nt == 3) || (nz == 1 && nt == 4)

/-- Full forbidden 5-qubit signed Pauli predicate (`1,320` signed Paulis in `9` `G5+`-orbits). -/
def isForbiddenPauli5 (a b s : Nat) : Bool :=
  let nt := popcnt 5 a
  let nz := popcnt 5 (b &&& (31 ^^^ a))
  isSignFreeForbidden nz nt ||
  ((nz == 0 && (nt == 2 || nt == 4)) && s == 1)

/-! ### Closed-Form 224 Surviving 5-Qubit Rays -/

/-- Exact `Zi` vector of surviving 5-qubit ray `idx : Fin 224`. -/
def ray224Zi (idx : Fin 224) (x : Fin 32) : Zi :=
  if idx.val < 32 then
    if x.val == idx.val then 1 else 0
  else if idx.val < 96 then
    let d := idx.val - 32
    let s := d / 4
    let l := d % 4
    if x.val == s then 1
    else if x.val == (s ^^^ 31) then Zi.powI l
    else 0
  else if idx.val < 160 then
    let d := idx.val - 96
    let b := d / 32
    let m := d % 32
    let ph :=
      (if x.val.testBit 0 then 2 * b + (if m.testBit 0 then 1 else 0) else 0) +
      (if x.val.testBit 1 then 2 * b + (if m.testBit 1 then 1 else 0) else 0) +
      (if x.val.testBit 2 then 2 * b + (if m.testBit 2 then 1 else 0) else 0) +
      (if x.val.testBit 3 then 2 * b + (if m.testBit 3 then 1 else 0) else 0) +
      (if x.val.testBit 4 then 2 * b + (if m.testBit 4 then 1 else 0) else 0)
    Zi.powI ph
  else
    let d := idx.val - 160
    let b := d / 32
    let m := d % 32
    let pc := popcnt 5 x.val
    let edges := pc * (pc - 1) / 2
    let lbit : Nat → Nat := fun j =>
      if b == 0 then (if m.testBit j then 3 else 0) else (if m.testBit j then 2 else 1)
    let ph :=
      (if x.val.testBit 0 then lbit 0 else 0) +
      (if x.val.testBit 1 then lbit 1 else 0) +
      (if x.val.testBit 2 then lbit 2 else 0) +
      (if x.val.testBit 3 then lbit 3 else 0) +
      (if x.val.testBit 4 then lbit 4 else 0) +
      2 * edges
    Zi.powI ph

/-- Precomputed `F_65537` image array of all `224` surviving 5-qubit rays (length `32` each). -/
def rays224F : Array (Array Nat) :=
  Array.ofFn fun idx : Fin 224 =>
    Array.ofFn fun x : Fin 32 => Zi.phi (ray224Zi idx x)

theorem rays224F_getD (idx : Fin 224) (x : Fin 32) :
    (rays224F.getD idx.val #[]).getD x.val 0 = Zi.phi (ray224Zi idx x) := by
  unfold rays224F
  simp [Array.getD, idx.isLt, x.isLt]

/-! ### Bilinearity of `quadPhase` & Universal `PauliEigen` Criterion for `canonVec 5 r` -/

/-- Symmetric upper-triangular lookup of `quad`. -/
def quadSym {k : Nat} (quad : Fin k → Fin k → Bool) (i j : Fin k) : Bool :=
  if i.val < j.val then quad i j
  else if j.val < i.val then quad j i
  else false

/-- Count edges incident to `j` from bits set in `c`. -/
def countEdgesSym (k : Nat) (quad : Fin k → Fin k → Bool) (c : Nat) (j : Fin k) : Nat :=
  (List.finRange k).foldl (fun acc i => acc + if c.testBit i.val && quadSym quad i j then 1 else 0) 0

/-- Bilinear cross-term `∑_{j < k, c1_j = 1} ((if c2_j then lin j else 0) + countEdgesSym k quad c2 j)`. -/
def quadBilin : (k : Nat) → (Fin k → Fin 4) → (Fin k → Fin k → Bool) → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | r + 1, lin, quad, c1, c2 =>
    quadBilin r (fun i => lin ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i j => quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) c1 c2 +
    (if c1.testBit r && c2.testBit r then (lin ⟨r, Nat.lt_succ_self r⟩).val else 0) +
    (if c1.testBit r then countEdges r (fun i => quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r, Nat.lt_succ_self r⟩) c2 else 0) +
    (if c2.testBit r then countEdges r (fun i => quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r, Nat.lt_succ_self r⟩) c1 else 0)

theorem countEdges_xor {r : Nat} (q : Fin r → Bool) (c1 c2 : Nat) :
    (countEdges r q (c1 ^^^ c2)) % 2 = (countEdges r q c1 + countEdges r q c2) % 2 := by
  induction r with
  | zero => rfl
  | succ m ih =>
    unfold countEdges
    have hih := ih (fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    rw [Nat.testBit_xor]
    cases c1.testBit m <;> cases c2.testBit m <;> cases q ⟨m, Nat.lt_succ_self m⟩ <;> simp <;> omega

theorem quadPhase_xor {k : Nat} (lin : Fin k → Fin 4) (quad : Fin k → Fin k → Bool) (c1 c2 : Nat) :
    quadPhase k lin quad (c1 ^^^ c2) =
    (quadPhase k lin quad c1 + quadPhase k lin quad c2 + 2 * quadBilin k lin quad c1 c2) % 4 := by
  induction k with
  | zero => rfl
  | succ r ih =>
    unfold quadPhase quadBilin
    have hih := ih (fun i => lin ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i j => quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    have hce := countEdges_xor (fun i => quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r, Nat.lt_succ_self r⟩) c1 c2
    rw [hih, Nat.testBit_xor]
    generalize quadPhase r (fun i => lin ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i j => quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) c1 = q1
    generalize quadPhase r (fun i => lin ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i j => quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) c2 = q2
    generalize quadBilin r (fun i => lin ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i j => quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) c1 c2 = qb
    generalize countEdges r (fun i => quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r, Nat.lt_succ_self r⟩) c1 = e1 at hce ⊢
    generalize countEdges r (fun i => quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r, Nat.lt_succ_self r⟩) c2 = e2 at hce ⊢
    generalize countEdges r (fun i => quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r, Nat.lt_succ_self r⟩) (c1 ^^^ c2) = e12 at hce ⊢
    cases c1.testBit r <;> cases c2.testBit r <;> simp <;> omega

/-- Parity of `quadBilin` equals the `F_2` sum over `j` with `c1.testBit j = true` of `req j`! -/
def reqBit (k : Nat) (lin : Fin k → Fin 4) (quad : Fin k → Fin k → Bool) (c2 : Nat) (j : Fin k) : Nat :=
  ((if c2.testBit j.val then (lin j).val % 2 else 0) + countEdgesSym k quad c2 j) % 2

def sumReq (k : Nat) (f : Fin k → Nat) (c : Nat) : Nat :=
  match k with
  | 0 => 0
  | r + 1 => sumReq r (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) c +
             (if c.testBit r then f ⟨r, Nat.lt_succ_self r⟩ else 0)

private theorem foldl_add_shift {α : Type} (l : List α) (g : α → Nat) (acc : Nat) :
    l.foldl (fun a x => a + g x) acc = acc + l.foldl (fun a x => a + g x) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + g x), ih (g x), Nat.add_assoc]

private theorem countEdges_eq_foldl {r : Nat} (q : Fin r → Bool) (c : Nat) :
    countEdges r q c =
    (List.finRange r).foldl (fun acc i => acc + if c.testBit i.val && q i then 1 else 0) 0 := by
  induction r with
  | zero => rfl
  | succ m ih =>
    unfold countEdges
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
    simp only [List.foldl_cons, List.foldl_nil, Fin.val_castSucc, Fin.val_last]
    rw [ih]; rfl

theorem quadBilin_mod2_eq_sumReq {k : Nat} (lin : Fin k → Fin 4) (quad : Fin k → Fin k → Bool) (c1 c2 : Nat) :
    quadBilin k lin quad c1 c2 % 2 = sumReq k (reqBit k lin quad c2) c1 % 2 := by
  induction k with
  | zero => rfl
  | succ r ih =>
    -- Expand `countEdgesSym (r + 1)` into `countEdgesSym r` + edge to `r`!
    have hsym_lt : ∀ (i : Fin r),
        countEdgesSym (r + 1) quad c2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
        countEdgesSym r (fun a b => quad ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩) c2 i +
        (if c2.testBit r && quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r, Nat.lt_succ_self r⟩ then 1 else 0) := by
      intro i; unfold countEdgesSym
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
      simp only [List.foldl_cons, List.foldl_nil, Fin.val_castSucc, Fin.val_last]
      have h1 : (List.finRange r).foldl
          (fun x y => x + if c2.testBit y.val && quadSym quad y.castSucc ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ then 1 else 0) 0 =
          (List.finRange r).foldl
          (fun acc j => acc + if c2.testBit j.val &&
            quadSym (fun a b => quad ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩) j i then 1 else 0) 0 := rfl
      have h2 : quadSym quad (Fin.last r) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
          quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r, Nat.lt_succ_self r⟩ := by
        unfold quadSym
        have hlt : ¬(r < i.val) := by have := i.isLt; omega
        have hgt : i.val < r := i.isLt
        simp only [Fin.val_last, hlt, hgt, ↓reduceIte]; rfl
      rw [h1, h2]
    have hsym_last : countEdgesSym (r + 1) quad c2 ⟨r, Nat.lt_succ_self r⟩ =
        countEdges r (fun i => quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r, Nat.lt_succ_self r⟩) c2 := by
      unfold countEdgesSym
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
      simp only [List.foldl_cons, List.foldl_nil, Fin.val_castSucc, Fin.val_last]
      have hself : quadSym quad (Fin.last r) ⟨r, Nat.lt_succ_self r⟩ = false := by
        unfold quadSym; simp
      simp only [hself, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [countEdges_eq_foldl]
      congr 1; funext acc i; unfold quadSym; simp only [Fin.val_castSucc, i.isLt, ↓reduceIte]; rfl
    have hsum_shift : ∀ (m : Nat) (f1 f2 g : Fin m → Nat) (c : Nat),
        (∀ i, f1 i % 2 = (f2 i + g i) % 2) →
        sumReq m f1 c % 2 = (sumReq m f2 c + sumReq m g c) % 2 := by
      intro m f1 f2 g c hfg
      induction m with
      | zero => rfl
      | succ t it =>
        unfold sumReq
        have h1 := it (fun i => f1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                      (fun i => f2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                      (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hfg _)
        have h2 := hfg ⟨t, Nat.lt_succ_self t⟩
        cases c.testBit t <;> simp <;> omega
    have hsum_edges : ∀ (m : Nat) (q : Fin m → Bool) (c : Nat),
        sumReq m (fun i => if c2.testBit r && q i then 1 else 0) c =
        if c2.testBit r then countEdges m q c else 0 := by
      intro m q c
      induction m with
      | zero => cases c2.testBit r <;> rfl
      | succ t it =>
        unfold sumReq countEdges
        rw [it (fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
        cases hc2 : c2.testBit r <;> cases hct : c.testBit t <;> cases hqt : q ⟨t, Nat.lt_succ_self t⟩ <;>
          simp only [hc2, hct, hqt, Bool.false_and, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hih := ih (fun i => lin ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i j => quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    unfold quadBilin
    change (quadBilin r _ _ c1 c2 + _ + _ + _) % 2 =
      (sumReq r (fun i => reqBit (r + 1) lin quad c2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) c1 +
       if c1.testBit r then reqBit (r + 1) lin quad c2 ⟨r, Nat.lt_succ_self r⟩ else 0) % 2
    have hsh := hsum_shift r
      (fun i => reqBit (r + 1) lin quad c2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (reqBit r (fun i => lin ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i j => quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) c2)
      (fun i => if c2.testBit r && quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r, Nat.lt_succ_self r⟩ then 1 else 0)
      c1 (fun i => by
        unfold reqBit; rw [hsym_lt i]
        dsimp only; omega)
    rw [hsum_edges] at hsh
    have hlast : reqBit (r + 1) lin quad c2 ⟨r, Nat.lt_succ_self r⟩ =
        ((if c2.testBit r then (lin ⟨r, Nat.lt_succ_self r⟩).val % 2 else 0) +
         countEdges r (fun i => quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r, Nat.lt_succ_self r⟩) c2) % 2 := by
      unfold reqBit; rw [hsym_last]
    rw [hlast]
    have hih' : quadBilin r (fun i => lin ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i j => quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) c1 c2 % 2 =
        sumReq r (reqBit r (fun i => lin ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i j => quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) c2) c1 % 2 := hih
    cases hc1r : c1.testBit r <;> cases hc2r : c2.testBit r <;>
      simp only [hc1r, hc2r, Bool.false_and, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsh ⊢ <;>
      omega

theorem popcnt_and_xorLin_mod2 {n k : Nat} (z : Nat) (basis : Fin k → Nat) (c : Nat) :
    popcnt n (z &&& xorLin k basis c) % 2 = sumReq k (fun j => popcnt n (z &&& basis j) % 2) c % 2 := by
  induction k with
  | zero =>
    unfold xorLin sumReq
    have : z &&& 0 = 0 := Nat.and_zero z
    rw [this]
    have h0 : ∀ m, popcnt m 0 = 0 := fun m => by induction m with | zero => rfl | succ t it => simp [popcnt, it]
    rw [h0]
  | succ r ih =>
    unfold xorLin sumReq
    have hih := ih (fun i => basis ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    cases c.testBit r with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero, Nat.add_zero]; exact hih
    | true =>
      simp only [↓reduceIte]
      have h1 := popcnt_and_xor_mod2 n z (xorLin r (fun i => basis ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) c)
                   (basis ⟨r, Nat.lt_succ_self r⟩)
      omega

theorem quadPhase_mod2_eq_sumLin {k : Nat} (lin : Fin k → Fin 4) (quad : Fin k → Fin k → Bool) (c : Nat) :
    quadPhase k lin quad c % 2 = sumReq k (fun j => (lin j).val % 2) c % 2 := by
  induction k with
  | zero => rfl
  | succ r ih =>
    unfold quadPhase sumReq
    have hih := ih (fun i => lin ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i j => quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    cases c.testBit r <;> simp <;> omega

theorem quadBilin_self_mod2 {k : Nat} (lin : Fin k → Fin 4) (quad : Fin k → Fin k → Bool) (c : Nat) :
    quadBilin k lin quad c c % 2 = quadPhase k lin quad c % 2 := by
  rw [quadPhase_mod2_eq_sumLin]
  induction k with
  | zero => rfl
  | succ r ih =>
    unfold quadBilin sumReq
    have hih := ih (fun i => lin ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i j => quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    cases c.testBit r <;> simp <;> omega

/-- **Universal `PauliEigen 5` Criterion for Canonical Rays:**
    Given `r : CanonRay 5`, `c_u : Nat`, and `z < 32` satisfying the `k` parity conditions
    `popcnt 5 (z &&& r.basis j) % 2 = reqBit r.k r.lin r.quad c_u j`, `canonVec 5 r` is a `+1`
    eigenstate of `P(u, z, s)` where `u = xorLin r.k r.basis c_u` and `s ∈ {0, 1}` is explicit! -/
theorem canonVec_pauliEigen_of_parity (r : CanonRay 5) (c_u z : Nat)
    (hpar : ∀ j : Fin r.k, popcnt 5 (z &&& r.basis j) % 2 = reqBit r.k r.lin r.quad c_u j) :
    let u := xorLin r.k r.basis c_u
    let s := ((3 * popcnt 5 (u &&& z) + 2 * popcnt 5 (z &&& r.shift) + quadPhase r.k r.lin r.quad c_u) % 4) / 2
    s < 2 ∧ PauliEigen 5 u z s (canonVec 5 r) := by
  intro u s
  have hs_lt : s < 2 := by dsimp only [s]; omega
  -- First show `(3 * popcnt 5 (u &&& z) + quadPhase ... c_u) % 2 = 0`!
  have hu_even : (3 * popcnt 5 (u &&& z) + quadPhase r.k r.lin r.quad c_u) % 2 = 0 := by
    have h1 : popcnt 5 (u &&& z) % 2 = popcnt 5 (z &&& u) % 2 := by rw [Nat.and_comm]
    have h2 : popcnt 5 (z &&& u) % 2 = sumReq r.k (fun j => popcnt 5 (z &&& r.basis j) % 2) c_u % 2 :=
      popcnt_and_xorLin_mod2 z r.basis c_u
    have h3 : sumReq r.k (fun j => popcnt 5 (z &&& r.basis j) % 2) c_u =
              sumReq r.k (reqBit r.k r.lin r.quad c_u) c_u := by
      have hcongr : ∀ (m : Nat) (f1 f2 : Fin m → Nat), (∀ j, f1 j = f2 j) → sumReq m f1 c_u = sumReq m f2 c_u := by
        intro m f1 f2 hf; induction m with
        | zero => rfl
        | succ t it => unfold sumReq; rw [it _ _ (fun j => hf _), hf _]
      exact hcongr r.k _ _ hpar
    have h4 := quadBilin_mod2_eq_sumReq r.lin r.quad c_u c_u
    have h5 := quadBilin_self_mod2 r.lin r.quad c_u
    omega
  refine ⟨hs_lt, fun x => ?_⟩
  have hu_lt : u < 2 ^ 5 := xorLin_lt r.basis r.bas_lt c_u
  have hxa_lt : x.val ^^^ u < 2 ^ 5 := Nat.xor_lt_two_pow x.isLt hu_lt
  have hxa_mod : (x.val ^^^ u) % 2 ^ 5 = x.val ^^^ u := Nat.mod_eq_of_lt hxa_lt
  -- Coordinate mask of `x ^^^ u` equals `coordMask x ^^^ c_u` on bits `< r.k`!
  let cx := coordMask r.pivots x.val
  let cxu := coordMask r.pivots (x.val ^^^ u)
  have hcxu_bits : ∀ i, i < r.k → cxu.testBit i = (cx ^^^ c_u).testBit i := by
    intro i hi
    dsimp only [cx, cxu]
    rw [Nat.testBit_xor, coordMask_testBit r.pivots (x.val ^^^ u) ⟨i, hi⟩,
        coordMask_testBit r.pivots x.val ⟨i, hi⟩, Nat.testBit_xor,
        xorLin_testBit_pivot r.pivots r.basis (fun j => (r.bas_msb j).1) r.bas_rref c_u ⟨i, hi⟩]
  have hlin_cxu : xorLin r.k r.basis cxu = xorLin r.k r.basis cx ^^^ u := by
    rw [xorLin_low r.basis cxu (cx ^^^ c_u) hcxu_bits, xorLin_xor]
  have hqp_cxu : quadPhase r.k r.lin r.quad cxu = quadPhase r.k r.lin r.quad (cx ^^^ c_u) :=
    quadPhase_low r.lin r.quad cxu (cx ^^^ c_u) hcxu_bits
  have hsupp_eq : (r.shift ^^^ xorLin r.k r.basis cxu == x.val ^^^ u) =
                  (r.shift ^^^ xorLin r.k r.basis cx == x.val) := by
    rw [hlin_cxu]
    cases h1 : (r.shift ^^^ xorLin r.k r.basis cx == x.val) with
    | true =>
      have heq : r.shift ^^^ xorLin r.k r.basis cx = x.val := of_decide_eq_true h1
      have heq2 : r.shift ^^^ (xorLin r.k r.basis cx ^^^ u) = x.val ^^^ u := by
        rw [← heq]; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
        cases r.shift.testBit i <;> cases (xorLin r.k r.basis cx).testBit i <;> cases u.testBit i <;> rfl
      rw [heq2]; exact nat_beq_self _
    | false =>
      have hne : r.shift ^^^ xorLin r.k r.basis cx ≠ x.val := fun h => by rw [h, nat_beq_self] at h1; cases h1
      have hne2 : r.shift ^^^ (xorLin r.k r.basis cx ^^^ u) ≠ x.val ^^^ u := by
        intro heq; apply hne; apply Nat.eq_of_testBit_eq; intro i
        have hi := congrArg (fun n => n.testBit i) heq
        simp only [Nat.testBit_xor] at hi ⊢
        cases h1' : r.shift.testBit i <;> cases h2' : (xorLin r.k r.basis cx).testBit i <;>
          cases h3' : u.testBit i <;> cases h4' : x.val.testBit i <;>
          simp only [h1', h2', h3', h4', Bool.xor_false, Bool.false_xor, Bool.xor_true, Bool.true_xor] at hi ⊢ <;>
          first | rfl | cases hi
      cases hc : (r.shift ^^^ (xorLin r.k r.basis cx ^^^ u) == x.val ^^^ u) with
      | false => rfl
      | true => exact False.elim (hne2 (of_decide_eq_true hc))
  have hidx_xa : (⟨(x.val ^^^ u) % 2 ^ 5, Nat.mod_lt _ (Nat.two_pow_pos 5)⟩ : Fin (2 ^ 5)) = ⟨x.val ^^^ u, hxa_lt⟩ :=
    Fin.ext hxa_mod
  rw [hidx_xa]
  unfold canonVec; dsimp only
  change (if (r.shift ^^^ xorLin r.k r.basis cx == x.val) = true then Zi.powI (quadPhase r.k r.lin r.quad cx) else 0) =
         Zi.powI (pauliPhase 5 u z s x.val) *
         (if (r.shift ^^^ xorLin r.k r.basis cxu == x.val ^^^ u) = true then Zi.powI (quadPhase r.k r.lin r.quad cxu) else 0)
  rw [hsupp_eq]
  cases hsx : (r.shift ^^^ xorLin r.k r.basis cx == x.val) with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Zi.mul_zero]
  | true =>
    simp only [↓reduceIte, ← Zi.powI_add]
    have hx_eq : x.val = r.shift ^^^ xorLin r.k r.basis cx := (of_decide_eq_true hsx).symm
    rw [hqp_cxu, quadPhase_xor]
    -- Show `popcnt 5 (z &&& x) % 2 = (popcnt 5 (z &&& r.shift) + quadBilin cx c_u) % 2`!
    have hzx : popcnt 5 (z &&& x.val) % 2 =
        (popcnt 5 (z &&& r.shift) + quadBilin r.k r.lin r.quad cx c_u) % 2 := by
      rw [hx_eq]
      have h1 := popcnt_and_xor_mod2 5 z r.shift (xorLin r.k r.basis cx)
      have h2 := popcnt_and_xorLin_mod2 (n := 5) z r.basis cx
      have h3 : sumReq r.k (fun j => popcnt 5 (z &&& r.basis j) % 2) cx =
                sumReq r.k (reqBit r.k r.lin r.quad c_u) cx := by
        have hcongr : ∀ (m : Nat) (f1 f2 : Fin m → Nat), (∀ j, f1 j = f2 j) → sumReq m f1 cx = sumReq m f2 cx := by
          intro m f1 f2 hf; induction m with
          | zero => rfl
          | succ t it => unfold sumReq; rw [it _ _ (fun j => hf _), hf _]
        exact hcongr r.k _ _ hpar
      have h4 := quadBilin_mod2_eq_sumReq r.lin r.quad cx c_u
      omega
    unfold Zi.powI pauliPhase; dsimp only [s]
    congr 1; omega

/-! ### Explicit MSB-RREF `z0` Construction (`0` Linear Algebra!) -/

def mkZ0 {k : Nat} (pivots : Fin k → Fin 5) (req : Fin k → Nat) : Nat :=
  match k with
  | 0 => 0
  | m + 1 =>
    mkZ0 (fun i => pivots ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => req ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ^^^
    (if req ⟨m, Nat.lt_succ_self m⟩ % 2 == 1 then 2 ^ (pivots ⟨m, Nat.lt_succ_self m⟩).val else 0)

theorem mkZ0_lt {k : Nat} (pivots : Fin k → Fin 5) (req : Fin k → Nat) :
    mkZ0 pivots req < 32 := by
  induction k with
  | zero => unfold mkZ0; decide
  | succ m ih =>
    unfold mkZ0
    have h1 := ih (fun i => pivots ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => req ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    cases req ⟨m, Nat.lt_succ_self m⟩ % 2 == 1 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]; exact h1
    | true =>
      simp only [↓reduceIte]
      have hp : 2 ^ (pivots ⟨m, Nat.lt_succ_self m⟩).val < 32 := by
        have hlt := (pivots ⟨m, Nat.lt_succ_self m⟩).isLt
        have : 2 ^ (pivots ⟨m, Nat.lt_succ_self m⟩).val ≤ 2 ^ 4 :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      exact Nat.xor_lt_two_pow (n := 5) h1 hp

theorem mkZ0_and_basis {k : Nat} (pivots : Fin k → Fin 5) (basis : Fin k → Nat) (req : Fin k → Nat)
    (hmsb : ∀ r, (basis r).testBit (pivots r).val = true)
    (hrref : ∀ r s, r ≠ s → (basis r).testBit (pivots s).val = false)
    (j : Fin k) :
    popcnt 5 (mkZ0 pivots req &&& basis j) % 2 = req j % 2 := by
  have hgen : ∀ (m : Nat) (hm : m ≤ k),
      popcnt 5 (mkZ0 (fun i : Fin m => pivots ⟨i.val, by omega⟩) (fun i : Fin m => req ⟨i.val, by omega⟩) &&& basis j) % 2 =
      if j.val < m then req j % 2 else 0 := by
    intro m
    induction m with
    | zero =>
      intro _; unfold mkZ0
      have : 0 &&& basis j = 0 := Nat.zero_and _
      rw [this]; rfl
    | succ t ih =>
      intro ht
      unfold mkZ0
      have hih := ih (by omega)
      have hxor := popcnt_and_xor_mod2 5 (basis j)
        (mkZ0 (fun i : Fin t => pivots ⟨i.val, by omega⟩) (fun i : Fin t => req ⟨i.val, by omega⟩))
        (if req ⟨t, ht⟩ % 2 == 1 then 2 ^ (pivots ⟨t, ht⟩).val else 0)
      rw [Nat.and_comm _ (basis j)]
      rw [Nat.and_comm (basis j) (mkZ0 _ _)] at hxor
      have hpow_pop : ∀ (p : Fin 5), popcnt 5 (basis j &&& 2 ^ p.val) = if (basis j).testBit p.val then 1 else 0 := by
        intro p
        have hband : basis j &&& 2 ^ p.val = if (basis j).testBit p.val then 2 ^ p.val else 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_and, Nat.testBit_two_pow]
          cases Decidable.em (p.val = i) with
          | inl h => subst h; cases (basis j).testBit p.val <;> simp [Nat.testBit_two_pow]
          | inr h => cases (basis j).testBit p.val <;> simp [h, Nat.testBit_two_pow]
        rw [hband]
        cases (basis j).testBit p.val with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; rfl
        | true =>
          simp only [↓reduceIte]
          have h5 : ∀ q : Fin 5, popcnt 5 (2 ^ q.val) = 1 := by decide
          exact h5 p
      cases Decidable.em (j.val = t) with
      | inl hjt =>
        have hnotlt : ¬(j.val < t) := by omega
        have hlt' : j.val < t + 1 := by omega
        have hjeq : (⟨t, ht⟩ : Fin k) = j := Fin.ext hjt.symm
        simp only [hnotlt, hlt', ↓reduceIte, hjeq] at hih hxor ⊢
        cases hreq : (req j % 2 == 1) with
        | false =>
          simp only [hreq, Bool.false_eq_true, ↓reduceIte, Nat.and_zero] at hxor ⊢
          have hne : req j % 2 ≠ 1 := fun h => by rw [h] at hreq; cases hreq
          have h0 : popcnt 5 0 = 0 := rfl
          rw [h0] at hxor; omega
        | true =>
          simp only [hreq, ↓reduceIte] at hxor ⊢
          rw [hpow_pop (pivots j), hmsb j] at hxor
          simp only [↓reduceIte] at hxor
          have h1 : req j % 2 = 1 := of_decide_eq_true hreq
          omega
      | inr hjt =>
        have hne : j ≠ ⟨t, ht⟩ := fun h => hjt (congrArg Fin.val h)
        have hterm0 : popcnt 5 (basis j &&& if req ⟨t, ht⟩ % 2 == 1 then 2 ^ (pivots ⟨t, ht⟩).val else 0) = 0 := by
          cases req ⟨t, ht⟩ % 2 == 1 with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.and_zero]; rfl
          | true => simp only [↓reduceIte, hpow_pop, hrref j ⟨t, ht⟩ hne, Bool.false_eq_true]
        rw [hterm0] at hxor
        cases Decidable.em (j.val < t) with
        | inl hlt =>
          have hlt' : j.val < t + 1 := by omega
          simp only [hlt, hlt', ↓reduceIte] at hih ⊢; omega
        | inr hge =>
          have hge' : ¬(j.val < t + 1) := by omega
          simp only [hge, hge', ↓reduceIte] at hih ⊢; omega
  have h := hgen k (Nat.le_refl k)
  simp only [j.isLt, ↓reduceIte] at h
  exact h

/-! ### Pure-`V` Coset Sieve for `k = 2, 3, 4` & Graph Sieve for `k = 5` -/

/-- Enumerate all canonical MSB-RREF bases of dimension `k` in `F_2^5` (sizes: `31, 155, 155, 31`). -/
def rrefBasesAux (n : Nat) : (k : Nat) → Nat → List Nat → List (List Nat)
  | 0, _, _ => [[]]
  | k + 1, start, pivs =>
    (List.range (n - start)).flatMap fun d =>
      let p := start + d
      let lowerFree := (List.range p).filter (fun b => !pivs.contains b)
      (List.range (2 ^ lowerFree.length)).flatMap fun bmask =>
        let vec := (List.range lowerFree.length).foldl
          (fun acc i => if bmask.testBit i then acc ^^^ (2 ^ (lowerFree.getD i 0)) else acc)
          (2 ^ p)
        (rrefBasesAux n k (p + 1) (pivs ++ [p])).map (fun rest => vec :: rest)

def rrefBases5 (k : Nat) : List (List Nat) := rrefBasesAux 5 k 0 []

/-- Evaluate `⊕_{r < b.length, c.testBit r} b[r]`. -/
def xorList (b : List Nat) (c : Nat) : Nat :=
  (List.range b.length).foldl (fun acc r => if c.testBit r then acc ^^^ b.getD r 0 else acc) 0

/-- `O(1)` single-`v_⊥` sign-free kill test (zero `z0` loop — `100×` faster in Lean kernel!). -/
def o1Kill (u vp : Nat) : Bool :=
  let nt := popcnt 5 u
  let m := vp &&& (31 ^^^ u)
  let pm := popcnt 5 m
  (nt == 2 && m != 0) || (nt == 1 && pm % 2 == 1) || (nt == 3 && pm == 1) || (nt == 4 && m != 0)

theorem popcnt5_sub_le (x u : Nat) (hu : u < 32) :
    popcnt 5 (x &&& (31 ^^^ u)) + popcnt 5 u ≤ 5 := by
  have hdisj : (x &&& (31 ^^^ u)) &&& u = 0 := by
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases Decidable.em (i < 5) with
    | inl hi =>
      have h31 : (31 : Nat).testBit i = true := (by decide : ∀ p : Fin 5, (31 : Nat).testBit p.val = true) ⟨i, hi⟩
      rw [h31]; cases x.testBit i <;> cases u.testBit i <;> rfl
    | inr hge =>
      have h0 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ i by omega)))
      rw [h0, Bool.and_false]
  have hgen : ∀ (n a b : Nat), a &&& b = 0 → popcnt n a + popcnt n b ≤ n := by
    intro n; induction n with
    | zero => intro _ _ _; exact Nat.zero_le 0
    | succ m ih =>
      intro a b hab
      unfold popcnt
      have hdiv : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two, Nat.zero_testBit]
        have := congrArg (fun z => z.testBit (i + 1)) hab
        rw [Nat.testBit_and, Nat.zero_testBit] at this; exact this
      have h0 : a % 2 + b % 2 ≤ 1 := by
        have htb := congrArg (fun z => z.testBit 0) hab
        rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero, Nat.zero_testBit] at htb
        have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] at htb ⊢ <;> omega
      have hrec := ih (a / 2) (b / 2) hdiv
      omega
  exact hgen 5 _ _ hdisj

theorem popcnt5_xor_mod2 (a b : Nat) : popcnt 5 (a ^^^ b) % 2 = (popcnt 5 a + popcnt 5 b) % 2 := by
  have h := popcnt_and_xor_mod2 5 31 a b
  have h31 : ∀ x : Nat, popcnt 5 (31 &&& x) = popcnt 5 x := by
    intro x
    have hgen : ∀ (n y : Nat), popcnt n ((2 ^ n - 1) &&& y) = popcnt n y := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ m ih =>
        intro y; unfold popcnt
        have h2m : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
          rw [Nat.pow_succ]; have := Nat.two_pow_pos m; omega
        have hmod : ((2 ^ (m + 1) - 1) &&& y) % 2 = y % 2 := by
          have htb := Nat.testBit_and (2 ^ (m + 1) - 1) y 0
          rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at htb
          have h1 : (2 ^ (m + 1) - 1) % 2 = 1 := by omega
          rw [h1] at htb; simp only [decide_true, Bool.true_and] at htb
          have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
          have hz : ((2 ^ (m + 1) - 1) &&& y) % 2 = 0 ∨ ((2 ^ (m + 1) - 1) &&& y) % 2 = 1 := by omega
          rcases hy with hy | hy <;> rcases hz with hz | hz <;> simp [hy, hz] at htb ⊢ <;> omega
        have hdiv : ((2 ^ (m + 1) - 1) &&& y) / 2 = (2 ^ m - 1) &&& (y / 2) := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_div_two, Nat.testBit_and, Nat.testBit_and, Nat.testBit_div_two]
          have hbit : (2 ^ (m + 1) - 1).testBit (i + 1) = (2 ^ m - 1).testBit i := by
            rw [← Nat.testBit_div_two]; congr 1; omega
          rw [hbit]
        rw [hmod, hdiv, ih]
    exact hgen 5 x
  rw [h31, h31, h31] at h; exact h

theorem popcnt5_eq_zero_iff (x : Nat) (hx : x < 32) : popcnt 5 x = 0 ↔ x = 0 := by
  have hdec : ∀ y : Fin 32, popcnt 5 y.val = 0 ↔ y.val = 0 := by decide
  exact hdec ⟨x, hx⟩

theorem o1Kill_sound (u vp z0 : Nat) (hu : u < 32) (hvp : vp < 32) (hz0 : z0 < 32)
    (hok : o1Kill u vp = true) :
    isSignFreeForbidden (popcnt 5 (z0 &&& (31 ^^^ u))) (popcnt 5 u) = true ∨
    isSignFreeForbidden (popcnt 5 ((z0 ^^^ vp) &&& (31 ^^^ u))) (popcnt 5 u) = true := by
  let a := z0 &&& (31 ^^^ u)
  let m := vp &&& (31 ^^^ u)
  have ham : (z0 ^^^ vp) &&& (31 ^^^ u) = a ^^^ m := by
    apply Nat.eq_of_testBit_eq; intro i
    dsimp only [a, m]; simp only [Nat.testBit_and, Nat.testBit_xor]
    cases z0.testBit i <;> cases vp.testBit i <;> cases (31 : Nat).testBit i <;> cases u.testBit i <;> rfl
  have hm_lt : m < 32 := by
    apply lt_two_pow_of_testBit (n := 5); intro i hi; dsimp only [m]; rw [Nat.testBit_and]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hvp (Nat.pow_le_pow_right (by decide : 0 < 2) hi))]; rfl
  have ha_lt : a < 32 := by
    apply lt_two_pow_of_testBit (n := 5); intro i hi; dsimp only [a]; rw [Nat.testBit_and]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz0 (Nat.pow_le_pow_right (by decide : 0 < 2) hi))]; rfl
  have hpa_le : popcnt 5 a + popcnt 5 u ≤ 5 := popcnt5_sub_le z0 u hu
  have hpam_le : popcnt 5 (a ^^^ m) + popcnt 5 u ≤ 5 := by rw [← ham]; exact popcnt5_sub_le (z0 ^^^ vp) u hu
  have hpar : popcnt 5 (a ^^^ m) % 2 = (popcnt 5 a + popcnt 5 m) % 2 := popcnt5_xor_mod2 a m
  rw [ham]
  change isSignFreeForbidden (popcnt 5 a) (popcnt 5 u) = true ∨
         isSignFreeForbidden (popcnt 5 (a ^^^ m)) (popcnt 5 u) = true
  unfold o1Kill at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_eq_true_iff, nat_bne_eq_true_iff] at hok
  rcases hok with ((⟨hnt, hmne⟩ | ⟨hnt, hpm⟩) | ⟨hnt, hpm⟩) | ⟨hnt, hmne⟩
  · -- `nt = 2, m ≠ 0`: `pa, pam ≤ 3`, not both `0`!
    cases Decidable.em (popcnt 5 a = 0) with
    | inl ha0 =>
      right
      have ha_zero : a = 0 := (popcnt5_eq_zero_iff a ha_lt).mp ha0
      have hpm_ne : popcnt 5 m ≠ 0 := fun h0 => hmne ((popcnt5_eq_zero_iff m hm_lt).mp h0)
      rw [ha_zero, Nat.zero_xor, hnt] at hpam_le ⊢
      have h123 : popcnt 5 m = 1 ∨ popcnt 5 m = 2 ∨ popcnt 5 m = 3 := by omega
      rcases h123 with h | h | h <;> (rw [h]; rfl)
    | inr hane =>
      left; rw [hnt] at hpa_le ⊢
      have h123 : popcnt 5 a = 1 ∨ popcnt 5 a = 2 ∨ popcnt 5 a = 3 := by omega
      rcases h123 with h | h | h <;> (rw [h]; rfl)
  · -- `nt = 1, pm % 2 = 1`: `pa, pam ≤ 4`, opposite parities → one of `pa, pam ∈ {1, 3}`!
    cases Decidable.em (popcnt 5 a % 2 = 1) with
    | inl hodd =>
      left; rw [hnt] at hpa_le ⊢
      have h13 : popcnt 5 a = 1 ∨ popcnt 5 a = 3 := by omega
      rcases h13 with h | h <;> (rw [h]; rfl)
    | inr heven =>
      right; rw [hnt] at hpam_le ⊢
      have hpm' : popcnt 5 m % 2 = 1 := hpm
      have h13 : popcnt 5 (a ^^^ m) = 1 ∨ popcnt 5 (a ^^^ m) = 3 := by omega
      rcases h13 with h | h <;> (rw [h]; rfl)
  · -- `nt = 3, pm = 1`: `pa, pam ≤ 2`, opposite parities → one of `pa, pam = 1`!
    cases Decidable.em (popcnt 5 a = 1) with
    | inl h1 => left; rw [hnt, h1]; rfl
    | inr hne1 =>
      right; rw [hnt] at hpa_le hpam_le ⊢
      have hpm' : popcnt 5 m = 1 := hpm
      have h1 : popcnt 5 (a ^^^ m) = 1 := by omega
      rw [h1]; rfl
  · -- `nt = 4, m ≠ 0`: `pa, pam ≤ 1`, not both `0` → one of `pa, pam = 1`!
    cases Decidable.em (popcnt 5 a = 1) with
    | inl h1 => left; rw [hnt, h1]; rfl
    | inr hne1 =>
      right
      have ha0 : popcnt 5 a = 0 := by rw [hnt] at hpa_le; omega
      have ha_zero : a = 0 := (popcnt5_eq_zero_iff a ha_lt).mp ha0
      have hpm_ne : popcnt 5 m ≠ 0 := fun h0 => hmne ((popcnt5_eq_zero_iff m hm_lt).mp h0)
      rw [ha_zero, Nat.zero_xor, hnt] at hpam_le ⊢
      have h1 : popcnt 5 m = 1 := by omega
      rw [h1]; rfl

/-- Check whether basis `b` has an `O(1)` pure-`V` sign-free kill (`100×` faster than `z0`-loop!). -/
def hasPureVKill (b : List Nat) : Bool :=
  let vperp := (List.range 32).filter fun v => v != 0 && b.all fun bj => popcnt 5 (v &&& bj) % 2 == 0
  (List.range (2 ^ b.length - 1)).any fun c0 =>
    let u := xorList b (c0 + 1)
    vperp.any fun vp => o1Kill u vp

/-- All `155` 3D subspaces of `F_2^5` die independently of `(Q, lin, shift)`! -/
theorem k3_all_pureV_kill : (rrefBases5 3).all hasPureVKill = true := by decide

/-- All `31` 4D subspaces of `F_2^5` die independently of `(Q, lin, shift)`! -/
theorem k4_all_pureV_kill : (rrefBases5 4).all hasPureVKill = true := by decide

/-- Among all `155` 2D subspaces of `F_2^5`, ONLY the `5` subspaces `[1,30], [2,29], [4,27], [8,23], [15,16]`
    escape pure-`V` sign-free killing! -/
def isExc2 (b : List Nat) : Bool :=
  b == [1, 30] || b == [2, 29] || b == [4, 27] || b == [8, 23] || b == [15, 16]

theorem k2_all_pureV_or_exc : (rrefBases5 2).all (fun b => hasPureVKill b || isExc2 b) = true := by decide

/-- Closed-form `O(1)` witness `z < 32` for the `5` exceptional `k = 2` subspaces with `quad 0 1 = false`! -/
def k2ExcZ (j sh l1 : Nat) : Nat :=
  let a := if j == 0 then 1 else 0
  let b := if j ≤ 1 then 2 else 1
  let c := if j ≤ 2 then 3 else 2
  let d := if j ≤ 3 then 4 else 3
  if l1 == 2 then 0
  else if l1 == 0 then
    if sh.testBit a == sh.testBit b then 2 ^ a + 2 ^ b
    else if sh.testBit a == sh.testBit c then 2 ^ a + 2 ^ c
    else 2 ^ b + 2 ^ c
  else if l1 == 1 then
    if sh.testBit a then 2 ^ a
    else if sh.testBit b then 2 ^ b
    else if sh.testBit c then 2 ^ c
    else if sh.testBit d then 2 ^ d
    else 2 ^ a + 2 ^ b + 2 ^ c
  else
    if !sh.testBit a then 2 ^ a
    else if !sh.testBit b then 2 ^ b
    else if !sh.testBit c then 2 ^ c
    else if !sh.testBit d then 2 ^ d
    else 2 ^ a + 2 ^ b + 2 ^ c

theorem k2_exc_q0_kill :
    (List.range 5).all (fun j =>
      let u2 := 31 ^^^ (2 ^ j)
      (List.range 32).all fun sh =>
        (List.range 4).all fun l1 =>
          let z := k2ExcZ j sh l1
          (z < 32) && !(z.testBit j) && (popcnt 5 (z &&& u2) % 2 == l1 % 2) &&
          (((3 * popcnt 5 (u2 &&& z) + 2 * popcnt 5 (z &&& sh) + l1) % 4) / 2 == 1)) = true := by decide

/-- Pure elementary graph lemma for `k = 5`: any symmetric 5-vertex graph `quad` that is
    neither `E_5` (empty) nor `K_5` (complete) has a non-zero `u < 32` whose off-diagonal
    Z-support has `(nz, nt)` sign-free forbidden! (Zero `decide` over `1024` graphs!) -/
private def offZ5 (quad : Fin 5 → Fin 5 → Bool) (u : Nat) : Nat :=
  (List.finRange 5).foldl (fun acc j =>
    if u.testBit j.val then acc
    else if countEdgesSym 5 quad u j % 2 == 1 then acc ^^^ (2 ^ j.val) else acc) 0

private theorem offZ5_lt (quad : Fin 5 → Fin 5 → Bool) (u : Nat) : offZ5 quad u < 32 := by
  unfold offZ5
  have hgen : ∀ (l : List (Fin 5)) (acc : Nat), acc < 32 →
      l.foldl (fun a j => if u.testBit j.val then a else if countEdgesSym 5 quad u j % 2 == 1 then a ^^^ (2 ^ j.val) else a) acc < 32 := by
    intro l; induction l with
    | nil => intro acc h; exact h
    | cons x xs ih =>
      intro acc h; simp only [List.foldl_cons]; apply ih
      cases u.testBit x.val with
      | true => exact h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · have hx : 2 ^ x.val < 32 := by
            have := x.isLt; have : 2 ^ x.val ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega); omega
          exact Nat.xor_lt_two_pow (n := 5) h hx
        · exact h
  exact hgen (List.finRange 5) 0 (by decide)

private def memFin5 (x : Fin 5) : List (Fin 5) → Bool
  | [] => false
  | y :: ys => (x.val == y.val) || memFin5 x ys

private theorem memFin5_eq_false_of_not_mem {x : Fin 5} {l : List (Fin 5)} (h : x ∉ l) :
    memFin5 x l = false := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    unfold memFin5
    have hne : x.val ≠ y.val := fun hv => h (Fin.ext hv ▸ List.Mem.head _)
    rw [nat_beq_false_of_ne hne, Bool.false_or]
    exact ih (fun hm => h (List.Mem.tail _ hm))

private theorem memFin5_finRange (x : Fin 5) : memFin5 x (List.finRange 5) = true := by
  have h : ∀ p : Fin 5, memFin5 p (List.finRange 5) = true := by decide
  exact h x

private theorem offZ5_testBit (quad : Fin 5 → Fin 5 → Bool) (u : Nat) (b : Fin 5) :
    (offZ5 quad u).testBit b.val = (!u.testBit b.val && (countEdgesSym 5 quad u b % 2 == 1)) := by
  unfold offZ5
  have hgen : ∀ (l : List (Fin 5)) (acc : Nat),
      l.Nodup →
      (l.foldl (fun a j => if u.testBit j.val then a else if countEdgesSym 5 quad u j % 2 == 1 then a ^^^ (2 ^ j.val) else a) acc).testBit b.val =
      if memFin5 b l then
        acc.testBit b.val ^^ (!u.testBit b.val && (countEdgesSym 5 quad u b % 2 == 1))
      else acc.testBit b.val := by
    intro l; induction l with
    | nil => intro acc _; rfl
    | cons x xs ih =>
      intro acc hnd
      have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
      have hx_not : x ∉ xs := (List.nodup_cons.mp hnd).1
      simp only [List.foldl_cons]
      rw [ih _ hnd_xs]
      cases Decidable.em (b = x) with
      | inl hbx =>
        subst hbx
        have hm0 : memFin5 b xs = false := memFin5_eq_false_of_not_mem hx_not
        have hm1 : memFin5 b (b :: xs) = true := by unfold memFin5; rw [nat_beq_self]; rfl
        simp only [hm0, hm1, Bool.false_eq_true, ↓reduceIte]
        cases u.testBit b.val with
        | true => simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.xor_false]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
          cases hc : (countEdgesSym 5 quad u b % 2 == 1) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
          | true =>
            simp only [↓reduceIte, Nat.testBit_xor, Nat.testBit_two_pow, decide_true]
      | inr hne =>
        have hne' : x.val ≠ b.val := fun h => hne (Fin.ext h.symm)
        have hstep : (if u.testBit x.val then acc else if countEdgesSym 5 quad u x % 2 == 1 then acc ^^^ (2 ^ x.val) else acc).testBit b.val =
            acc.testBit b.val := by
          cases u.testBit x.val with
          | true => rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            split
            · rw [Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false hne', Bool.xor_false]
            · rfl
        rw [hstep]
        have hmf : memFin5 b (x :: xs) = memFin5 b xs := by
          change ((b.val == x.val) || memFin5 b xs) = memFin5 b xs
          rw [nat_beq_false_of_ne (Ne.symm hne'), Bool.false_or]
        rw [hmf]
  have hnd5 : (List.finRange 5).Nodup := List.nodup_finRange 5
  rw [hgen (List.finRange 5) 0 hnd5, memFin5_finRange b]
  simp only [↓reduceIte, Nat.zero_testBit, Bool.false_xor]

private theorem quadSym_symm (quad : Fin 5 → Fin 5 → Bool) (i j : Fin 5) :
    quadSym quad i j = quadSym quad j i := by
  unfold quadSym
  cases Decidable.em (i.val < j.val) with
  | inl h => have h2 : ¬(j.val < i.val) := by omega
             simp only [h, h2, ↓reduceIte]
  | inr h =>
    cases Decidable.em (j.val < i.val) with
    | inl h2 => simp only [h, h2, ↓reduceIte]
    | inr h2 => simp only [h, h2, ↓reduceIte]

private theorem quadSym_self (quad : Fin 5 → Fin 5 → Bool) (i : Fin 5) :
    quadSym quad i i = false := by
  unfold quadSym; have : ¬(i.val < i.val) := Nat.lt_irrefl _; simp only [this, ↓reduceIte]

private theorem testBit_xor_two_pow (a b : Fin 5) (hab : a ≠ b) (t : Fin 5) :
    (2 ^ a.val ^^^ 2 ^ b.val).testBit t.val = (a.val == t.val || b.val == t.val) := by
  have hdec : ∀ (a b t : Fin 5), a ≠ b → (2 ^ a.val ^^^ 2 ^ b.val).testBit t.val = (a.val == t.val || b.val == t.val) := by decide
  exact hdec a b t hab

private theorem countEdgesSym_singleton (quad : Fin 5 → Fin 5 → Bool) (a j : Fin 5) :
    countEdgesSym 5 quad (2 ^ a.val) j = if quadSym quad a j then 1 else 0 := by
  unfold countEdgesSym
  have hgen : ∀ (l : List (Fin 5)) (acc : Nat), l.Nodup →
      l.foldl (fun s i => s + if (2 ^ a.val).testBit i.val && quadSym quad i j then 1 else 0) acc =
      acc + if memFin5 a l && quadSym quad a j then 1 else 0 := by
    intro l; induction l with
    | nil => intro acc _; rfl
    | cons x xs ih =>
      intro acc hnd
      have hnd_xs := (List.nodup_cons.mp hnd).2
      have hx_not := (List.nodup_cons.mp hnd).1
      simp only [List.foldl_cons]
      rw [ih _ hnd_xs, Nat.testBit_two_pow]
      cases Decidable.em (a = x) with
      | inl h =>
        subst h
        have hm0 : memFin5 a xs = false := memFin5_eq_false_of_not_mem hx_not
        have hm1 : memFin5 a (a :: xs) = true := by unfold memFin5; rw [nat_beq_self]; rfl
        simp only [hm0, hm1, decide_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      | inr h =>
        have hne : a.val ≠ x.val := fun he => h (Fin.ext he)
        have hmf : memFin5 a (x :: xs) = memFin5 a xs := by
          change ((a.val == x.val) || memFin5 a xs) = memFin5 a xs
          rw [nat_beq_false_of_ne hne, Bool.false_or]
        simp only [hne, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hmf]
  rw [hgen (List.finRange 5) 0 (List.nodup_finRange 5), memFin5_finRange a]
  simp only [Bool.true_and, Nat.zero_add]

private theorem countEdgesSym_pair (quad : Fin 5 → Fin 5 → Bool) (a b j : Fin 5) (hab : a ≠ b) :
    countEdgesSym 5 quad (2 ^ a.val ^^^ 2 ^ b.val) j =
    (if quadSym quad a j then 1 else 0) + (if quadSym quad b j then 1 else 0) := by
  unfold countEdgesSym
  have hgen : ∀ (l : List (Fin 5)) (acc : Nat), l.Nodup →
      l.foldl (fun s i => s + if (2 ^ a.val ^^^ 2 ^ b.val).testBit i.val && quadSym quad i j then 1 else 0) acc =
      acc + (if memFin5 a l && quadSym quad a j then 1 else 0) + (if memFin5 b l && quadSym quad b j then 1 else 0) := by
    intro l; induction l with
    | nil => intro acc _; rfl
    | cons x xs ih =>
      intro acc hnd
      have hnd_xs := (List.nodup_cons.mp hnd).2
      have hx_not := (List.nodup_cons.mp hnd).1
      simp only [List.foldl_cons]
      rw [ih _ hnd_xs, testBit_xor_two_pow a b hab x]
      cases Decidable.em (a = x) with
      | inl h =>
        subst h
        have hba : b.val ≠ a.val := fun hv => hab (Fin.ext hv.symm)
        have hm0 : memFin5 a xs = false := memFin5_eq_false_of_not_mem hx_not
        have hm1 : memFin5 a (a :: xs) = true := by unfold memFin5; rw [nat_beq_self]; rfl
        have hmb : memFin5 b (a :: xs) = memFin5 b xs := by
          change ((b.val == a.val) || memFin5 b xs) = memFin5 b xs
          rw [nat_beq_false_of_ne hba, Bool.false_or]
        simp only [nat_beq_self, Bool.true_or, Bool.true_and, Bool.false_and, Bool.false_eq_true, hm0, hm1, hmb, ↓reduceIte, Nat.add_zero]
      | inr ha =>
        have hae_ne : a.val ≠ x.val := fun hv => ha (Fin.ext hv)
        have hae : (a.val == x.val) = false := nat_beq_false_of_ne hae_ne
        have hma : memFin5 a (x :: xs) = memFin5 a xs := by
          change ((a.val == x.val) || memFin5 a xs) = memFin5 a xs
          rw [hae, Bool.false_or]
        cases Decidable.em (b = x) with
        | inl hb =>
          subst hb
          have hm0 : memFin5 b xs = false := memFin5_eq_false_of_not_mem hx_not
          have hm1 : memFin5 b (b :: xs) = true := by unfold memFin5; rw [nat_beq_self]; rfl
          simp only [hae, nat_beq_self, Bool.false_or, Bool.true_and, Bool.false_and, Bool.false_eq_true, hma, hm0, hm1, ↓reduceIte, Nat.add_zero]
          cases quadSym quad b j <;> omega
        | inr hb =>
          have hbe_ne : b.val ≠ x.val := fun hv => hb (Fin.ext hv)
          have hbe : (b.val == x.val) = false := nat_beq_false_of_ne hbe_ne
          have hmb : memFin5 b (x :: xs) = memFin5 b xs := by
            change ((b.val == x.val) || memFin5 b xs) = memFin5 b xs
            rw [hbe, Bool.false_or]
          simp only [hae, hbe, Bool.false_or, Bool.false_and, Bool.false_eq_true, hma, hmb, ↓reduceIte, Nat.add_zero]
  rw [hgen (List.finRange 5) 0 (List.nodup_finRange 5), memFin5_finRange a, memFin5_finRange b]
  simp only [Bool.true_and, Nat.zero_add]

private theorem k5_graph_killed_alg (quad : Fin 5 → Fin 5 → Bool)
    (hnotE : ∃ i j : Fin 5, i.val < j.val ∧ quad i j = true)
    (hnotK : ∃ i j : Fin 5, i.val < j.val ∧ quad i j = false) :
    ∃ u : Nat, u < 32 ∧ isSignFreeForbidden (popcnt 5 (offZ5 quad u)) (popcnt 5 u) = true := by
  rcases hnotE with ⟨iE, jE, hiE, hqE⟩
  rcases hnotK with ⟨iK, jK, hiK, hqK⟩
  have h5_pop1 : ∀ p : Fin 5, popcnt 5 (2 ^ p.val) = 1 := by decide
  have h5_lt : ∀ p : Fin 5, 2 ^ p.val < 32 := by decide
  have h5_pop2 : ∀ a b : Fin 5, a ≠ b → popcnt 5 (2 ^ a.val ^^^ 2 ^ b.val) = 2 := by decide
  have h5_nz_le : ∀ w u : Nat, u < 32 → w < 32 → (∀ i : Fin 5, u.testBit i.val = true → w.testBit i.val = false) →
      popcnt 5 w + popcnt 5 u ≤ 5 := by
    intro w u hu hw hdisj
    have hsub : w = w &&& (31 ^^^ u) := by
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_xor]
      cases Decidable.em (i < 5) with
      | inr hge =>
        have hpow : 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ i by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw hpow)]; rfl
      | inl hi =>
        have h31 : (31 : Nat).testBit i = true := (by decide : ∀ p : Fin 5, (31 : Nat).testBit p.val = true) ⟨i, hi⟩
        rw [h31]
        cases hu_i : u.testBit i with
        | false => simp only [Bool.true_xor, Bool.not_false, Bool.and_true]
        | true => simp only [Bool.true_xor, Bool.not_true, Bool.and_false, hdisj ⟨i, hi⟩ hu_i]
    rw [hsub]; exact popcnt5_sub_le w u hu
  have hoff_disj : ∀ (u : Nat) (i : Fin 5), u.testBit i.val = true → (offZ5 quad u).testBit i.val = false := by
    intro u i hi; rw [offZ5_testBit, hi]; rfl
  -- Check if any vertex `a` has odd degree!
  let deg : Fin 5 → Nat := fun a => popcnt 5 (offZ5 quad (2 ^ a.val))
  cases hf : (List.finRange 5).find? (fun a => deg a % 2 == 1) with
  | some a =>
    have hfs := List.find?_some hf
    have ha_odd : deg a % 2 = 1 := nat_beq_eq_true_iff.mp hfs
    refine ⟨2 ^ a.val, h5_lt a, ?_⟩
    rw [h5_pop1 a]
    have hle : deg a + 1 ≤ 5 := by
      have h := h5_nz_le (offZ5 quad (2 ^ a.val)) (2 ^ a.val) (h5_lt a) (offZ5_lt quad _) (hoff_disj _)
      rw [h5_pop1 a] at h; exact h
    change isSignFreeForbidden (deg a) 1 = true
    cases Decidable.em (deg a = 1) with
    | inl h => rw [h]; rfl
    | inr hne => have h3 : deg a = 3 := by omega
                 rw [h3]; rfl
  | none =>
    have hall_even : ∀ a : Fin 5, deg a % 2 = 0 := by
      intro a
      have h := List.find?_eq_none.mp hf a (List.mem_finRange a)
      simp only [nat_beq_eq_true_iff] at h; omega
    -- Helper: `deg a = 0 → ∀ x, quadSym quad a x = false` and `deg a = 4 → ∀ x ≠ a, quadSym quad a x = true`
    have hdeg_bit : ∀ a x : Fin 5, (offZ5 quad (2 ^ a.val)).testBit x.val = quadSym quad a x := by
      intro a x; rw [offZ5_testBit, Nat.testBit_two_pow, countEdgesSym_singleton]
      cases Decidable.em (a = x) with
      | inl h => subst h; simp only [decide_true, Bool.not_true, Bool.false_and, quadSym_self]
      | inr h =>
        have hne : a.val ≠ x.val := fun he => h (Fin.ext he)
        simp only [hne, decide_false, Bool.not_false, Bool.true_and]
        cases quadSym quad a x <;> rfl
    have hdeg0_noedge : ∀ a : Fin 5, deg a = 0 → ∀ x : Fin 5, quadSym quad a x = false := by
      intro a h0 x
      have hz : offZ5 quad (2 ^ a.val) = 0 := (popcnt5_eq_zero_iff _ (offZ5_lt quad _)).mp h0
      rw [← hdeg_bit a x, hz, Nat.zero_testBit]
    have hdeg4_alledge : ∀ a : Fin 5, deg a = 4 → ∀ x : Fin 5, x ≠ a → quadSym quad a x = true := by
      intro a h4 x hxa
      have hfull : ∀ (w : Fin 32) (p : Fin 5), w.val.testBit p.val = false → popcnt 5 w.val = 4 →
          ∀ q : Fin 5, q ≠ p → w.val.testBit q.val = true := by decide
      rw [← hdeg_bit a x]
      exact hfull ⟨offZ5 quad (2 ^ a.val), offZ5_lt quad _⟩ a (by rw [hdeg_bit, quadSym_self]) h4 x hxa
    -- Find a vertex `a` with `deg a = 2`!
    have hex_deg2 : ∃ a : Fin 5, deg a = 2 := by
      cases hf2 : (List.finRange 5).find? (fun a => deg a == 2) with
      | some a =>
        have hfs2 := List.find?_some hf2
        exact ⟨a, nat_beq_eq_true_iff.mp hfs2⟩
      | none =>
        exfalso
        have hno2 : ∀ a : Fin 5, deg a = 0 ∨ deg a = 4 := by
          intro a
          have hne2 : deg a ≠ 2 := by
            have h := List.find?_eq_none.mp hf2 a (List.mem_finRange a)
            simp only [nat_beq_eq_true_iff] at h; exact h
          have hev := hall_even a
          have hle : deg a + 1 ≤ 5 := by
            have h := h5_nz_le (offZ5 quad (2 ^ a.val)) (2 ^ a.val) (h5_lt a) (offZ5_lt quad _) (hoff_disj _)
            rw [h5_pop1 a] at h; exact h
          cases Decidable.em (deg a = 0) with
          | inl h0 => exact Or.inl h0
          | inr hnz => exact Or.inr (by omega)
        have hqs_ij : quadSym quad iE jE = true := by unfold quadSym; simp only [hiE, hqE, ↓reduceIte]
        have hqs_pq : quadSym quad iK jK = false := by unfold quadSym; simp only [hiK, hqK, ↓reduceIte]
        have hi4 : deg iE = 4 := by
          rcases hno2 iE with h0 | h4
          · rw [hdeg0_noedge iE h0 jE] at hqs_ij; cases hqs_ij
          · exact h4
        have hp0 : deg iK = 0 := by
          rcases hno2 iK with h0 | h4
          · exact h0
          · have hqp : jK ≠ iK := fun h => by subst h; omega
            rw [hdeg4_alledge iK h4 jK hqp] at hqs_pq; cases hqs_pq
        have hip : iK ≠ iE := fun h => by subst h; omega
        have h1 := hdeg4_alledge iE hi4 iK hip
        rw [quadSym_symm, hdeg0_noedge iK hp0 iE] at h1; cases h1
    rcases hex_deg2 with ⟨a, ha2⟩
    -- Pick a neighbor `b` (`quadSym a b = true`) and a non-neighbor `d ≠ a` (`quadSym a d = false`)!
    have hex_nb : ∃ b : Fin 5, quadSym quad a b = true := by
      cases hfnb : (List.finRange 5).find? (fun x => quadSym quad a x) with
      | some b => exact ⟨b, List.find?_some hfnb⟩
      | none =>
        exfalso
        have hz : offZ5 quad (2 ^ a.val) = 0 := by
          apply Nat.eq_of_testBit_eq; intro i; rw [Nat.zero_testBit]
          cases Decidable.em (i < 5) with
          | inl hi =>
            rw [hdeg_bit a ⟨i, hi⟩]
            have h := List.find?_eq_none.mp hfnb ⟨i, hi⟩ (List.mem_finRange _)
            cases hc : quadSym quad a ⟨i, hi⟩ with | false => rfl | true => exact False.elim (h hc)
          | inr hge =>
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (offZ5_lt quad _) (Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ i by omega)))
        have : deg a = 0 := by dsimp only [deg]; rw [hz]; rfl
        omega
    have hex_nonb : ∃ d : Fin 5, d ≠ a ∧ quadSym quad a d = false := by
      cases hfnon : (List.finRange 5).find? (fun x => (x.val != a.val) && !quadSym quad a x) with
      | some d =>
        have hs := List.find?_some hfnon
        simp only [Bool.and_eq_true, nat_bne_eq_true_iff, Bool.not_eq_true'] at hs
        exact ⟨d, fun h => hs.1 (congrArg Fin.val h), hs.2⟩
      | none =>
        exfalso
        have hall : offZ5 quad (2 ^ a.val) = 31 ^^^ 2 ^ a.val := by
          apply Nat.eq_of_testBit_eq; intro i
          cases Decidable.em (i < 5) with
          | inr hge =>
            have hpow : 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ i by omega)
            rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (offZ5_lt quad _) hpow),
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow (n := 5) (by decide) (h5_lt a)) hpow)]
          | inl hi =>
            have h31 : (31 : Nat).testBit i = true := (by decide : ∀ p : Fin 5, (31 : Nat).testBit p.val = true) ⟨i, hi⟩
            rw [hdeg_bit a ⟨i, hi⟩, Nat.testBit_xor, h31, Nat.testBit_two_pow]
            cases Decidable.em (a.val = i) with
            | inl he => have hx : (⟨i, hi⟩ : Fin 5) = a := Fin.ext he.symm
                        rw [hx, quadSym_self, he]; simp only [decide_true, Bool.true_xor, Bool.not_true]
            | inr hne =>
              have h := List.find?_eq_none.mp hfnon ⟨i, hi⟩ (List.mem_finRange _)
              simp only [hne, decide_false, Bool.true_xor]
              cases hq : quadSym quad a ⟨i, hi⟩ with
              | true => rfl
              | false =>
                exfalso; apply h
                have hba : (i != a.val) = true := nat_bne_eq_true_iff.mpr (Ne.symm hne)
                change ((i != a.val) && !quadSym quad a ⟨i, hi⟩) = true
                rw [hba, hq]; rfl
        have h4 : popcnt 5 (31 ^^^ 2 ^ a.val) = 4 := (by decide : ∀ p : Fin 5, popcnt 5 (31 ^^^ 2 ^ p.val) = 4) a
        have : deg a = 4 := by dsimp only [deg]; rw [hall, h4]
        omega
    rcases hex_nb with ⟨b, hab_edge⟩
    rcases hex_nonb with ⟨d, hda, had_non⟩
    have hab : a ≠ b := fun h => by subst h; rw [quadSym_self] at hab_edge; cases hab_edge
    have hbd : b ≠ d := fun h => by subst h; rw [hab_edge] at had_non; cases had_non
    let u1 := 2 ^ a.val ^^^ 2 ^ d.val
    have hu1_lt : u1 < 32 := Nat.xor_lt_two_pow (n := 5) (h5_lt a) (h5_lt d)
    have hpop_u1 : popcnt 5 u1 = 2 := h5_pop2 a d hda.symm
    cases Decidable.em (offZ5 quad u1 = 0) with
    | inr hnz1 =>
      refine ⟨u1, hu1_lt, ?_⟩
      rw [hpop_u1]
      have hpos : popcnt 5 (offZ5 quad u1) ≠ 0 := fun h0 => hnz1 ((popcnt5_eq_zero_iff _ (offZ5_lt quad _)).mp h0)
      have hle : popcnt 5 (offZ5 quad u1) + 2 ≤ 5 := by
        have h := h5_nz_le (offZ5 quad u1) u1 hu1_lt (offZ5_lt quad _) (hoff_disj _)
        rw [hpop_u1] at h; exact h
      cases Decidable.em (popcnt 5 (offZ5 quad u1) = 1) with
      | inl h => rw [h]; rfl
      | inr hne1 =>
        cases Decidable.em (popcnt 5 (offZ5 quad u1) = 2) with
        | inl h => rw [h]; rfl
        | inr hne2 => have h3 : popcnt 5 (offZ5 quad u1) = 3 := by omega
                      rw [h3]; rfl
    | inl hz1 =>
      have hb_bit := congrArg (fun n => n.testBit b.val) hz1
      rw [offZ5_testBit, Nat.zero_testBit] at hb_bit
      have hu1_b : u1.testBit b.val = false := by
        dsimp only [u1]; rw [testBit_xor_two_pow a d hda.symm b]
        rw [nat_beq_false_of_ne (fun hv => hab (Fin.ext hv)),
            nat_beq_false_of_ne (fun hv => hbd.symm (Fin.ext hv))]; rfl
      rw [hu1_b, countEdgesSym_pair quad a d b hda.symm, hab_edge] at hb_bit
      have hdb_edge : quadSym quad d b = true := by
        cases hdb : quadSym quad d b with
        | true => rfl
        | false => rw [hdb] at hb_bit; cases hb_bit
      let u2 := 2 ^ a.val ^^^ 2 ^ b.val
      have hu2_lt : u2 < 32 := Nat.xor_lt_two_pow (n := 5) (h5_lt a) (h5_lt b)
      have hpop_u2 : popcnt 5 u2 = 2 := h5_pop2 a b hab
      have hnz2 : offZ5 quad u2 ≠ 0 := by
        intro h0
        have hd_bit := congrArg (fun n => n.testBit d.val) h0
        rw [offZ5_testBit, Nat.zero_testBit] at hd_bit
        have hu2_d : u2.testBit d.val = false := by
          dsimp only [u2]; rw [testBit_xor_two_pow a b hab d]
          rw [nat_beq_false_of_ne (fun hv => hda.symm (Fin.ext hv)),
              nat_beq_false_of_ne (fun hv => hbd (Fin.ext hv))]; rfl
        rw [hu2_d, countEdgesSym_pair quad a b d hab, had_non, quadSym_symm, hdb_edge] at hd_bit
        cases hd_bit
      refine ⟨u2, hu2_lt, ?_⟩
      rw [hpop_u2]
      have hpos : popcnt 5 (offZ5 quad u2) ≠ 0 := fun h0 => hnz2 ((popcnt5_eq_zero_iff _ (offZ5_lt quad _)).mp h0)
      have hle : popcnt 5 (offZ5 quad u2) + 2 ≤ 5 := by
        have h := h5_nz_le (offZ5 quad u2) u2 hu2_lt (offZ5_lt quad _) (hoff_disj _)
        rw [hpop_u2] at h; exact h
      cases Decidable.em (popcnt 5 (offZ5 quad u2) = 1) with
      | inl h => rw [h]; rfl
      | inr hne1 =>
        cases Decidable.em (popcnt 5 (offZ5 quad u2) = 2) with
        | inl h => rw [h]; rfl
        | inr hne2 => have h3 : popcnt 5 (offZ5 quad u2) = 3 := by omega
                      rw [h3]; rfl

/-! ### Membership of Any `CanonRay 5` Basis in `rrefBases5 k` -/

private theorem mem_rrefBasesAux_of_rref {n k : Nat}
    (start : Nat) (pivs : List Nat)
    (hpivs_lt : ∀ p ∈ pivs, p < start)
    (piv : Fin k → Fin n) (bas : Fin k → Nat)
    (hstart : ∀ i : Fin k, start ≤ (piv i).val)
    (hmono : ∀ i j : Fin k, i.val < j.val → (piv i).val < (piv j).val)
    (hbas_msb : ∀ r : Fin k, (bas r).testBit (piv r).val = true ∧
                             ∀ i, (piv r).val < i → (bas r).testBit i = false)
    (hbas_rref : ∀ r s : Fin k, r ≠ s → (bas r).testBit (piv s).val = false)
    (hbas_pivs : ∀ r : Fin k, ∀ p ∈ pivs, (bas r).testBit p = false) :
    (List.finRange k).map bas ∈ rrefBasesAux n k start pivs := by
  induction k generalizing start pivs with
  | zero => exact List.Mem.head _
  | succ m ih =>
    unfold rrefBasesAux
    rw [List.mem_flatMap]
    let p0 := (piv ⟨0, Nat.zero_lt_succ m⟩).val
    have hp0_ge : start ≤ p0 := hstart ⟨0, Nat.zero_lt_succ m⟩
    have hp0_lt : p0 < n := (piv ⟨0, Nat.zero_lt_succ m⟩).isLt
    refine ⟨p0 - start, List.mem_range.mpr (by omega), ?_⟩
    have hpd : start + (p0 - start) = p0 := by omega
    rw [hpd, List.mem_flatMap]
    let lowerFree := (List.range p0).filter (fun b => !pivs.contains b)
    -- Construct `bmask` from the bits of `bas 0` at `lowerFree`!
    let bmask := (List.range lowerFree.length).foldl
      (fun acc i => if (bas ⟨0, Nat.zero_lt_succ m⟩).testBit (lowerFree.getD i 0) then acc ^^^ (2 ^ i) else acc) 0
    have hbmask_lt : bmask < 2 ^ lowerFree.length := by
      have hgen : ∀ (t : Nat),
          (List.range t).foldl
            (fun acc i => if (bas ⟨0, Nat.zero_lt_succ m⟩).testBit (lowerFree.getD i 0) then acc ^^^ (2 ^ i) else acc) 0 < 2 ^ t := by
        intro t; induction t with
        | zero => exact Nat.two_pow_pos 0
        | succ r ir =>
          rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
          have hpow : 2 ^ r < 2 ^ (r + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos r; omega
          have hir' : (List.range r).foldl
              (fun acc i => if (bas ⟨0, Nat.zero_lt_succ m⟩).testBit (lowerFree.getD i 0) then acc ^^^ (2 ^ i) else acc) 0 < 2 ^ (r + 1) :=
            Nat.lt_trans ir hpow
          cases (bas ⟨0, Nat.zero_lt_succ m⟩).testBit (lowerFree.getD r 0) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hir'
          | true => simp only [↓reduceIte]; exact Nat.xor_lt_two_pow hir' hpow
      exact hgen lowerFree.length
    -- Helper: bit `i < t` of `bmask` equals `(bas 0).testBit (lowerFree.getD i 0)`!
    have hbmask_bit : ∀ i, i < lowerFree.length →
        bmask.testBit i = (bas ⟨0, Nat.zero_lt_succ m⟩).testBit (lowerFree.getD i 0) := by
      have hgen : ∀ (t i : Nat),
          ((List.range t).foldl
            (fun acc r => if (bas ⟨0, Nat.zero_lt_succ m⟩).testBit (lowerFree.getD r 0) then acc ^^^ (2 ^ r) else acc) 0).testBit i =
          if i < t then (bas ⟨0, Nat.zero_lt_succ m⟩).testBit (lowerFree.getD i 0) else false := by
        intro t; induction t with
        | zero => intro i; simp [Nat.zero_testBit]
        | succ r ir =>
          intro i; rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
          cases htb : (bas ⟨0, Nat.zero_lt_succ m⟩).testBit (lowerFree.getD r 0) with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ir i]
            cases Decidable.em (i = r) with
            | inl he => subst he; simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte, htb]
            | inr hne =>
              cases Decidable.em (i < r) with
              | inl h =>
                have h2 : i < r + 1 := by omega
                simp only [h, h2, ↓reduceIte]
              | inr h =>
                have h2 : ¬(i < r + 1) := by omega
                simp only [h, h2, ↓reduceIte]
          | true =>
            simp only [↓reduceIte, Nat.testBit_xor, ir i, Nat.testBit_two_pow]
            cases Decidable.em (i = r) with
            | inl he => subst he; simp only [Nat.lt_irrefl, Nat.lt_succ_self, decide_true, ↓reduceIte, htb, Bool.false_xor]
            | inr hne =>
              have hne' : r ≠ i := Ne.symm hne
              simp only [hne', decide_false, Bool.xor_false]
              cases Decidable.em (i < r) with
              | inl h => simp [h, show i < r + 1 by omega]
              | inr h => simp [h, show ¬(i < r + 1) by omega]
      intro i hi; rw [hgen lowerFree.length i]; simp [hi]
    -- Show reconstructed `vec` equals `bas 0`!
    have hlf_nodup : ∀ i j : Nat, i < lowerFree.length → j < lowerFree.length → i < j →
        lowerFree.getD i 0 < lowerFree.getD j 0 := by
      have hfilt : ∀ (l : List Nat) (p : Nat → Bool),
          (∀ i j, i < l.length → j < l.length → i < j → l.getD i 0 < l.getD j 0) →
          ∀ i j, i < (l.filter p).length → j < (l.filter p).length → i < j →
            (l.filter p).getD i 0 < (l.filter p).getD j 0 := by
        intro l p; induction l with
        | nil => intro _ _ _ hi; cases hi
        | cons hd tl it =>
          intro hmono_l
          have htl : ∀ i j, i < tl.length → j < tl.length → i < j → tl.getD i 0 < tl.getD j 0 :=
            fun i j hi hj hij => hmono_l (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
          have hhd_lt : ∀ x ∈ tl, hd < x := by
            intro x hx; rcases List.get_of_mem hx with ⟨⟨idx, hidx⟩, rfl⟩
            have h := hmono_l 0 (idx + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hidx) (Nat.zero_lt_succ _)
            simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at h
            have hget : tl[idx]? = some (tl.get ⟨idx, hidx⟩) := List.getElem?_eq_getElem hidx
            rw [hget] at h; exact h
          simp only [List.filter_cons]
          cases p hd with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact it htl
          | true =>
            simp only [↓reduceIte]; intro i j hi hj hij
            cases i with
            | zero =>
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                have hj' : j' < (tl.filter p).length := Nat.lt_of_succ_lt_succ hj
                have hget : (tl.filter p)[j']? = some ((tl.filter p)[j']'hj') := List.getElem?_eq_getElem hj'
                rw [hget]; simp only [Option.getD_some]
                have hmem : (tl.filter p)[j']'hj' ∈ tl := (List.mem_filter.mp (List.getElem_mem hj')).1
                exact hhd_lt _ hmem
            | succ i' =>
              cases j with
              | zero => omega
              | succ j' =>
                exact it htl i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)
      exact hfilt (List.range p0) _ (fun i j hi hj hij => by
        simp only [List.getD, List.getElem?_range (List.length_range ▸ hi),
                   List.getElem?_range (List.length_range ▸ hj), Option.getD_some]; exact hij)
    have hlf_lt : ∀ i, i < lowerFree.length → lowerFree.getD i 0 < p0 := by
      intro i hi
      have hget : lowerFree[i]? = some (lowerFree[i]'hi) := List.getElem?_eq_getElem hi
      simp only [List.getD, hget, Option.getD_some]
      exact List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hi)).1
    have hvec_eq : (List.range lowerFree.length).foldl
        (fun acc i => if bmask.testBit i then acc ^^^ (2 ^ (lowerFree.getD i 0)) else acc)
        (2 ^ p0) = bas ⟨0, Nat.zero_lt_succ m⟩ := by
      -- Check bit by bit for every `b : Nat`!
      apply Nat.eq_of_testBit_eq; intro b
      have hfold_bit : ∀ (t : Nat) (ht : t ≤ lowerFree.length),
          ((List.range t).foldl
            (fun acc i => if bmask.testBit i then acc ^^^ (2 ^ (lowerFree.getD i 0)) else acc)
            (2 ^ p0)).testBit b =
          if b = p0 then true
          else if (List.range t).any (fun i => lowerFree.getD i 0 == b) then (bas ⟨0, Nat.zero_lt_succ m⟩).testBit b
          else false := by
        intro t; induction t with
        | zero =>
          intro _; simp only [List.range_zero, List.foldl_nil, List.any_nil, Nat.testBit_two_pow]
          cases Decidable.em (b = p0) with
          | inl h => subst h; simp only [decide_true, ↓reduceIte]
          | inr h =>
            have hne : p0 ≠ b := Ne.symm h
            simp only [h, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
        | succ r ir =>
          intro hr
          have hany_succ : (List.range (r + 1)).any (fun i => lowerFree.getD i 0 == b) =
              ((List.range r).any (fun i => lowerFree.getD i 0 == b) || (lowerFree.getD r 0 == b)) := by
            rw [List.range_succ, List.any_append]; simp only [List.any_cons, List.any_nil, Bool.or_false]
          rw [hany_succ, List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
          have hir := ir (by omega)
          have hbm := hbmask_bit r (by omega)
          have hne_p0 : lowerFree.getD r 0 ≠ p0 := Nat.ne_of_lt (hlf_lt r (by omega))
          cases hbr : (bas ⟨0, Nat.zero_lt_succ m⟩).testBit (lowerFree.getD r 0) with
          | false =>
            rw [hbm, hbr]; simp only [Bool.false_eq_true, ↓reduceIte, hir, hany_succ]
            cases Decidable.em (b = p0) with
            | inl h => simp only [h, ↓reduceIte]
            | inr h =>
              simp only [h, ↓reduceIte]
              cases (List.range r).any (fun i => lowerFree.getD i 0 == b) with
              | true => simp only [Bool.true_or, ↓reduceIte]
              | false =>
                simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                cases hrb : (lowerFree.getD r 0 == b) with
                | false => rfl
                | true =>
                  have heq : lowerFree.getD r 0 = b := Nat.eq_of_beq_eq_true hrb
                  simp only [↓reduceIte]; rw [← heq, hbr]
          | true =>
            rw [hbm, hbr]; simp only [↓reduceIte, Nat.testBit_xor, hir, Nat.testBit_two_pow, hany_succ]
            cases Decidable.em (b = p0) with
            | inl h => subst h; simp only [hne_p0, decide_false, ↓reduceIte, Bool.xor_false]
            | inr h =>
              simp only [h, ↓reduceIte]
              cases Decidable.em (lowerFree.getD r 0 = b) with
              | inl heq =>
                have hany0 : (List.range r).any (fun i => lowerFree.getD i 0 == b) = false := by
                  cases hc : (List.range r).any (fun i => lowerFree.getD i 0 == b) with
                  | false => rfl
                  | true =>
                    exfalso
                    have ⟨i, hi_mem, hi_eq⟩ := List.any_eq_true.mp hc
                    have hi_lt : i < r := List.mem_range.mp hi_mem
                    have hib : lowerFree.getD i 0 = b := Nat.eq_of_beq_eq_true hi_eq
                    have hlt := hlf_nodup i r (by omega) (by omega) hi_lt
                    omega
                have hrb : (lowerFree.getD r 0 == b) = true := by rw [heq]; exact nat_beq_self b
                rw [hany0, hrb, heq]
                simp only [decide_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
                rw [← heq, hbr]
              | inr hne =>
                have hrb : (lowerFree.getD r 0 == b) = false := nat_beq_false_of_ne hne
                simp only [hne, decide_false, hrb, Bool.or_false, Bool.xor_false]
      rw [hfold_bit lowerFree.length (Nat.le_refl _)]
      cases Decidable.em (b = p0) with
      | inl h => subst h; simp only [↓reduceIte]; exact ((hbas_msb ⟨0, Nat.zero_lt_succ m⟩).1).symm
      | inr hne =>
        simp only [hne, ↓reduceIte]
        cases Decidable.em (b < p0) with
        | inr hge =>
          have hno : (List.range lowerFree.length).any (fun i => lowerFree.getD i 0 == b) = false := by
            cases hc : (List.range lowerFree.length).any (fun i => lowerFree.getD i 0 == b) with
            | false => rfl
            | true =>
              exfalso
              have ⟨i, hi_mem, hi_eq⟩ := List.any_eq_true.mp hc
              have := hlf_lt i (List.mem_range.mp hi_mem)
              have := Nat.eq_of_beq_eq_true hi_eq
              omega
          simp only [hno, Bool.false_eq_true, ↓reduceIte]
          exact ((hbas_msb ⟨0, Nat.zero_lt_succ m⟩).2 b (by omega)).symm
        | inl hlt =>
          cases hcont : pivs.contains b with
          | true =>
            have hmem_p : b ∈ pivs := list_contains_nat_iff.mp hcont
            have hno : (List.range lowerFree.length).any (fun i => lowerFree.getD i 0 == b) = false := by
              cases hc : (List.range lowerFree.length).any (fun i => lowerFree.getD i 0 == b) with
              | false => rfl
              | true =>
                exfalso
                have ⟨i, hi_mem, hi_eq⟩ := List.any_eq_true.mp hc
                have hi : i < lowerFree.length := List.mem_range.mp hi_mem
                have hib : lowerFree.getD i 0 = b := Nat.eq_of_beq_eq_true hi_eq
                have hget : lowerFree[i]? = some (lowerFree[i]'hi) := List.getElem?_eq_getElem hi
                simp only [List.getD, hget, Option.getD_some] at hib
                have hfilt_b := (List.mem_filter.mp (List.getElem_mem hi)).2
                rw [hib, hcont] at hfilt_b; cases hfilt_b
            simp only [hno, Bool.false_eq_true, ↓reduceIte]
            exact (hbas_pivs ⟨0, Nat.zero_lt_succ m⟩ b hmem_p).symm
          | false =>
            have hmem_lf : b ∈ lowerFree := List.mem_filter.mpr ⟨List.mem_range.mpr hlt, by simp only [hcont]; rfl⟩
            rcases List.get_of_mem hmem_lf with ⟨⟨idx, hidx⟩, hget⟩
            have hex : (List.range lowerFree.length).any (fun i => lowerFree.getD i 0 == b) = true := by
              apply List.any_eq_true.mpr
              refine ⟨idx, List.mem_range.mpr hidx, ?_⟩
              have hg : lowerFree[idx]? = some (lowerFree[idx]'hidx) := List.getElem?_eq_getElem hidx
              simp only [List.getD, hg, Option.getD_some]
              have hget' : lowerFree[idx]'hidx = b := hget
              rw [hget']; exact nat_beq_self b
            simp only [hex, ↓reduceIte]
    refine ⟨bmask, List.mem_range.mpr hbmask_lt, ?_⟩
    rw [List.mem_map]
    -- Apply `ih` to the remaining `m` rows!
    have hrest := ih (p0 + 1) (pivs ++ [p0])
      (fun p hp => by
        rw [List.mem_append, List.mem_singleton] at hp
        rcases hp with h1 | h2
        · have := hpivs_lt p h1; omega
        · omega)
      (fun i => piv ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => bas ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => by have := hmono ⟨0, Nat.zero_lt_succ m⟩ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (Nat.zero_lt_succ _); omega)
      (fun i j hij => hmono ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Nat.succ_lt_succ hij))
      (fun r => hbas_msb ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)
      (fun r s hrs => hbas_rref ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩
        (fun h => hrs (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))))
      (fun r p hp => by
        rw [List.mem_append, List.mem_singleton] at hp
        rcases hp with h1 | h2
        · exact hbas_pivs ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ p h1
        · rw [h2]; exact hbas_rref ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ ⟨0, Nat.zero_lt_succ m⟩
            (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))
    refine ⟨(List.finRange m).map (fun i => bas ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), hrest, ?_⟩
    rw [hvec_eq, List.finRange_succ, List.map_cons, List.map_map]; rfl

theorem canonRay_basis_mem_rrefBases5 (r : CanonRay 5) :
    (List.finRange r.k).map r.basis ∈ rrefBases5 r.k :=
  mem_rrefBasesAux_of_rref 0 [] (fun _ h => by cases h) r.pivots r.basis
    (fun _ => Nat.zero_le _) r.piv_mono r.bas_msb r.bas_rref (fun _ _ h => by cases h)

/-! ### Helper: `hasPureVKill` Implies a Forbidden `PauliEigen 5` on `canonVec 5 r`! -/

private theorem list_all_true {α : Type} {l : List α} {p : α → Bool} (h : l.all p = true) :
    ∀ a ∈ l, p a = true := by
  induction l with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    intro a hm; cases hm with
    | head => exact h.1
    | tail _ hm' => exact ih h.2 a hm'

private theorem list_any_true {α : Type} {l : List α} {p : α → Bool} (h : l.any p = true) :
    ∃ a ∈ l, p a = true := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    rcases h with hx | hxs
    · exact ⟨x, List.Mem.head _, hx⟩
    · rcases ih hxs with ⟨a, hm, ha⟩; exact ⟨a, List.Mem.tail _ hm, ha⟩

private theorem xorList_eq_xorLin {k : Nat} (bas : Fin k → Nat) (c : Nat) :
    xorList ((List.finRange k).map bas) c = xorLin k bas c := by
  unfold xorList; rw [List.length_map, List.length_finRange]
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
    have hget : ((List.finRange (m + 1)).map bas).getD m 0 = bas ⟨m, Nat.lt_succ_self m⟩ := by
      have hm : m < ((List.finRange (m + 1)).map bas).length := by simp
      simp [List.getD, List.getElem?_eq_getElem hm]
    have hpre : (List.range m).foldl (fun acc r => if c.testBit r then acc ^^^ ((List.finRange (m + 1)).map bas).getD r 0 else acc) 0 =
        (List.range m).foldl (fun acc r => if c.testBit r then acc ^^^ ((List.finRange m).map (fun i => bas ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).getD r 0 else acc) 0 := by
      have hgen : ∀ (t : Nat) (ht : t ≤ m),
          (List.range t).foldl (fun acc r => if c.testBit r then acc ^^^ ((List.finRange (m + 1)).map bas).getD r 0 else acc) 0 =
          (List.range t).foldl (fun acc r => if c.testBit r then acc ^^^ ((List.finRange m).map (fun i => bas ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).getD r 0 else acc) 0 := by
        intro t; induction t with
        | zero => intro _; rfl
        | succ j ij =>
          intro hj
          rw [List.range_succ, List.foldl_append, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil, ij (by omega)]
          have h1 : ((List.finRange (m + 1)).map bas).getD j 0 = bas ⟨j, by omega⟩ := by
            have hlt : j < ((List.finRange (m + 1)).map bas).length := by simp; omega
            simp [List.getD, List.getElem?_eq_getElem hlt]
          have h2 : ((List.finRange m).map (fun i => bas ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).getD j 0 = bas ⟨j, by omega⟩ := by
            have hlt : j < ((List.finRange m).map (fun i => bas ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).length := by simp; omega
            simp [List.getD, List.getElem?_eq_getElem hlt]
          rw [h1, h2]
      exact hgen m (Nat.le_refl m)
    rw [hpre, hget, ih (fun i => bas ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    change _ = xorLin m (fun i => bas ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) c ^^^ (if c.testBit m then bas ⟨m, Nat.lt_succ_self m⟩ else 0)
    cases c.testBit m <;> simp

theorem forbidden_of_hasPureVKill (r : CanonRay 5)
    (hkill : hasPureVKill ((List.finRange r.k).map r.basis) = true) :
    ∃ a b s, a < 32 ∧ b < 32 ∧ s < 2 ∧ isForbiddenPauli5 a b s = true ∧ PauliEigen 5 a b s (canonVec 5 r) := by
  unfold hasPureVKill at hkill
  rcases list_any_true hkill with ⟨c0, _, hc0⟩
  rcases list_any_true hc0 with ⟨vp, hvp_mem, ho1⟩
  rw [List.mem_filter] at hvp_mem
  have hvp_lt : vp < 32 := List.mem_range.mp hvp_mem.1
  have hvp_all : ((List.finRange r.k).map r.basis).all (fun bj => popcnt 5 (vp &&& bj) % 2 == 0) = true :=
    (Bool.and_eq_true _ _).mp hvp_mem.2 |>.2
  have hvp_orth : ∀ j : Fin r.k, popcnt 5 (vp &&& r.basis j) % 2 = 0 := by
    intro j
    have hmem_j : r.basis j ∈ (List.finRange r.k).map r.basis := List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    exact of_decide_eq_true (list_all_true hvp_all (r.basis j) hmem_j)
  let c_u := c0 + 1
  let u := xorLin r.k r.basis c_u
  have hu_lt : u < 32 := xorLin_lt r.basis r.bas_lt c_u
  have hu_eq : xorList ((List.finRange r.k).map r.basis) c_u = u := xorList_eq_xorLin r.basis c_u
  rw [hu_eq] at ho1
  let z0 := mkZ0 r.pivots (reqBit r.k r.lin r.quad c_u)
  have hz0_lt : z0 < 32 := mkZ0_lt r.pivots _
  rcases o1Kill_sound u vp z0 hu_lt hvp_lt hz0_lt ho1 with hforb0 | hforb1
  · have hpar0 : ∀ j : Fin r.k, popcnt 5 (z0 &&& r.basis j) % 2 = reqBit r.k r.lin r.quad c_u j := by
      intro j
      have h := mkZ0_and_basis r.pivots r.basis (reqBit r.k r.lin r.quad c_u) (fun t => (r.bas_msb t).1) r.bas_rref j
      dsimp only [z0]
      have hlt : reqBit r.k r.lin r.quad c_u j < 2 := Nat.mod_lt _ (by decide)
      omega
    rcases canonVec_pauliEigen_of_parity r c_u z0 hpar0 with ⟨hs_lt, heig⟩
    refine ⟨u, z0, _, hu_lt, hz0_lt, hs_lt, ?_, heig⟩
    simp [isForbiddenPauli5, hforb0]
  · let z := z0 ^^^ vp
    have hz_lt : z < 32 := Nat.xor_lt_two_pow (n := 5) hz0_lt hvp_lt
    have hpar : ∀ j : Fin r.k, popcnt 5 (z &&& r.basis j) % 2 = reqBit r.k r.lin r.quad c_u j := by
      intro j
      have hx := popcnt_and_xor_mod2 5 (r.basis j) z0 vp
      dsimp only [z]
      rw [Nat.and_comm (z0 ^^^ vp) (r.basis j)]
      have hz0j := mkZ0_and_basis r.pivots r.basis (reqBit r.k r.lin r.quad c_u)
        (fun t => (r.bas_msb t).1) r.bas_rref j
      have hvpj := hvp_orth j
      dsimp only [z0] at hx hz0j ⊢
      rw [Nat.and_comm (r.basis j) (mkZ0 _ _), Nat.and_comm (r.basis j) vp] at hx
      have hreq_lt : reqBit r.k r.lin r.quad c_u j < 2 := Nat.mod_lt _ (by decide)
      omega
    rcases canonVec_pauliEigen_of_parity r c_u z hpar with ⟨hs_lt, heig⟩
    refine ⟨u, z, _, hu_lt, hz_lt, hs_lt, ?_, heig⟩
    simp [isForbiddenPauli5, z, hforb1]

/-! ### Main Table-Free `2,423,520 → 224` Classification Theorem -/

/-- Scaling a vector by `Zi.powI q` preserves `PauliEigen 5 a b s`! -/
theorem pauliEigen_scale_iff (a b s : Nat) (q : Fin 4) (v : Fin 32 → Zi) :
    PauliEigen 5 a b s (fun x => Zi.powI q.val * v x) ↔ PauliEigen 5 a b s v := by
  constructor
  · intro h x
    have hx := h x
    dsimp only at hx
    have hinv : Zi.powI (4 - q.val) * Zi.powI q.val = 1 := by
      rw [← Zi.powI_add]; have hlt := q.isLt
      have : (4 - q.val + q.val) % 4 = 0 := by omega
      unfold Zi.powI; rw [this]; rfl
    have hmul := congrArg (fun z => Zi.powI (4 - q.val) * z) hx
    rw [← Zi.mul_assoc, hinv, Zi.one_mul, ← Zi.mul_assoc, Zi.mul_comm (Zi.powI (4 - q.val)),
        Zi.mul_assoc, ← Zi.mul_assoc (Zi.powI (4 - q.val)), hinv, Zi.one_mul] at hmul
    exact hmul
  · intro h x; dsimp only; rw [h x, ← Zi.mul_assoc, Zi.mul_comm (Zi.powI q.val), Zi.mul_assoc]

/-- **Master Table-Free `2,423,520 → 224` Classification Theorem:**
    Every 5-qubit stabilizer state `v` (`IsStabilizerState 5 v`) that is NOT a `+1` eigenstate
    of any of the `1,320` forbidden 5-qubit signed Paulis equals `Zi.powI q * ray224Zi idx`
    for some `q : Fin 4` and `idx : Fin 224`! -/
theorem surviving_ray5_mem_224 (v : Fin 32 → Zi) (hv : IsStabilizerState 5 v)
    (hnoforb : ∀ a b s, a < 32 → b < 32 → s < 2 → isForbiddenPauli5 a b s = true → ¬PauliEigen 5 a b s v) :
    ∃ (q : Fin 4) (idx : Fin 224), ∀ x : Fin 32, v x = Zi.powI q.val * ray224Zi idx x := by
  rcases stabilizerState_canonical (n := 5) v hv with ⟨q, r, hr_eq⟩
  have hnoforb_r : ∀ a b s, a < 32 → b < 32 → s < 2 → isForbiddenPauli5 a b s = true →
      ¬PauliEigen 5 a b s (canonVec 5 r) := by
    intro a b s ha hb hs hforb heig
    apply hnoforb a b s ha hb hs hforb
    have hveq : v = fun x => Zi.powI q.val * canonVec 5 r x := funext hr_eq
    rw [hveq]; exact (pauliEigen_scale_iff a b s q (canonVec 5 r)).mpr heig
  have hk_le : r.k ≤ 5 := r.hk
  match hk_val : r.k with
  | 0 =>
    -- `k = 0`: computational basis state `|r.shift⟩` = `ray224Zi ⟨r.shift, _⟩`!
    refine ⟨q, ⟨r.shift, Nat.lt_trans r.shift_lt (by decide)⟩, fun x => ?_⟩
    rw [hr_eq x]; congr 1
    unfold canonVec ray224Zi; simp only [hk_val, r.shift_lt, ↓reduceIte]
    have h0 : xorLin 0 (fun i => r.basis (hk_val ▸ i)) (coordMask (fun i => r.pivots (hk_val ▸ i)) x.val) = 0 := rfl
    have hqp : quadPhase 0 (fun i => r.lin (hk_val ▸ i)) (fun i j => r.quad (hk_val ▸ i) (hk_val ▸ j))
        (coordMask (fun i => r.pivots (hk_val ▸ i)) x.val) = 0 := rfl
    have hxr : r.shift ^^^ xorLin r.k r.basis (coordMask r.pivots x.val) = r.shift := by
      cases r with
      | mk k hk piv bas sh lin quad _ _ _ _ _ _ =>
        dsimp only at hk_val ⊢; subst hk_val; simp [xorLin]
    have hqp' : quadPhase r.k r.lin r.quad (coordMask r.pivots x.val) = 0 := by
      cases r with
      | mk k hk piv bas sh lin quad _ _ _ _ _ _ =>
        dsimp only at hk_val ⊢; subst hk_val; rfl
    rw [hxr, hqp']
    cases hEq : (r.shift == x.val) with
    | true =>
      have hx : x.val = r.shift := (of_decide_eq_true hEq).symm
      rw [hx, nat_beq_self]; rfl
    | false =>
      have hne : x.val ≠ r.shift := fun h => by rw [h, nat_beq_self] at hEq; cases hEq
      have hxb : (x.val == r.shift) = false := nat_beq_false_of_ne hne
      simp only [hxb, Bool.false_eq_true, ↓reduceIte]
  | 1 =>
    -- `k = 1`: if `basis 0 ≠ 31`, there is a bit `j < 5` outside `basis 0` → `(nz=1, nt∈{1..4})` sign-free forbidden!
    let b0 := r.basis ⟨0, by omega⟩
    have hb0_lt : b0 < 32 := r.bas_lt ⟨0, by omega⟩
    cases Decidable.em (b0 = 31) with
    | inr hne31 =>
      exfalso
      -- Find a bit `j < 5` with `b0.testBit j = false`, and note `nt = popcnt 5 b0 ∈ {1, 2, 3, 4}`!
      have hkill1 : ∀ b : Fin 32, b.val ≠ 0 → b.val ≠ 31 →
          ∃ j : Fin 5, b.val.testBit j.val = false ∧ isSignFreeForbidden 1 (popcnt 5 b.val) = true := by decide
      have hb0_nz : b0 ≠ 0 := by
        intro h0
        have htb := (r.bas_msb ⟨0, by omega⟩).1
        dsimp only [b0] at h0; rw [h0, Nat.zero_testBit] at htb; cases htb
      rcases hkill1 ⟨b0, hb0_lt⟩ hb0_nz hne31 with ⟨j, hj_bit, hj_forb⟩
      let z0 := mkZ0 r.pivots (reqBit r.k r.lin r.quad 1)
      let z := z0 ^^^ (2 ^ j.val)
      have hz0_lt : z0 < 32 := mkZ0_lt r.pivots _
      have hj_lt : 2 ^ j.val < 32 := by
        have : 2 ^ j.val ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      have hz_lt : z < 32 := Nat.xor_lt_two_pow (n := 5) hz0_lt hj_lt
      have hpar : ∀ t : Fin r.k, popcnt 5 (z &&& r.basis t) % 2 = reqBit r.k r.lin r.quad 1 t := by
        intro t
        have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by have := t.isLt; omega)
        subst ht0
        have hx := popcnt_and_xor_mod2 5 b0 z0 (2 ^ j.val)
        have hband0 : b0 &&& 2 ^ j.val = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
          cases Decidable.em (j.val = i) with
          | inl h => subst h; rw [hj_bit]; rfl
          | inr h => simp [h]
        have hz00 := mkZ0_and_basis r.pivots r.basis (reqBit r.k r.lin r.quad 1)
          (fun a => (r.bas_msb a).1) r.bas_rref ⟨0, by omega⟩
        dsimp only [z, z0, b0] at hx hband0 hz00 ⊢
        rw [Nat.and_comm (mkZ0 _ _ ^^^ 2 ^ j.val) (r.basis ⟨0, by omega⟩)]
        rw [hband0, Nat.and_comm (r.basis ⟨0, by omega⟩) (mkZ0 _ _)] at hx
        have h0 : popcnt 5 0 = 0 := rfl
        rw [h0] at hx
        have hreq_lt : reqBit r.k r.lin r.quad 1 ⟨0, by omega⟩ < 2 := Nat.mod_lt _ (by decide)
        omega
      rcases canonVec_pauliEigen_of_parity r 1 z hpar with ⟨hs_lt, heig⟩
      have hu_eq : xorLin r.k r.basis 1 = b0 := by
        dsimp only [b0]
        cases r with
        | mk k hk piv bas sh lin quad _ _ _ _ _ _ =>
          dsimp only at hk_val ⊢; subst hk_val; simp [xorLin]
      -- Compute `nz = popcnt 5 (z &&& (31 ^^^ b0)) = 1`!
      have hnz1 : popcnt 5 (z &&& (31 ^^^ b0)) = 1 := by
        -- `z0` only has bit `pivots 0` (which IS set in `b0`!), so `z0 &&& (31 ^^^ b0) = 0`!
        have hz0_sub : z0 &&& (31 ^^^ b0) = 0 := by
          have hz0_eq : z0 = if reqBit r.k r.lin r.quad 1 ⟨0, by omega⟩ % 2 == 1 then 2 ^ (r.pivots ⟨0, by omega⟩).val else 0 := by
            dsimp only [z0]
            cases r with
            | mk k hk piv bas sh lin quad _ _ _ _ _ _ =>
              dsimp only at hk_val ⊢; subst hk_val
              unfold mkZ0; change 0 ^^^ (if reqBit 1 lin quad 1 ⟨0, by decide⟩ % 2 == 1 then 2 ^ (piv ⟨0, by decide⟩).val else 0) = _
              rw [Nat.zero_xor]
          rw [hz0_eq]
          cases reqBit r.k r.lin r.quad 1 ⟨0, by omega⟩ % 2 == 1 with
          | false => simp [Nat.zero_and]
          | true =>
            simp only [↓reduceIte]; apply Nat.eq_of_testBit_eq; intro i
            rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_xor, Nat.zero_testBit]
            cases Decidable.em ((r.pivots ⟨0, by omega⟩).val = i) with
            | inl h =>
              subst h; have hm := (r.bas_msb ⟨0, by omega⟩).1
              have h31 : ∀ p : Fin 5, (31 : Nat).testBit p.val = true := by decide
              dsimp only [b0]; simp [h31 (r.pivots ⟨0, by omega⟩), hm]
            | inr h => simp [h]
        have hz_mask : z &&& (31 ^^^ b0) = 2 ^ j.val := by
          apply Nat.eq_of_testBit_eq; intro i
          have h0i := congrArg (fun n => n.testBit i) hz0_sub
          rw [Nat.testBit_and, Nat.zero_testBit] at h0i
          dsimp only [z]; rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow]
          cases Decidable.em (j.val = i) with
          | inl h =>
            subst h
            have h31 : ∀ p : Fin 5, (31 : Nat).testBit p.val = true := by decide
            have hnb : (31 ^^^ b0).testBit j.val = true := by rw [Nat.testBit_xor, h31 j, hj_bit]; rfl
            rw [hnb] at h0i ⊢
            simp only [Bool.and_true] at h0i ⊢; rw [h0i]; rfl
          | inr h =>
            simp only [h, decide_false, Bool.xor_false]; exact h0i
        rw [hz_mask]
        have h5 : ∀ p : Fin 5, popcnt 5 (2 ^ p.val) = 1 := by decide
        exact h5 j
      apply hnoforb_r (xorLin r.k r.basis 1) z _ (xorLin_lt r.basis r.bas_lt 1) hz_lt hs_lt _ heig
      simp [isForbiddenPauli5, hu_eq, hnz1, hj_forb]
    | inl hb0_31 =>
      -- `b0 = 31` → `pivots 0 = 4`, `shift < 16`, `lin 0 < 4` → `ray224Zi ⟨32 + 4 * shift + lin 0, _⟩`!
      have hpiv4 : (r.pivots ⟨0, by omega⟩).val = 4 := by
        have hhi := (r.bas_msb ⟨0, by omega⟩).2
        have h31 : (31 : Nat).testBit 4 = true := by decide
        have hlt := (r.pivots ⟨0, by omega⟩).isLt
        cases Decidable.em ((r.pivots ⟨0, by omega⟩).val = 4) with
        | inl h => exact h
        | inr hne =>
          have h4 := hhi 4 (by omega)
          dsimp only [b0] at hb0_31; rw [hb0_31, h31] at h4; cases h4
      have hsh_bit4 : r.shift.testBit 4 = false := by rw [← hpiv4]; exact r.shift_piv ⟨0, by omega⟩
      have hsh_lt16 : r.shift < 16 := by
        have h16 : ∀ s : Fin 32, s.val.testBit 4 = false → s.val < 16 := by decide
        exact h16 ⟨r.shift, r.shift_lt⟩ hsh_bit4
      let l0 := (r.lin ⟨0, by omega⟩).val
      have hl0_lt : l0 < 4 := (r.lin ⟨0, by omega⟩).isLt
      refine ⟨q, ⟨32 + 4 * r.shift + l0, by omega⟩, fun x => ?_⟩
      rw [hr_eq x]; congr 1
      unfold canonVec ray224Zi
      have hge32 : ¬(32 + 4 * r.shift + l0 < 32) := by omega
      have hlt96 : 32 + 4 * r.shift + l0 < 96 := by omega
      have hdiv : (32 + 4 * r.shift + l0 - 32) / 4 = r.shift := by omega
      have hmod : (32 + 4 * r.shift + l0 - 32) % 4 = l0 := by omega
      simp only [hge32, hlt96, ↓reduceIte, hdiv, hmod]
      -- Evaluate `canonVec 5 r x` when `k = 1, pivots 0 = 4, basis 0 = 31`!
      have hcm : coordMask r.pivots x.val = if x.val.testBit 4 then 1 else 0 := by
        cases r with
        | mk k hk piv bas sh lin quad _ _ _ _ _ _ =>
          dsimp only at hk_val hpiv4 ⊢; subst hk_val; unfold coordMask; rw [hpiv4]; cases x.val.testBit 4 <;> rfl
      have hxl : xorLin r.k r.basis (coordMask r.pivots x.val) = if x.val.testBit 4 then 31 else 0 := by
        rw [hcm]
        cases r with
        | mk k hk piv bas sh lin quad _ _ _ _ _ _ =>
          dsimp only [b0] at hk_val hb0_31 ⊢; subst hk_val
          have hb0' : bas 0 = 31 := hb0_31
          cases x.val.testBit 4 <;> simp [xorLin, hb0']
      have hqp : quadPhase r.k r.lin r.quad (coordMask r.pivots x.val) = if x.val.testBit 4 then l0 else 0 := by
        rw [hcm]
        cases r with
        | mk k hk piv bas sh lin quad _ _ _ _ _ _ =>
          dsimp only [l0] at hk_val hl0_lt ⊢; subst hk_val
          cases x.val.testBit 4 <;> simp [quadPhase, countEdges, Nat.mod_eq_of_lt hl0_lt]
      rw [hxl, hqp]
      have hbit4_xor : (r.shift ^^^ 31).testBit 4 = true := by
        rw [Nat.testBit_xor, hsh_bit4]; decide
      cases hxb4 : x.val.testBit 4 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
        have hne31 : x.val ≠ r.shift ^^^ 31 := fun h => by rw [h, hbit4_xor] at hxb4; cases hxb4
        have hne31b : (x.val == (r.shift ^^^ 31)) = false := by
          cases hc : (x.val == (r.shift ^^^ 31)) with | false => rfl | true => exact False.elim (hne31 (of_decide_eq_true hc))
        cases hEq : (r.shift == x.val) with
        | true =>
          have hx : x.val = r.shift := (of_decide_eq_true hEq).symm
          rw [hx, nat_beq_self]; rfl
        | false =>
          have hne : x.val ≠ r.shift := fun h => by rw [h, nat_beq_self] at hEq; cases hEq
          have hneb : (x.val == r.shift) = false := nat_beq_false_of_ne hne
          simp only [hneb, hne31b, Bool.false_eq_true, ↓reduceIte]
      | true =>
        simp only [↓reduceIte]
        have hnesh : x.val ≠ r.shift := fun h => by rw [h, hsh_bit4] at hxb4; cases hxb4
        have hneshb : (x.val == r.shift) = false := nat_beq_false_of_ne hnesh
        cases hEq : (r.shift ^^^ 31 == x.val) with
        | true =>
          have hx : x.val = r.shift ^^^ 31 := (of_decide_eq_true hEq).symm
          rw [hneshb, hx, nat_beq_self]; rfl
        | false =>
          have hne : x.val ≠ r.shift ^^^ 31 := fun h => by rw [h, nat_beq_self] at hEq; cases hEq
          have hneb : (x.val == (r.shift ^^^ 31)) = false := nat_beq_false_of_ne hne
          simp only [hneshb, hneb, Bool.false_eq_true, ↓reduceIte]
  | 2 =>
    exfalso
    have hmem : (List.finRange r.k).map r.basis ∈ rrefBases5 2 :=
      (congrArg (fun t => (List.finRange r.k).map r.basis ∈ rrefBases5 t) hk_val).mp (canonRay_basis_mem_rrefBases5 r)
    have hor := list_all_true k2_all_pureV_or_exc _ hmem
    rw [Bool.or_eq_true] at hor
    rcases hor with hkill | hexc
    · rcases forbidden_of_hasPureVKill r hkill with ⟨a, b, s, ha, hb, hs, hf, he⟩
      exact hnoforb_r a b s ha hb hs hf he
    · -- One of the `5` exceptional subspaces `[1,30], [2,29], [4,27], [8,23], [15,16]`!
      -- Extract `j : Fin 5` such that `{b0, b1} = {2^j, 31 ^^^ 2^j}` (`c_u1` gives `2^j`, `c_u2` gives `31 ^^^ 2^j`)!
      have hlist2 : (List.finRange 2).map (fun i : Fin 2 => r.basis ⟨i.val, by omega⟩) =
          [r.basis ⟨0, by omega⟩, r.basis ⟨1, by omega⟩] := rfl
      have hexc' : isExc2 [r.basis ⟨0, by omega⟩, r.basis ⟨1, by omega⟩] = true := by
        cases r with
        | mk k hk piv bas sh lin quad _ _ _ _ _ _ =>
          dsimp only at hk_val hexc ⊢; subst hk_val; exact hexc
      -- Split on whether `r.quad 0 1` is `true` or `false`!
      let b0 := r.basis ⟨0, by omega⟩
      let b1 := r.basis ⟨1, by omega⟩
      have hex_j : ∃ (j : Fin 5) (c1 c2 : Nat),
          (c1 = 1 ∧ c2 = 2 ∧ b0 = 2 ^ j.val ∧ b1 = 31 ^^^ 2 ^ j.val) ∨
          (c1 = 2 ∧ c2 = 1 ∧ b1 = 2 ^ j.val ∧ b0 = 31 ^^^ 2 ^ j.val) := by
        unfold isExc2 at hexc'
        simp only [Bool.or_eq_true, list2_beq_nat_iff] at hexc'
        rcases hexc' with (((⟨h0, h1⟩ | ⟨h0, h1⟩) | ⟨h0, h1⟩) | ⟨h0, h1⟩) | ⟨h0, h1⟩
        · exact ⟨⟨0, by decide⟩, 1, 2, Or.inl ⟨rfl, rfl, h0, h1.trans (by decide)⟩⟩
        · exact ⟨⟨1, by decide⟩, 1, 2, Or.inl ⟨rfl, rfl, h0, h1.trans (by decide)⟩⟩
        · exact ⟨⟨2, by decide⟩, 1, 2, Or.inl ⟨rfl, rfl, h0, h1.trans (by decide)⟩⟩
        · exact ⟨⟨3, by decide⟩, 1, 2, Or.inl ⟨rfl, rfl, h0, h1.trans (by decide)⟩⟩
        · exact ⟨⟨4, by decide⟩, 2, 1, Or.inr ⟨rfl, rfl, h1, h0.trans (by decide)⟩⟩
      rcases hex_j with ⟨j, c1, c2, hcase⟩
      cases hq01 : r.quad ⟨0, by omega⟩ ⟨1, by omega⟩ with
      | true =>
        -- `quad 0 1 = true`: use `c_u = c1` (`u = 2^j`, `nt = 1`) and `z = mkZ0`:
        -- the OTHER basis element has `req = 1`, so `z` has bit `other_piv` = 1 inside `31 ^^^ 2^j` → `nz = 1` → `(1, 1)` FORBIDDEN!
        let z := mkZ0 r.pivots (reqBit r.k r.lin r.quad c1)
        have hz_lt : z < 32 := mkZ0_lt r.pivots _
        have hpar : ∀ t : Fin r.k, popcnt 5 (z &&& r.basis t) % 2 = reqBit r.k r.lin r.quad c1 t := by
          intro t; have h := mkZ0_and_basis r.pivots r.basis (reqBit r.k r.lin r.quad c1) (fun a => (r.bas_msb a).1) r.bas_rref t
          dsimp only [z]; have hlt : reqBit r.k r.lin r.quad c1 t < 2 := Nat.mod_lt _ (by decide); omega
        rcases canonVec_pauliEigen_of_parity r c1 z hpar with ⟨hs_lt, heig⟩
        -- Prove `popcnt 5 u = 1` and `popcnt 5 (z &&& (31 ^^^ u)) = 1`!
        have hnt_nz : popcnt 5 (xorLin r.k r.basis c1) = 1 ∧
            popcnt 5 (z &&& (31 ^^^ xorLin r.k r.basis c1)) = 1 := by
          cases r with
          | mk k hk piv bas sh lin quad hpm hbl hbm hbr hsl hsp =>
            dsimp only [b0, b1] at hk_val hq01 hcase ⊢
            subst hk_val
            have hq01' : quad 0 1 = true := hq01
            rcases hcase with ⟨hc1, _, hb0e, hb1e⟩ | ⟨hc1, _, hb1e, hb0e⟩
            · subst hc1
              have hb0e' : bas 0 = 2 ^ j.val := hb0e
              have hu : xorLin 2 bas 1 = 2 ^ j.val := by
                change ((0 ^^^ if (1 : Nat).testBit 0 then bas 0 else 0) ^^^ if (1 : Nat).testBit 1 then bas 1 else 0) = 2 ^ j.val
                rw [hb0e', show (1 : Nat).testBit 0 = true from rfl, show (1 : Nat).testBit 1 = false from rfl]
                simp [Nat.zero_xor, Nat.xor_zero]
              have hreq1 : reqBit 2 lin quad 1 1 = 1 := by
                change ((if (1 : Nat).testBit 1 then (lin 1).val % 2 else 0) +
                        (((0 + if (1 : Nat).testBit 0 && quadSym quad 0 1 then 1 else 0) +
                          if (1 : Nat).testBit 1 && quadSym quad 1 1 then 1 else 0))) % 2 = 1
                rw [show (1 : Nat).testBit 0 = true from rfl, show (1 : Nat).testBit 1 = false from rfl]
                simp [quadSym, hq01']
              have hz_eq : z = (if reqBit 2 lin quad 1 0 % 2 == 1 then 2 ^ (piv 0).val else 0) ^^^
                  (2 ^ (piv 1).val) := by
                change ((0 ^^^ if reqBit 2 lin quad 1 0 % 2 == 1 then 2 ^ (piv 0).val else 0) ^^^
                        if reqBit 2 lin quad 1 1 % 2 == 1 then 2 ^ (piv 1).val else 0) = _
                rw [hreq1, Nat.zero_xor]; rfl
              have hp0 : (piv 0).val = j.val := by
                have h1 := (hbm 0).1; rw [hb0e', Nat.testBit_two_pow] at h1
                exact (of_decide_eq_true h1).symm
              have hp1_ne : (piv 1).val ≠ j.val := by
                have h := hpm 0 1 (by decide); omega
              have h5 : ∀ p : Fin 5, popcnt 5 (2 ^ p.val) = 1 := by decide
              refine ⟨by rw [hu]; exact h5 j, ?_⟩
              rw [hu, hz_eq]
              have hmask : ((if reqBit 2 lin quad 1 0 % 2 == 1 then 2 ^ (piv 0).val else 0) ^^^
                  2 ^ (piv 1).val) &&& (31 ^^^ 2 ^ j.val) = 2 ^ (piv 1).val := by
                apply Nat.eq_of_testBit_eq; intro i
                rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow]
                have h31 : ∀ p : Fin 5, (31 : Nat).testBit p.val = true := by decide
                cases Decidable.em ((piv 1).val = i) with
                | inl hi =>
                  subst hi
                  have hne0 : j.val ≠ (piv 1).val := Ne.symm hp1_ne
                  have h0i : (if reqBit 2 lin quad 1 0 % 2 == 1 then 2 ^ (piv 0).val else 0).testBit (piv 1).val = false := by
                    rw [hp0]; cases reqBit 2 lin quad 1 0 % 2 == 1 with
                    | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
                    | true => simp only [↓reduceIte, Nat.testBit_two_pow, decide_eq_false hne0]
                  rw [h0i, h31 (piv 1)]; simp only [decide_true, decide_eq_false hne0, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.and_true]
                | inr hi =>
                  cases Decidable.em (j.val = i) with
                  | inl hij => subst hij; rw [h31 j]; simp only [decide_true, decide_eq_false hi, Bool.true_xor, Bool.not_true, Bool.and_false]
                  | inr hij =>
                    have h0i : (if reqBit 2 lin quad 1 0 % 2 == 1 then 2 ^ (piv 0).val else 0).testBit i = false := by
                      rw [hp0]; cases reqBit 2 lin quad 1 0 % 2 == 1 with
                      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
                      | true => simp only [↓reduceIte, Nat.testBit_two_pow, decide_eq_false hij]
                    rw [h0i]; simp only [decide_eq_false hi, Bool.false_xor, Bool.false_and]
              rw [hmask]; exact h5 (piv 1)
            · subst hc1
              have hb1e' : bas 1 = 2 ^ j.val := hb1e
              have hu : xorLin 2 bas 2 = 2 ^ j.val := by
                change ((0 ^^^ if (2 : Nat).testBit 0 then bas 0 else 0) ^^^ if (2 : Nat).testBit 1 then bas 1 else 0) = 2 ^ j.val
                rw [hb1e', show (2 : Nat).testBit 0 = false from rfl, show (2 : Nat).testBit 1 = true from rfl]
                simp [Nat.zero_xor, Nat.xor_zero]
              have hreq0 : reqBit 2 lin quad 2 0 = 1 := by
                change ((if (2 : Nat).testBit 0 then (lin 0).val % 2 else 0) +
                        (((0 + if (2 : Nat).testBit 0 && quadSym quad 0 0 then 1 else 0) +
                          if (2 : Nat).testBit 1 && quadSym quad 1 0 then 1 else 0))) % 2 = 1
                rw [show (2 : Nat).testBit 0 = false from rfl, show (2 : Nat).testBit 1 = true from rfl]
                simp [quadSym, hq01']
              have hz_eq : z = (2 ^ (piv 0).val) ^^^
                  (if reqBit 2 lin quad 2 1 % 2 == 1 then 2 ^ (piv 1).val else 0) := by
                change ((0 ^^^ if reqBit 2 lin quad 2 0 % 2 == 1 then 2 ^ (piv 0).val else 0) ^^^
                        if reqBit 2 lin quad 2 1 % 2 == 1 then 2 ^ (piv 1).val else 0) = _
                rw [hreq0, Nat.zero_xor]; rfl
              have hp1 : (piv 1).val = j.val := by
                have h1 := (hbm 1).1; rw [hb1e', Nat.testBit_two_pow] at h1
                exact (of_decide_eq_true h1).symm
              have hp0_ne : (piv 0).val ≠ j.val := by
                have h := hpm 0 1 (by decide); omega
              have h5 : ∀ p : Fin 5, popcnt 5 (2 ^ p.val) = 1 := by decide
              refine ⟨by rw [hu]; exact h5 j, ?_⟩
              rw [hu, hz_eq]
              have hmask : (2 ^ (piv 0).val ^^^
                  (if reqBit 2 lin quad 2 1 % 2 == 1 then 2 ^ (piv 1).val else 0)) &&&
                  (31 ^^^ 2 ^ j.val) = 2 ^ (piv 0).val := by
                apply Nat.eq_of_testBit_eq; intro i
                rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow]
                have h31 : ∀ p : Fin 5, (31 : Nat).testBit p.val = true := by decide
                cases Decidable.em ((piv 0).val = i) with
                | inl hi =>
                  subst hi
                  have hne1 : j.val ≠ (piv 0).val := Ne.symm hp0_ne
                  have h1i : (if reqBit 2 lin quad 2 1 % 2 == 1 then 2 ^ (piv 1).val else 0).testBit (piv 0).val = false := by
                    rw [hp1]; cases reqBit 2 lin quad 2 1 % 2 == 1 with
                    | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
                    | true => simp only [↓reduceIte, Nat.testBit_two_pow, decide_eq_false hne1]
                  rw [h1i, h31 (piv 0)]; simp only [decide_true, decide_eq_false hne1, Bool.xor_false, Bool.true_xor, Bool.not_false, Bool.and_true]
                | inr hi =>
                  cases Decidable.em (j.val = i) with
                  | inl hij => subst hij; rw [h31 j]; simp only [decide_true, decide_eq_false hi, Bool.true_xor, Bool.not_true, Bool.and_false]
                  | inr hij =>
                    have h1i : (if reqBit 2 lin quad 2 1 % 2 == 1 then 2 ^ (piv 1).val else 0).testBit i = false := by
                      rw [hp1]; cases reqBit 2 lin quad 2 1 % 2 == 1 with
                      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
                      | true => simp only [↓reduceIte, Nat.testBit_two_pow, decide_eq_false hij]
                    rw [h1i]; simp only [decide_eq_false hi, Bool.xor_false, Bool.false_and]
              rw [hmask]; exact h5 (piv 0)
        apply hnoforb_r (xorLin r.k r.basis c1) z _ (xorLin_lt r.basis r.bas_lt c1) hz_lt hs_lt _ heig
        unfold isForbiddenPauli5 isSignFreeForbidden
        rw [hnt_nz.1, hnt_nz.2]; rfl
      | false =>
        -- `quad 0 1 = false`: use `c_u = c2` (`u = 31 ^^^ 2^j`, `nt = 4`) and `k2_exc_q0_kill`!
        let l_u2 : Fin 4 := if c2 == 2 then r.lin ⟨1, by omega⟩ else r.lin ⟨0, by omega⟩
        have h1 := list_all_true k2_exc_q0_kill j.val (List.mem_range.mpr j.isLt)
        have h2 := list_all_true h1 r.shift (List.mem_range.mpr r.shift_lt)
        have hz_ok := list_all_true h2 l_u2.val (List.mem_range.mpr l_u2.isLt)
        let z := k2ExcZ j.val r.shift l_u2.val
        simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_true_iff, decide_eq_true_eq] at hz_ok
        rcases hz_ok with ⟨⟨⟨hz_lt, hz_bitj⟩, hz_pop⟩, hz_s1⟩
        have hpar : ∀ t : Fin r.k, popcnt 5 (z &&& r.basis t) % 2 = reqBit r.k r.lin r.quad c2 t := by
          cases r with
          | mk k hk piv bas sh lin quad _ _ _ _ _ _ =>
            dsimp only [b0, b1, l_u2, z] at hk_val hq01 hcase hz_pop hz_bitj ⊢
            subst hk_val
            have hq01' : quad 0 1 = false := hq01
            intro t
            have hcases_t : t = 0 ∨ t = 1 := by
              cases t with | mk v hv =>
                cases v with
                | zero => exact Or.inl rfl
                | succ v' =>
                  cases v' with
                  | zero => exact Or.inr rfl
                  | succ _ => exact False.elim (by omega)
            rcases hcase with ⟨_, hc2, hb0e, hb1e⟩ | ⟨_, hc2, hb1e, hb0e⟩
            · subst hc2; simp only [nat_beq_self, ↓reduceIte] at hz_pop hz_bitj ⊢
              have hb0e' : bas 0 = 2 ^ j.val := hb0e
              have hb1e' : bas 1 = 31 ^^^ 2 ^ j.val := hb1e
              have hz_pop' : popcnt 5 (k2ExcZ j.val sh (lin 1).val &&& (31 ^^^ 2 ^ j.val)) % 2 = (lin 1).val % 2 := hz_pop
              have hz_bitj' : (k2ExcZ j.val sh (lin 1).val).testBit j.val = false := hz_bitj
              rcases hcases_t with rfl | rfl
              · rw [hb0e']
                have hband : k2ExcZ j.val sh (lin 1).val &&& 2 ^ j.val = 0 := by
                  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
                  cases Decidable.em (j.val = i) with | inl h => subst h; rw [hz_bitj']; rfl | inr h => simp [h]
                change popcnt 5 (k2ExcZ j.val sh (lin 1).val &&& 2 ^ j.val) % 2 =
                       ((if (2 : Nat).testBit 0 then (lin 0).val % 2 else 0) +
                        ((0 + if (2 : Nat).testBit 0 && quadSym quad 0 0 then 1 else 0) +
                         if (2 : Nat).testBit 1 && quadSym quad 1 0 then 1 else 0)) % 2
                rw [hband, show (2 : Nat).testBit 0 = false from rfl, show (2 : Nat).testBit 1 = true from rfl]
                simp [quadSym, hq01', popcnt]
              · rw [hb1e']
                change popcnt 5 (k2ExcZ j.val sh (lin 1).val &&& (31 ^^^ 2 ^ j.val)) % 2 =
                       ((if (2 : Nat).testBit 1 then (lin 1).val % 2 else 0) +
                        ((0 + if (2 : Nat).testBit 0 && quadSym quad 0 1 then 1 else 0) +
                         if (2 : Nat).testBit 1 && quadSym quad 1 1 then 1 else 0)) % 2
                rw [hz_pop', show (2 : Nat).testBit 0 = false from rfl, show (2 : Nat).testBit 1 = true from rfl]
                simp [quadSym, hq01', Nat.mod_mod]
            · subst hc2; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hz_pop hz_bitj ⊢
              have hb0e' : bas 0 = 31 ^^^ 2 ^ j.val := hb0e
              have hb1e' : bas 1 = 2 ^ j.val := hb1e
              have hz_pop' : popcnt 5 (k2ExcZ j.val sh (lin 0).val &&& (31 ^^^ 2 ^ j.val)) % 2 = (lin 0).val % 2 := hz_pop
              have hz_bitj' : (k2ExcZ j.val sh (lin 0).val).testBit j.val = false := hz_bitj
              rcases hcases_t with rfl | rfl
              · rw [hb0e']
                change popcnt 5 (k2ExcZ j.val sh (lin 0).val &&& (31 ^^^ 2 ^ j.val)) % 2 =
                       ((if (1 : Nat).testBit 0 then (lin 0).val % 2 else 0) +
                        ((0 + if (1 : Nat).testBit 0 && quadSym quad 0 0 then 1 else 0) +
                         if (1 : Nat).testBit 1 && quadSym quad 1 0 then 1 else 0)) % 2
                rw [hz_pop', show (1 : Nat).testBit 0 = true from rfl, show (1 : Nat).testBit 1 = false from rfl]
                simp [quadSym, hq01', Nat.mod_mod]
              · rw [hb1e']
                have hband : k2ExcZ j.val sh (lin 0).val &&& 2 ^ j.val = 0 := by
                  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
                  cases Decidable.em (j.val = i) with | inl h => subst h; rw [hz_bitj']; rfl | inr h => simp [h]
                change popcnt 5 (k2ExcZ j.val sh (lin 0).val &&& 2 ^ j.val) % 2 =
                       ((if (1 : Nat).testBit 1 then (lin 1).val % 2 else 0) +
                        ((0 + if (1 : Nat).testBit 0 && quadSym quad 0 1 then 1 else 0) +
                         if (1 : Nat).testBit 1 && quadSym quad 1 1 then 1 else 0)) % 2
                rw [hband, show (1 : Nat).testBit 0 = true from rfl, show (1 : Nat).testBit 1 = false from rfl]
                simp [quadSym, hq01', popcnt]
        rcases canonVec_pauliEigen_of_parity r c2 z hpar with ⟨hs_lt, heig⟩
        have hu_qp : xorLin r.k r.basis c2 = 31 ^^^ 2 ^ j.val ∧ quadPhase r.k r.lin r.quad c2 = l_u2.val := by
          cases r with
          | mk k hk piv bas sh lin quad _ _ _ _ _ _ =>
            dsimp only [b0, b1, l_u2] at hk_val hq01 hcase ⊢; subst hk_val
            rcases hcase with ⟨_, hc2, _, hb1e⟩ | ⟨_, hc2, _, hb0e⟩
            · subst hc2
              have hb1e' : bas 1 = 31 ^^^ 2 ^ j.val := hb1e
              refine ⟨?_, ?_⟩
              · change ((0 ^^^ if (2 : Nat).testBit 0 then bas 0 else 0) ^^^ if (2 : Nat).testBit 1 then bas 1 else 0) = _
                rw [hb1e', show (2 : Nat).testBit 0 = false from rfl, show (2 : Nat).testBit 1 = true from rfl]
                simp [Nat.zero_xor, Nat.xor_zero]
              · change (((0 + if (2 : Nat).testBit 0 then (lin 0).val else 0) % 4 +
                         if (2 : Nat).testBit 1 then (lin 1).val + 2 * (0 + if (2 : Nat).testBit 0 && quad 0 1 then 1 else 0) else 0) % 4) = (lin 1).val
                rw [show (2 : Nat).testBit 0 = false from rfl, show (2 : Nat).testBit 1 = true from rfl]
                simp [Nat.mod_eq_of_lt (lin 1).isLt]
            · subst hc2
              have hb0e' : bas 0 = 31 ^^^ 2 ^ j.val := hb0e
              refine ⟨?_, ?_⟩
              · change ((0 ^^^ if (1 : Nat).testBit 0 then bas 0 else 0) ^^^ if (1 : Nat).testBit 1 then bas 1 else 0) = _
                rw [hb0e', show (1 : Nat).testBit 0 = true from rfl, show (1 : Nat).testBit 1 = false from rfl]
                simp [Nat.zero_xor, Nat.xor_zero]
              · change (((0 + if (1 : Nat).testBit 0 then (lin 0).val else 0) % 4 +
                         if (1 : Nat).testBit 1 then (lin 1).val + 2 * (0 + if (1 : Nat).testBit 0 && quad 0 1 then 1 else 0) else 0) % 4) = (lin 0).val
                rw [show (1 : Nat).testBit 0 = true from rfl, show (1 : Nat).testBit 1 = false from rfl]
                simp [Nat.mod_eq_of_lt (lin 0).isLt]
        have hnz0 : popcnt 5 (z &&& (31 ^^^ (31 ^^^ 2 ^ j.val))) = 0 := by
          have hinv : 31 ^^^ (31 ^^^ 2 ^ j.val) = 2 ^ j.val := by
            have h5 : ∀ p : Fin 5, 31 ^^^ (31 ^^^ 2 ^ p.val) = 2 ^ p.val := by decide
            exact h5 j
          rw [hinv]
          have hband : z &&& 2 ^ j.val = 0 := by
            apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
            cases Decidable.em (j.val = i) with | inl h => subst h; rw [hz_bitj]; rfl | inr h => simp [h]
          rw [hband]; rfl
        have hnt4 : popcnt 5 (31 ^^^ 2 ^ j.val) = 4 := by
          have h5 : ∀ p : Fin 5, popcnt 5 (31 ^^^ 2 ^ p.val) = 4 := by decide
          exact h5 j
        apply hnoforb_r (xorLin r.k r.basis c2) z _ (xorLin_lt r.basis r.bas_lt c2) hz_lt hs_lt _ heig
        unfold isForbiddenPauli5; rw [hu_qp.1, hu_qp.2, hnz0, hnt4, hz_s1]; rfl
  | 3 =>
    exfalso
    have hmem : (List.finRange r.k).map r.basis ∈ rrefBases5 3 :=
      (congrArg (fun t => (List.finRange r.k).map r.basis ∈ rrefBases5 t) hk_val).mp (canonRay_basis_mem_rrefBases5 r)
    have hkill := list_all_true k3_all_pureV_kill _ hmem
    rcases forbidden_of_hasPureVKill r hkill with ⟨a, b, s, ha, hb, hs, hf, he⟩
    exact hnoforb_r a b s ha hb hs hf he
  | 4 =>
    exfalso
    have hmem : (List.finRange r.k).map r.basis ∈ rrefBases5 4 :=
      (congrArg (fun t => (List.finRange r.k).map r.basis ∈ rrefBases5 t) hk_val).mp (canonRay_basis_mem_rrefBases5 r)
    have hkill := list_all_true k4_all_pureV_kill _ hmem
    rcases forbidden_of_hasPureVKill r hkill with ⟨a, b, s, ha, hb, hs, hf, he⟩
    exact hnoforb_r a b s ha hb hs hf he
  | 5 =>
    -- `k = 5`: `pivots j = j`, `basis j = 2^j`, `shift = 0`!
    cases r with
    | mk k hk piv bas sh lin quad hpm hbl hbm hbr hsl hsp =>
      dsimp only at hk_val hnoforb_r hr_eq ⊢; subst hk_val
      have hpiv_id : ∀ j : Fin 5, (piv j).val = j.val := by
        have hle : ∀ i : Fin 5, i.val ≤ (piv i).val := by
          intro ⟨iv, hiv⟩; induction iv with
          | zero => exact Nat.zero_le _
          | succ t it =>
            have h1 := it (Nat.lt_of_succ_lt hiv)
            have h2 := hpm ⟨t, Nat.lt_of_succ_lt hiv⟩ ⟨t + 1, hiv⟩ (Nat.lt_succ_self t)
            dsimp only at h1 h2 ⊢; omega
        have hge : ∀ d : Nat, d < 5 → (piv ⟨4 - d, by omega⟩).val ≤ 4 - d := by
          intro d; induction d with
          | zero => intro _; have := (piv ⟨4, by decide⟩).isLt; omega
          | succ t it =>
            intro ht
            have h1 := it (by omega)
            have hlt_fin : (⟨4 - (t + 1), by omega⟩ : Fin 5).val < (⟨4 - t, by omega⟩ : Fin 5).val := by dsimp; omega
            have h2 := hpm ⟨4 - (t + 1), by omega⟩ ⟨4 - t, by omega⟩ hlt_fin
            omega
        intro j
        have hj := j.isLt
        have h1 := hle j
        have h2 := hge (4 - j.val) (by omega)
        have heq : (⟨4 - (4 - j.val), by omega⟩ : Fin 5) = j := Fin.ext (show 4 - (4 - j.val) = j.val by omega)
        rw [heq] at h2; omega
      have hbas_id : ∀ j : Fin 5, bas j = 2 ^ j.val := by
        intro j; apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_two_pow]
        cases Decidable.em (i < 5) with
        | inr hge =>
          have h1 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hbl j)
            (Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ i by omega)))
          have hne : j.val ≠ i := by have := j.isLt; omega
          rw [h1]; simp [hne]
        | inl hlt =>
          cases Decidable.em (j.val = i) with
          | inl he =>
            have hje : j = ⟨i, hlt⟩ := Fin.ext he
            have hm := (hbm j).1; rw [hpiv_id j] at hm; rw [he] at hm; simp [he, hm]
          | inr hne =>
            have hne' : j ≠ ⟨i, hlt⟩ := fun h => hne (congrArg Fin.val h)
            have hr := hbr j ⟨i, hlt⟩ hne'; rw [hpiv_id ⟨i, hlt⟩] at hr; simp [hne, hr]
      have hsh_0 : sh = 0 := by
        apply Nat.eq_of_testBit_eq; intro i; rw [Nat.zero_testBit]
        cases Decidable.em (i < 5) with
        | inl hlt => have hs := hsp ⟨i, hlt⟩; rw [hpiv_id ⟨i, hlt⟩] at hs; exact hs
        | inr hge =>
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hsl
            (Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ i by omega)))
      -- Helper: for any `c_u < 32`, `xorLin 5 bas c_u = c_u`!
      have hxl5 : ∀ c, c < 32 → xorLin 5 bas c = c := by
        intro c hc; apply Nat.eq_of_testBit_eq; intro i
        cases Decidable.em (i < 5) with
        | inl hi =>
          have h1 := xorLin_testBit_pivot piv bas (fun t => (hbm t).1) hbr c ⟨i, hi⟩
          rw [hpiv_id ⟨i, hi⟩] at h1; exact h1
        | inr hge =>
          have hpow : 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ i by omega)
          have h1 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (xorLin_lt bas hbl c) hpow)
          have h2 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc hpow)
          rw [h1, h2]
      -- Helper: `mkZ0` for `k = 5` has bit `j` = `reqBit ... j == 1`!
      have hmkz5 : ∀ (c_u : Nat) (j : Fin 5),
          (mkZ0 piv (reqBit 5 lin quad c_u)).testBit j.val = (reqBit 5 lin quad c_u j == 1) := by
        intro c_u j
        have h1 := mkZ0_and_basis piv bas (reqBit 5 lin quad c_u) (fun t => (hbm t).1) hbr j
        rw [hbas_id j] at h1
        have hpop : ∀ (z : Nat) (p : Fin 5), popcnt 5 (z &&& 2 ^ p.val) = if z.testBit p.val then 1 else 0 := by
          intro z p
          have hband : z &&& 2 ^ p.val = if z.testBit p.val then 2 ^ p.val else 0 := by
            apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_two_pow]
            cases Decidable.em (p.val = i) with
            | inl h => subst h; cases z.testBit p.val <;> simp
            | inr h => cases z.testBit p.val <;> simp [h]
          rw [hband]; cases hzb : z.testBit p.val with
          | false => simp [hzb]; rfl
          | true => simp only [hzb, ↓reduceIte]; exact (by decide : ∀ q : Fin 5, popcnt 5 (2 ^ q.val) = 1) p
        rw [hpop] at h1
        have hlt : reqBit 5 lin quad c_u j < 2 := Nat.mod_lt _ (by decide)
        cases htb : (mkZ0 piv (reqBit 5 lin quad c_u)).testBit j.val with
        | false =>
          simp only [htb, Bool.false_eq_true, ↓reduceIte] at h1
          have h0 : reqBit 5 lin quad c_u j = 0 := by omega
          rw [h0]; rfl
        | true =>
          simp only [htb, ↓reduceIte] at h1
          have h1' : reqBit 5 lin quad c_u j = 1 := by omega
          rw [h1']; rfl
      have hcm_eq : ∀ x : Fin 32, coordMask piv x.val = x.val := by
        intro x; apply Nat.eq_of_testBit_eq; intro i
        cases Decidable.em (i < 5) with
        | inl hi => rw [coordMask_testBit piv x.val ⟨i, hi⟩, hpiv_id ⟨i, hi⟩]
        | inr hge =>
          have hlt_cm : coordMask piv x.val < 32 := by
            have hgen : ∀ (t : Nat) (ps : Fin t → Fin 5), coordMask ps x.val < 2 ^ t := by
              intro t; induction t with
              | zero => intro _; exact Nat.two_pow_pos 0
              | succ r ir =>
                intro ps; unfold coordMask; have := ir (fun a => ps ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)
                have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
                cases x.val.testBit (ps ⟨r, Nat.lt_succ_self r⟩).val <;> simp <;> omega
            exact hgen 5 piv
          have hpow : 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ i by omega)
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_cm hpow),
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt hpow)]
      -- Helper: decide whether `quad` has any edge (`true`) or any non-edge (`false`)
      have hdec_edge : (∃ i j : Fin 5, i.val < j.val ∧ quad i j = true) ∨
                       (∀ i j : Fin 5, i.val < j.val → quad i j = false) := by
        cases hf : (List.finRange 5).findSome? (fun i =>
            (List.finRange 5).findSome? (fun j => if i.val < j.val && quad i j then some (i, j) else none)) with
        | some p =>
          left
          have hmem : ∀ {α β : Type} (l : List α) (g : α → Option β) (b : β),
              l.findSome? g = some b → ∃ a ∈ l, g a = some b := by
            intro α β l g b; induction l with
            | nil => intro h; cases h
            | cons x xs ih =>
              intro h; dsimp only [List.findSome?] at h
              cases hx : g x with
              | some b' => rw [hx] at h; injection h with he; subst he; exact ⟨x, List.Mem.head _, hx⟩
              | none => rw [hx] at h; rcases ih h with ⟨a, hm, ha⟩; exact ⟨a, List.Mem.tail _ hm, ha⟩
          rcases hmem _ _ _ hf with ⟨i, _, hi⟩
          rcases hmem _ _ _ hi with ⟨j, _, hj⟩
          cases hc : (i.val < j.val && quad i j) with
          | false => simp [hc] at hj
          | true =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            exact ⟨i, j, hc.1, hc.2⟩
        | none =>
          right; intro i j hij
          have hnone : ∀ {α β : Type} (l : List α) (g : α → Option β),
              l.findSome? g = none → ∀ a ∈ l, g a = none := by
            intro α β l g; induction l with
            | nil => intro _ _ h; cases h
            | cons x xs ih =>
              intro h a ha; dsimp only [List.findSome?] at h
              cases hx : g x with
              | some _ => rw [hx] at h; cases h
              | none => rw [hx] at h; cases ha with | head => exact hx | tail _ hm => exact ih h a hm
          have h1 := hnone _ _ hf i (List.mem_finRange i)
          have h2 := hnone _ _ h1 j (List.mem_finRange j)
          cases hq : quad i j with
          | false => rfl
          | true => simp [hij, hq] at h2
      have hdec_nonedge : (∃ i j : Fin 5, i.val < j.val ∧ quad i j = false) ∨
                          (∀ i j : Fin 5, i.val < j.val → quad i j = true) := by
        cases hf : (List.finRange 5).findSome? (fun i =>
            (List.finRange 5).findSome? (fun j => if i.val < j.val && !quad i j then some (i, j) else none)) with
        | some p =>
          left
          have hmem : ∀ {α β : Type} (l : List α) (g : α → Option β) (b : β),
              l.findSome? g = some b → ∃ a ∈ l, g a = some b := by
            intro α β l g b; induction l with
            | nil => intro h; cases h
            | cons x xs ih =>
              intro h; dsimp only [List.findSome?] at h
              cases hx : g x with
              | some b' => rw [hx] at h; injection h with he; subst he; exact ⟨x, List.Mem.head _, hx⟩
              | none => rw [hx] at h; rcases ih h with ⟨a, hm, ha⟩; exact ⟨a, List.Mem.tail _ hm, ha⟩
          rcases hmem _ _ _ hf with ⟨i, _, hi⟩
          rcases hmem _ _ _ hi with ⟨j, _, hj⟩
          cases hc : (i.val < j.val && !quad i j) with
          | false => simp [hc] at hj
          | true =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
            exact ⟨i, j, hc.1, hc.2⟩
        | none =>
          right; intro i j hij
          have hnone : ∀ {α β : Type} (l : List α) (g : α → Option β),
              l.findSome? g = none → ∀ a ∈ l, g a = none := by
            intro α β l g; induction l with
            | nil => intro _ _ h; cases h
            | cons x xs ih =>
              intro h a ha; dsimp only [List.findSome?] at h
              cases hx : g x with
              | some _ => rw [hx] at h; cases h
              | none => rw [hx] at h; cases ha with | head => exact hx | tail _ hm => exact ih h a hm
          have h1 := hnone _ _ hf i (List.mem_finRange i)
          have h2 := hnone _ _ h1 j (List.mem_finRange j)
          cases hq : quad i j with
          | true => rfl
          | false => simp [hij, hq] at h2
      have h5_pop2 : ∀ a b : Fin 5, a ≠ b → popcnt 5 (2 ^ a.val ^^^ 2 ^ b.val) = 2 := by decide
      have h5_lt : ∀ a : Fin 5, 2 ^ a.val < 32 := by decide
      have hpop5_sum : ∀ w : Nat, w < 32 → popcnt 5 w =
          (if w.testBit 0 then 1 else 0) + (if w.testBit 1 then 1 else 0) +
          (if w.testBit 2 then 1 else 0) + (if w.testBit 3 then 1 else 0) +
          (if w.testBit 4 then 1 else 0) := fun w hw =>
        (by decide : ∀ x : Fin 32, popcnt 5 x.val =
          (if x.val.testBit 0 then 1 else 0) + (if x.val.testBit 1 then 1 else 0) +
          (if x.val.testBit 2 then 1 else 0) + (if x.val.testBit 3 then 1 else 0) +
          (if x.val.testBit 4 then 1 else 0)) ⟨w, hw⟩
      have h31 : ∀ p : Fin 5, (31 : Nat).testBit p.val = true := by decide
      rcases hdec_edge with hnotE | hq_false
      · rcases hdec_nonedge with hnotK | hq_true
        · -- Case 3: neither `E_5` nor `K_5` → pure algebraic graph kill!
          exfalso
          rcases k5_graph_killed_alg quad hnotE hnotK with ⟨u, hu_lt, hforb⟩
          clear hnotE hnotK
          let z := mkZ0 piv (reqBit 5 lin quad u)
          have hz_lt : z < 32 := mkZ0_lt piv _
          have hpar : ∀ t : Fin 5, popcnt 5 (z &&& bas t) % 2 = reqBit 5 lin quad u t := by
            intro t
            have h := mkZ0_and_basis piv bas (reqBit 5 lin quad u) (fun a => (hbm a).1) hbr t
            dsimp only [z]
            have hlt : reqBit 5 lin quad u t < 2 := Nat.mod_lt _ (by decide)
            omega
          rcases canonVec_pauliEigen_of_parity ⟨5, hk, piv, bas, sh, lin, quad, hpm, hbl, hbm, hbr, hsl, hsp⟩ u z hpar with ⟨hs_lt, heig⟩
          have hz_off : z &&& (31 ^^^ u) = offZ5 quad u := by
            apply Nat.eq_of_testBit_eq; intro b
            rw [Nat.testBit_and]
            cases Decidable.em (b < 5) with
            | inr hge =>
              have hpow : 32 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ b by omega)
              rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz_lt hpow),
                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (offZ5_lt quad u) hpow)]; rfl
            | inl hb =>
              rw [offZ5_testBit quad u ⟨b, hb⟩, hmkz5 u ⟨b, hb⟩, Nat.testBit_xor, h31 ⟨b, hb⟩]
              cases hub : u.testBit b with
              | true => simp
              | false =>
                simp only [Bool.true_xor, Bool.true_and, Bool.not_false]
                unfold reqBit; simp [hub]
          apply hnoforb_r (xorLin 5 bas u) z _ (xorLin_lt bas hbl u) hz_lt hs_lt _ heig
          simp [isForbiddenPauli5, hxl5 u hu_lt, hz_off, hforb]
        · -- Case 2: `K_5` (`∀ i < j, quad i j = true`)!
          clear hnotE
          have hce_k5 : ∀ (w : Nat), w < 32 →
              quadPhase 5 lin quad w =
              ((if w.testBit 0 then (lin ⟨0, by decide⟩).val else 0) +
               (if w.testBit 1 then (lin ⟨1, by decide⟩).val else 0) +
               (if w.testBit 2 then (lin ⟨2, by decide⟩).val else 0) +
               (if w.testBit 3 then (lin ⟨3, by decide⟩).val else 0) +
               (if w.testBit 4 then (lin ⟨4, by decide⟩).val else 0) +
               2 * (popcnt 5 w * (popcnt 5 w - 1) / 2)) % 4 := by
            intro w hw
            have hdec : ∀ x : Fin 32,
                (if x.val.testBit 1 then (if x.val.testBit 0 then 1 else 0) else 0) +
                (if x.val.testBit 2 then (if x.val.testBit 0 then 1 else 0) + (if x.val.testBit 1 then 1 else 0) else 0) +
                (if x.val.testBit 3 then (if x.val.testBit 0 then 1 else 0) + (if x.val.testBit 1 then 1 else 0) + (if x.val.testBit 2 then 1 else 0) else 0) +
                (if x.val.testBit 4 then (if x.val.testBit 0 then 1 else 0) + (if x.val.testBit 1 then 1 else 0) + (if x.val.testBit 2 then 1 else 0) + (if x.val.testBit 3 then 1 else 0) else 0) =
                popcnt 5 x.val * (popcnt 5 x.val - 1) / 2 := by decide
            have he := hdec ⟨w, hw⟩; dsimp only at he
            have hmod4 : ∀ a b : Nat, (a % 4 + b) % 4 = (a + b) % 4 := fun a b => by omega
            simp only [quadPhase, countEdges,
                hq_true ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide), hq_true ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide),
                hq_true ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide), hq_true ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide),
                hq_true ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide), hq_true ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide),
                hq_true ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide), hq_true ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide),
                hq_true ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide), hq_true ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide),
                Bool.and_true, Nat.zero_add, Nat.add_zero, hmod4]
            rw [← he]; congr 1
            cases w.testBit 0 <;> cases w.testBit 1 <;> cases w.testBit 2 <;>
            cases w.testBit 3 <;> cases w.testBit 4 <;> simp <;> omega
          -- Check if `lin` mixes `{0,3}` and `{1,2}`!
          let is03 : Fin 5 → Bool := fun i => (lin i).val == 0 || (lin i).val == 3
          cases hf0 : (List.finRange 5).find? (fun i => is03 i) with
          | none =>
            -- All `lin i ∈ {1, 2}` → `b = 1`!
            have hall12 : ∀ i : Fin 5, (lin i).val = 1 ∨ (lin i).val = 2 := by
              intro i
              have h := List.find?_eq_none.mp hf0 i (List.mem_finRange i)
              have hi := (lin i).isLt
              dsimp only [is03] at h; simp only [Bool.or_eq_true, nat_beq_eq_true_iff] at h
              cases Decidable.em ((lin i).val = 1) with
              | inl h1 => exact Or.inl h1
              | inr hne1 => exact Or.inr (by omega)
            let bitOf : Fin 5 → Nat := fun i => if (lin i).val == 2 then 1 else 0
            let m : Nat := bitOf 0 + 2 * bitOf 1 + 4 * bitOf 2 + 8 * bitOf 3 + 16 * bitOf 4
            have hbo_lt : ∀ i : Fin 5, bitOf i < 2 := fun i => by dsimp only [bitOf]; split <;> omega
            have hm_lt : m < 32 := by
              have h0 := hbo_lt 0; have h1 := hbo_lt 1; have h2 := hbo_lt 2; have h3 := hbo_lt 3; have h4 := hbo_lt 4
              have hm : m = bitOf 0 + 2 * bitOf 1 + 4 * bitOf 2 + 8 * bitOf 3 + 16 * bitOf 4 := rfl
              omega
            have hidx_eq : ∀ (mv : Nat) (hmv : mv < 32) (x : Fin 32),
                ray224Zi ⟨192 + mv, by omega⟩ x =
                Zi.powI ((if x.val.testBit 0 then (if mv.testBit 0 then 2 else 1) else 0) +
                         (if x.val.testBit 1 then (if mv.testBit 1 then 2 else 1) else 0) +
                         (if x.val.testBit 2 then (if mv.testBit 2 then 2 else 1) else 0) +
                         (if x.val.testBit 3 then (if mv.testBit 3 then 2 else 1) else 0) +
                         (if x.val.testBit 4 then (if mv.testBit 4 then 2 else 1) else 0) +
                         2 * (popcnt 5 x.val * (popcnt 5 x.val - 1) / 2)) := by
              intro mv hmv x; unfold ray224Zi
              have h1 : ¬(192 + mv < 32) := by omega
              have h2 : ¬(192 + mv < 96) := by omega
              have h3 : ¬(192 + mv < 160) := by omega
              have hd : (192 + mv - 160) / 32 = 1 := by omega
              have hm : (192 + mv - 160) % 32 = mv := by omega
              simp only [h1, h2, h3, ↓reduceIte, hd, hm, Nat.reduceBEq, Bool.false_eq_true]
            have hm_bits : ∀ i : Fin 5, (if m.testBit i.val then 2 else 1) = (lin i).val := by
              have hdec : ∀ (x0 x1 x2 x3 x4 : Fin 2),
                  let mm := x0.val + 2 * x1.val + 4 * x2.val + 8 * x3.val + 16 * x4.val
                  mm.testBit 0 = (x0.val == 1) ∧ mm.testBit 1 = (x1.val == 1) ∧
                  mm.testBit 2 = (x2.val == 1) ∧ mm.testBit 3 = (x3.val == 1) ∧
                  mm.testBit 4 = (x4.val == 1) := by decide
              have hb := hdec ⟨bitOf ⟨0, by decide⟩, hbo_lt _⟩ ⟨bitOf ⟨1, by decide⟩, hbo_lt _⟩
                              ⟨bitOf ⟨2, by decide⟩, hbo_lt _⟩ ⟨bitOf ⟨3, by decide⟩, hbo_lt _⟩
                              ⟨bitOf ⟨4, by decide⟩, hbo_lt _⟩
              intro i
              have h12 := hall12 i
              have h1 : ∀ k : Fin 5, m.testBit k.val = (bitOf k == 1) := fun k => by
                match k with
                | ⟨0, _⟩ => exact hb.1 | ⟨1, _⟩ => exact hb.2.1 | ⟨2, _⟩ => exact hb.2.2.1
                | ⟨3, _⟩ => exact hb.2.2.2.1 | ⟨4, _⟩ => exact hb.2.2.2.2
              rw [h1 i]; dsimp only [bitOf]; rcases h12 with h | h <;> (simp only [h]; decide)
            refine ⟨q, ⟨192 + m, by omega⟩, fun x => ?_⟩
            rw [hr_eq x, hidx_eq m hm_lt x]; congr 1
            unfold canonVec; dsimp only
            have hshx : sh ^^^ x.val = x.val := by rw [hsh_0, Nat.zero_xor]
            rw [hcm_eq x, hxl5 x.val x.isLt, hshx, nat_beq_self]; simp only [↓reduceIte]
            rw [hce_k5 x.val x.isLt, hm_bits ⟨0, by decide⟩, hm_bits ⟨1, by decide⟩, hm_bits ⟨2, by decide⟩,
                hm_bits ⟨3, by decide⟩, hm_bits ⟨4, by decide⟩]
            unfold Zi.powI; rw [Nat.mod_mod]
          | some i03 =>
            cases hf1 : (List.finRange 5).find? (fun j => !is03 j) with
            | none =>
              -- All `lin i ∈ {0, 3}` → `b = 0`!
              have hall03 : ∀ i : Fin 5, (lin i).val = 0 ∨ (lin i).val = 3 := by
                intro i
                have h := List.find?_eq_none.mp hf1 i (List.mem_finRange i)
                have hi := (lin i).isLt
                dsimp only [is03] at h; simp only [Bool.not_eq_true', Bool.or_eq_false_iff, nat_beq_eq_false_iff] at h
                cases Decidable.em ((lin i).val = 0) with
                | inl h0 => exact Or.inl h0
                | inr hne0 =>
                  exact Or.inr (by
                    cases Decidable.em ((lin i).val = 3) with
                    | inl h3 => exact h3
                    | inr hne3 => exact False.elim (h ⟨hne0, hne3⟩))
              let bitOf : Fin 5 → Nat := fun i => if (lin i).val == 3 then 1 else 0
              let m : Nat := bitOf 0 + 2 * bitOf 1 + 4 * bitOf 2 + 8 * bitOf 3 + 16 * bitOf 4
              have hbo_lt : ∀ i : Fin 5, bitOf i < 2 := fun i => by dsimp only [bitOf]; split <;> omega
              have hm_lt : m < 32 := by
                have h0 := hbo_lt 0; have h1 := hbo_lt 1; have h2 := hbo_lt 2; have h3 := hbo_lt 3; have h4 := hbo_lt 4
                have hm : m = bitOf 0 + 2 * bitOf 1 + 4 * bitOf 2 + 8 * bitOf 3 + 16 * bitOf 4 := rfl
                omega
              have hidx_eq : ∀ (mv : Nat) (hmv : mv < 32) (x : Fin 32),
                  ray224Zi ⟨160 + mv, by omega⟩ x =
                  Zi.powI ((if x.val.testBit 0 then (if mv.testBit 0 then 3 else 0) else 0) +
                           (if x.val.testBit 1 then (if mv.testBit 1 then 3 else 0) else 0) +
                           (if x.val.testBit 2 then (if mv.testBit 2 then 3 else 0) else 0) +
                           (if x.val.testBit 3 then (if mv.testBit 3 then 3 else 0) else 0) +
                           (if x.val.testBit 4 then (if mv.testBit 4 then 3 else 0) else 0) +
                           2 * (popcnt 5 x.val * (popcnt 5 x.val - 1) / 2)) := by
                intro mv hmv x; unfold ray224Zi
                have h1 : ¬(160 + mv < 32) := by omega
                have h2 : ¬(160 + mv < 96) := by omega
                have h3 : ¬(160 + mv < 160) := by omega
                have hd : (160 + mv - 160) / 32 = 0 := by omega
                have hm : (160 + mv - 160) % 32 = mv := by omega
                simp only [h1, h2, h3, ↓reduceIte, hd, hm, nat_beq_self]
              have hm_bits : ∀ i : Fin 5, (if m.testBit i.val then 3 else 0) = (lin i).val := by
                have hdec : ∀ (x0 x1 x2 x3 x4 : Fin 2),
                    let mm := x0.val + 2 * x1.val + 4 * x2.val + 8 * x3.val + 16 * x4.val
                    mm.testBit 0 = (x0.val == 1) ∧ mm.testBit 1 = (x1.val == 1) ∧
                    mm.testBit 2 = (x2.val == 1) ∧ mm.testBit 3 = (x3.val == 1) ∧
                    mm.testBit 4 = (x4.val == 1) := by decide
                have hb := hdec ⟨bitOf ⟨0, by decide⟩, hbo_lt _⟩ ⟨bitOf ⟨1, by decide⟩, hbo_lt _⟩
                                ⟨bitOf ⟨2, by decide⟩, hbo_lt _⟩ ⟨bitOf ⟨3, by decide⟩, hbo_lt _⟩
                                ⟨bitOf ⟨4, by decide⟩, hbo_lt _⟩
                intro i
                have h03 := hall03 i
                have h1 : ∀ k : Fin 5, m.testBit k.val = (bitOf k == 1) := fun k => by
                  match k with
                  | ⟨0, _⟩ => exact hb.1 | ⟨1, _⟩ => exact hb.2.1 | ⟨2, _⟩ => exact hb.2.2.1
                  | ⟨3, _⟩ => exact hb.2.2.2.1 | ⟨4, _⟩ => exact hb.2.2.2.2
                rw [h1 i]; dsimp only [bitOf]; rcases h03 with h | h <;> (simp only [h]; decide)
              refine ⟨q, ⟨160 + m, by omega⟩, fun x => ?_⟩
              rw [hr_eq x, hidx_eq m hm_lt x]; congr 1
              unfold canonVec; dsimp only
              have hshx : sh ^^^ x.val = x.val := by rw [hsh_0, Nat.zero_xor]
              rw [hcm_eq x, hxl5 x.val x.isLt, hshx, nat_beq_self]; simp only [↓reduceIte]
              rw [hce_k5 x.val x.isLt, hm_bits ⟨0, by decide⟩, hm_bits ⟨1, by decide⟩, hm_bits ⟨2, by decide⟩,
                  hm_bits ⟨3, by decide⟩, hm_bits ⟨4, by decide⟩]
              unfold Zi.powI; rw [Nat.mod_mod]
            | some j12 =>
              -- Mixed `lin`: `i03 ∈ {0, 3}`, `j12 ∈ {1, 2}` → `u = 2^i03 ^^^ 2^j12` gives forbidden `(0, 2, 1)`!
              exfalso
              have hi03 : (lin i03).val = 0 ∨ (lin i03).val = 3 := by
                have h := List.find?_some hf0; dsimp only [is03] at h
                simp only [Bool.or_eq_true, nat_beq_eq_true_iff] at h; exact h
              have hj12 : (lin j12).val = 1 ∨ (lin j12).val = 2 := by
                have h := List.find?_some hf1; dsimp only [is03] at h
                simp only [Bool.not_eq_true', Bool.or_eq_false_iff, nat_beq_eq_false_iff] at h
                have := (lin j12).isLt
                cases Decidable.em ((lin j12).val = 1) with
                | inl h1 => exact Or.inl h1
                | inr hne1 => exact Or.inr (by omega)
              have hne : i03 ≠ j12 := fun h => by subst h; rcases hi03 with h1 | h1 <;> rcases hj12 with h2 | h2 <;> omega
              let u := 2 ^ i03.val ^^^ 2 ^ j12.val
              have hu_lt : u < 32 := Nat.xor_lt_two_pow (n := 5) (h5_lt i03) (h5_lt j12)
              have hu_pop : popcnt 5 u = 2 := h5_pop2 i03 j12 hne
              let z := mkZ0 piv (reqBit 5 lin quad u)
              have hz_lt : z < 32 := mkZ0_lt piv _
              have hpar : ∀ t : Fin 5, popcnt 5 (z &&& bas t) % 2 = reqBit 5 lin quad u t := by
                intro t; have h := mkZ0_and_basis piv bas (reqBit 5 lin quad u) (fun a => (hbm a).1) hbr t
                dsimp only [z]; have hlt : reqBit 5 lin quad u t < 2 := Nat.mod_lt _ (by decide); omega
              rcases canonVec_pauliEigen_of_parity ⟨5, hk, piv, bas, sh, lin, quad, hpm, hbl, hbm, hbr, hsl, hsp⟩ u z hpar with ⟨hs_lt, heig⟩
              have hqs_k5 : ∀ a b : Fin 5, quadSym quad a b = (a.val != b.val) := by
                intro a b; unfold quadSym
                cases Decidable.em (a.val < b.val) with
                | inl h =>
                  have hne' : (a.val != b.val) = true := nat_bne_eq_true_iff.mpr (by omega)
                  simp only [h, hq_true a b h, hne', ↓reduceIte]
                | inr h =>
                  cases Decidable.em (b.val < a.val) with
                  | inl h' =>
                    have hne' : (a.val != b.val) = true := nat_bne_eq_true_iff.mpr (by omega)
                    simp only [h, h', hq_true b a h', hne', ↓reduceIte]
                  | inr h' =>
                    have heq : a.val = b.val := by omega
                    have hbf : (a.val != b.val) = false := by
                      change (!(a.val == b.val)) = false; rw [heq, nat_beq_self]; rfl
                    simp only [h, h', hbf, ↓reduceIte]
              have hcs_u : ∀ t : Fin 5, countEdgesSym 5 quad u t = if u.testBit t.val then 1 else 2 := by
                intro t; rw [countEdgesSym_pair quad i03 j12 t hne, hqs_k5 i03 t, hqs_k5 j12 t, testBit_xor_two_pow i03 j12 hne t]
                cases hi : (i03.val == t.val) with
                | true =>
                  cases hj : (j12.val == t.val) with
                  | true =>
                    exfalso; have h1 := Nat.eq_of_beq_eq_true hi; have h2 := Nat.eq_of_beq_eq_true hj
                    exact hne (Fin.ext (h1.trans h2.symm))
                  | false =>
                    simp only [bne, hi, hj]; rfl
                | false =>
                  cases hj : (j12.val == t.val) with
                  | true => simp only [bne, hi, hj]; rfl
                  | false => simp only [bne, hi, hj]; rfl
              have hnz0 : popcnt 5 (z &&& (31 ^^^ u)) = 0 := by
                have hz0 : z &&& (31 ^^^ u) = 0 := by
                  apply Nat.eq_of_testBit_eq; intro b; rw [Nat.testBit_and, Nat.zero_testBit]
                  cases Decidable.em (b < 5) with
                  | inr hge =>
                    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ b by omega)))]; rfl
                  | inl hb =>
                    rw [hmkz5 u ⟨b, hb⟩, Nat.testBit_xor, h31 ⟨b, hb⟩]
                    unfold reqBit; rw [hcs_u ⟨b, hb⟩]
                    cases u.testBit b with
                    | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rfl
                    | true => simp only [↓reduceIte, Bool.true_xor, Bool.not_true, Bool.and_false]
                rw [hz0]; rfl
              have hpop_uz : popcnt 5 (u &&& z) = ((lin i03).val + 1) % 2 + ((lin j12).val + 1) % 2 := by
                have huz_lt : u &&& z < 32 := by
                  apply lt_two_pow_of_testBit (n := 5); intro b hb; rw [Nat.testBit_and]
                  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hb))]; rfl
                rw [hpop5_sum _ huz_lt]
                have hbit : ∀ t : Fin 5, (if (u &&& z).testBit t.val then 1 else 0) =
                    (if t = i03 then ((lin i03).val + 1) % 2 else 0) + (if t = j12 then ((lin j12).val + 1) % 2 else 0) := by
                  intro t; rw [Nat.testBit_and, hmkz5 u t]; unfold reqBit; rw [hcs_u t]
                  have hut : u.testBit t.val = (i03.val == t.val || j12.val == t.val) := testBit_xor_two_pow i03 j12 hne t
                  cases Decidable.em (t = i03) with
                  | inl ht =>
                    subst ht; have hne' : t ≠ j12 := hne
                    have hu1 : u.testBit t.val = true := by rw [hut, nat_beq_self]; rfl
                    rw [hu1]; simp only [hne', ↓reduceIte, Bool.true_and, Nat.add_zero]
                    have hm : ((lin t).val % 2 + 1) % 2 = ((lin t).val + 1) % 2 := by omega
                    rw [hm]; cases hc : (((lin t).val + 1) % 2 == 1) with
                    | true => have h1 := Nat.eq_of_beq_eq_true hc; rw [h1]; rfl
                    | false => have : ((lin t).val + 1) % 2 ≠ 1 := fun h => by rw [h] at hc; cases hc
                               simp only [Bool.false_eq_true, ↓reduceIte]; omega
                  | inr hti =>
                    cases Decidable.em (t = j12) with
                    | inl ht =>
                      subst ht
                      have hu1 : u.testBit t.val = true := by rw [hut, nat_beq_self, Bool.or_true]
                      rw [hu1]; simp only [hti, ↓reduceIte, Bool.true_and, Nat.zero_add]
                      have hm : ((lin t).val % 2 + 1) % 2 = ((lin t).val + 1) % 2 := by omega
                      rw [hm]; cases hc : (((lin t).val + 1) % 2 == 1) with
                      | true => have h1 := Nat.eq_of_beq_eq_true hc; rw [h1]; rfl
                      | false => have : ((lin t).val + 1) % 2 ≠ 1 := fun h => by rw [h] at hc; cases hc
                                 simp only [Bool.false_eq_true, ↓reduceIte]; omega
                    | inr htj =>
                      have hu0 : u.testBit t.val = false := by
                        rw [hut, nat_beq_false_of_ne (fun hv => hti (Fin.ext hv.symm)),
                            nat_beq_false_of_ne (fun hv => htj (Fin.ext hv.symm))]; rfl
                      rw [hu0]; simp only [Bool.false_and, Bool.false_eq_true, hti, htj, ↓reduceIte, Nat.add_zero]
                rw [hbit ⟨0, by decide⟩, hbit ⟨1, by decide⟩, hbit ⟨2, by decide⟩, hbit ⟨3, by decide⟩, hbit ⟨4, by decide⟩]
                have hsum5 : ∀ (p : Fin 5) (v : Nat),
                    (if (⟨0, by decide⟩ : Fin 5) = p then v else 0) + (if (⟨1, by decide⟩ : Fin 5) = p then v else 0) +
                    (if (⟨2, by decide⟩ : Fin 5) = p then v else 0) + (if (⟨3, by decide⟩ : Fin 5) = p then v else 0) +
                    (if (⟨4, by decide⟩ : Fin 5) = p then v else 0) = v := fun p v => by
                  match p with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => simp
                have hs1 := hsum5 i03 (((lin i03).val + 1) % 2)
                have hs2 := hsum5 j12 (((lin j12).val + 1) % 2)
                omega
              have hqp_u : quadPhase 5 lin quad u = ((lin i03).val + (lin j12).val + 2) % 4 := by
                rw [hce_k5 u hu_lt, hu_pop]
                have hterm : ∀ t : Fin 5, (if u.testBit t.val then (lin t).val else 0) =
                    (if t = i03 then (lin i03).val else 0) + (if t = j12 then (lin j12).val else 0) := by
                  intro t; rw [testBit_xor_two_pow i03 j12 hne t]
                  cases Decidable.em (t = i03) with
                  | inl h => subst h; rw [nat_beq_self]; simp only [Bool.true_or, hne, ↓reduceIte, Nat.add_zero]
                  | inr hti =>
                    cases Decidable.em (t = j12) with
                    | inl h => subst h; rw [nat_beq_self, Bool.or_true]; simp only [hti, ↓reduceIte, Nat.zero_add]
                    | inr htj =>
                      rw [nat_beq_false_of_ne (fun hv => hti (Fin.ext hv.symm)),
                          nat_beq_false_of_ne (fun hv => htj (Fin.ext hv.symm))]
                      simp only [Bool.false_or, Bool.false_eq_true, hti, htj, ↓reduceIte, Nat.add_zero]
                rw [hterm ⟨0, by decide⟩, hterm ⟨1, by decide⟩, hterm ⟨2, by decide⟩, hterm ⟨3, by decide⟩, hterm ⟨4, by decide⟩]
                have hsum5 : ∀ (p : Fin 5) (v : Nat),
                    (if (⟨0, by decide⟩ : Fin 5) = p then v else 0) + (if (⟨1, by decide⟩ : Fin 5) = p then v else 0) +
                    (if (⟨2, by decide⟩ : Fin 5) = p then v else 0) + (if (⟨3, by decide⟩ : Fin 5) = p then v else 0) +
                    (if (⟨4, by decide⟩ : Fin 5) = p then v else 0) = v := fun p v => by
                  match p with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => simp
                have hs1 := hsum5 i03 (lin i03).val
                have hs2 := hsum5 j12 (lin j12).val
                congr 1; omega
              have hs_eq1 : ((3 * popcnt 5 (xorLin 5 bas u &&& z) + 2 * popcnt 5 (z &&& sh) + quadPhase 5 lin quad u) % 4) / 2 = 1 := by
                rw [hxl5 u hu_lt, hsh_0, Nat.and_zero, hpop_uz, hqp_u]
                have h0 : popcnt 5 0 = 0 := rfl; rw [h0]
                rcases hi03 with h1 | h1 <;> rcases hj12 with h2 | h2 <;> rw [h1, h2]
              apply hnoforb_r (xorLin 5 bas u) z _ (xorLin_lt bas hbl u) hz_lt hs_lt _ heig
              unfold isForbiddenPauli5; rw [hs_eq1, hxl5 u hu_lt, hnz0, hu_pop]; rfl
      · -- Case 1: `E_5` (`∀ i < j, quad i j = false`)!
        have hce0 : ∀ (w : Nat), quadPhase 5 lin quad w =
            ((if w.testBit 0 then (lin ⟨0, by decide⟩).val else 0) +
             (if w.testBit 1 then (lin ⟨1, by decide⟩).val else 0) +
             (if w.testBit 2 then (lin ⟨2, by decide⟩).val else 0) +
             (if w.testBit 3 then (lin ⟨3, by decide⟩).val else 0) +
             (if w.testBit 4 then (lin ⟨4, by decide⟩).val else 0)) % 4 := by
          intro w
          have hmod4 : ∀ a b : Nat, (a % 4 + b) % 4 = (a + b) % 4 := fun a b => by omega
          simp only [quadPhase, countEdges,
              hq_false ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide), hq_false ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide),
              hq_false ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide), hq_false ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide),
              hq_false ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide), hq_false ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide),
              hq_false ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide), hq_false ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide),
              hq_false ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide), hq_false ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide),
              Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.mul_zero, hmod4]
        cases hf0 : (List.finRange 5).find? (fun i => (lin i).val < 2) with
        | none =>
          -- All `lin i ≥ 2` → `b = 1` (`ray224Zi ⟨128 + m, _⟩`)!
          have hall_ge2 : ∀ i : Fin 5, 2 ≤ (lin i).val := by
            intro i; have h := List.find?_eq_none.mp hf0 i (List.mem_finRange i)
            simp only [decide_eq_true_eq] at h; omega
          let bitOf : Fin 5 → Nat := fun i => (lin i).val % 2
          let m : Nat := bitOf 0 + 2 * bitOf 1 + 4 * bitOf 2 + 8 * bitOf 3 + 16 * bitOf 4
          have hbo_lt : ∀ i : Fin 5, bitOf i < 2 := fun i => Nat.mod_lt _ (by decide)
          have hm_lt : m < 32 := by
            have h0 := hbo_lt 0; have h1 := hbo_lt 1; have h2 := hbo_lt 2; have h3 := hbo_lt 3; have h4 := hbo_lt 4
            have hm : m = bitOf 0 + 2 * bitOf 1 + 4 * bitOf 2 + 8 * bitOf 3 + 16 * bitOf 4 := rfl
            omega
          have hidx_eq : ∀ (mv : Nat) (hmv : mv < 32) (x : Fin 32),
              ray224Zi ⟨128 + mv, by omega⟩ x =
              Zi.powI ((if x.val.testBit 0 then 2 + (if mv.testBit 0 then 1 else 0) else 0) +
                       (if x.val.testBit 1 then 2 + (if mv.testBit 1 then 1 else 0) else 0) +
                       (if x.val.testBit 2 then 2 + (if mv.testBit 2 then 1 else 0) else 0) +
                       (if x.val.testBit 3 then 2 + (if mv.testBit 3 then 1 else 0) else 0) +
                       (if x.val.testBit 4 then 2 + (if mv.testBit 4 then 1 else 0) else 0)) := by
            intro mv hmv x; unfold ray224Zi
            have h1 : ¬(128 + mv < 32) := by omega
            have h2 : ¬(128 + mv < 96) := by omega
            have h3 : 128 + mv < 160 := by omega
            have hd : (128 + mv - 96) / 32 = 1 := by omega
            have hm : (128 + mv - 96) % 32 = mv := by omega
            simp only [h1, h2, h3, ↓reduceIte, hd, hm, Nat.mul_one]
          have hm_bits : ∀ i : Fin 5, 2 + (if m.testBit i.val then 1 else 0) = (lin i).val := by
            have hdec : ∀ (x0 x1 x2 x3 x4 : Fin 2),
                let mm := x0.val + 2 * x1.val + 4 * x2.val + 8 * x3.val + 16 * x4.val
                (if mm.testBit 0 then 1 else 0) = x0.val ∧ (if mm.testBit 1 then 1 else 0) = x1.val ∧
                (if mm.testBit 2 then 1 else 0) = x2.val ∧ (if mm.testBit 3 then 1 else 0) = x3.val ∧
                (if mm.testBit 4 then 1 else 0) = x4.val := by decide
            have hb := hdec ⟨bitOf ⟨0, by decide⟩, hbo_lt _⟩ ⟨bitOf ⟨1, by decide⟩, hbo_lt _⟩
                            ⟨bitOf ⟨2, by decide⟩, hbo_lt _⟩ ⟨bitOf ⟨3, by decide⟩, hbo_lt _⟩
                            ⟨bitOf ⟨4, by decide⟩, hbo_lt _⟩
            intro i
            have hge := hall_ge2 i; have hlt := (lin i).isLt
            have h1 : ∀ k : Fin 5, (if m.testBit k.val then 1 else 0) = bitOf k := fun k => by
              match k with
              | ⟨0, _⟩ => exact hb.1 | ⟨1, _⟩ => exact hb.2.1 | ⟨2, _⟩ => exact hb.2.2.1
              | ⟨3, _⟩ => exact hb.2.2.2.1 | ⟨4, _⟩ => exact hb.2.2.2.2
            rw [h1 i]; dsimp only [bitOf]; omega
          refine ⟨q, ⟨128 + m, by omega⟩, fun x => ?_⟩
          rw [hr_eq x, hidx_eq m hm_lt x]; congr 1
          unfold canonVec; dsimp only
          have hshx : sh ^^^ x.val = x.val := by rw [hsh_0, Nat.zero_xor]
          rw [hcm_eq x, hxl5 x.val x.isLt, hshx, nat_beq_self]; simp only [↓reduceIte]
          rw [hce0 x.val, hm_bits ⟨0, by decide⟩, hm_bits ⟨1, by decide⟩, hm_bits ⟨2, by decide⟩,
              hm_bits ⟨3, by decide⟩, hm_bits ⟨4, by decide⟩]
          unfold Zi.powI; rw [Nat.mod_mod]
        | some i_lt2 =>
          cases hf1 : (List.finRange 5).find? (fun j => 2 ≤ (lin j).val) with
          | none =>
            -- All `lin i < 2` → `b = 0` (`ray224Zi ⟨96 + m, _⟩`)!
            have hall_lt2 : ∀ i : Fin 5, (lin i).val < 2 := by
              intro i; have h := List.find?_eq_none.mp hf1 i (List.mem_finRange i)
              simp only [decide_eq_true_eq] at h; omega
            let bitOf : Fin 5 → Nat := fun i => (lin i).val % 2
            let m : Nat := bitOf 0 + 2 * bitOf 1 + 4 * bitOf 2 + 8 * bitOf 3 + 16 * bitOf 4
            have hbo_lt : ∀ i : Fin 5, bitOf i < 2 := fun i => Nat.mod_lt _ (by decide)
            have hm_lt : m < 32 := by
              have h0 := hbo_lt 0; have h1 := hbo_lt 1; have h2 := hbo_lt 2; have h3 := hbo_lt 3; have h4 := hbo_lt 4
              have hm : m = bitOf 0 + 2 * bitOf 1 + 4 * bitOf 2 + 8 * bitOf 3 + 16 * bitOf 4 := rfl
              omega
            have hidx_eq : ∀ (mv : Nat) (hmv : mv < 32) (x : Fin 32),
                ray224Zi ⟨96 + mv, by omega⟩ x =
                Zi.powI ((if x.val.testBit 0 then (if mv.testBit 0 then 1 else 0) else 0) +
                         (if x.val.testBit 1 then (if mv.testBit 1 then 1 else 0) else 0) +
                         (if x.val.testBit 2 then (if mv.testBit 2 then 1 else 0) else 0) +
                         (if x.val.testBit 3 then (if mv.testBit 3 then 1 else 0) else 0) +
                         (if x.val.testBit 4 then (if mv.testBit 4 then 1 else 0) else 0)) := by
              intro mv hmv x; unfold ray224Zi
              have h1 : ¬(96 + mv < 32) := by omega
              have h2 : ¬(96 + mv < 96) := by omega
              have h3 : 96 + mv < 160 := by omega
              have hd : (96 + mv - 96) / 32 = 0 := by omega
              have hm : (96 + mv - 96) % 32 = mv := by omega
              simp only [h1, h2, h3, ↓reduceIte, hd, hm, Nat.mul_zero, Nat.zero_add]
            have hm_bits : ∀ i : Fin 5, (if m.testBit i.val then 1 else 0) = (lin i).val := by
              have hdec : ∀ (x0 x1 x2 x3 x4 : Fin 2),
                  let mm := x0.val + 2 * x1.val + 4 * x2.val + 8 * x3.val + 16 * x4.val
                  (if mm.testBit 0 then 1 else 0) = x0.val ∧ (if mm.testBit 1 then 1 else 0) = x1.val ∧
                  (if mm.testBit 2 then 1 else 0) = x2.val ∧ (if mm.testBit 3 then 1 else 0) = x3.val ∧
                  (if mm.testBit 4 then 1 else 0) = x4.val := by decide
              have hb := hdec ⟨bitOf ⟨0, by decide⟩, hbo_lt _⟩ ⟨bitOf ⟨1, by decide⟩, hbo_lt _⟩
                              ⟨bitOf ⟨2, by decide⟩, hbo_lt _⟩ ⟨bitOf ⟨3, by decide⟩, hbo_lt _⟩
                              ⟨bitOf ⟨4, by decide⟩, hbo_lt _⟩
              intro i
              have hlt := hall_lt2 i
              have h1 : ∀ k : Fin 5, (if m.testBit k.val then 1 else 0) = bitOf k := fun k => by
                match k with
                | ⟨0, _⟩ => exact hb.1 | ⟨1, _⟩ => exact hb.2.1 | ⟨2, _⟩ => exact hb.2.2.1
                | ⟨3, _⟩ => exact hb.2.2.2.1 | ⟨4, _⟩ => exact hb.2.2.2.2
              rw [h1 i]; dsimp only [bitOf]; omega
            refine ⟨q, ⟨96 + m, by omega⟩, fun x => ?_⟩
            rw [hr_eq x, hidx_eq m hm_lt x]; congr 1
            unfold canonVec; dsimp only
            have hshx : sh ^^^ x.val = x.val := by rw [hsh_0, Nat.zero_xor]
            rw [hcm_eq x, hxl5 x.val x.isLt, hshx, nat_beq_self]; simp only [↓reduceIte]
            rw [hce0 x.val, hm_bits ⟨0, by decide⟩, hm_bits ⟨1, by decide⟩, hm_bits ⟨2, by decide⟩,
                hm_bits ⟨3, by decide⟩, hm_bits ⟨4, by decide⟩]
            unfold Zi.powI; rw [Nat.mod_mod]
          | some j_ge2 =>
            -- Mixed `lin`: `lin i_lt2 < 2`, `lin j_ge2 ≥ 2` → `u = 2^i_lt2 ^^^ 2^j_ge2` gives forbidden `(0, 2, 1)`!
            exfalso
            have hfs0 := List.find?_some hf0
            have hfs1 := List.find?_some hf1
            have hi_lt2 : (lin i_lt2).val < 2 := of_decide_eq_true hfs0
            have hj_ge2 : 2 ≤ (lin j_ge2).val := of_decide_eq_true hfs1
            have hj_lt4 : (lin j_ge2).val < 4 := (lin j_ge2).isLt
            have hne : i_lt2 ≠ j_ge2 := fun h => by subst h; omega
            let u := 2 ^ i_lt2.val ^^^ 2 ^ j_ge2.val
            have hu_lt : u < 32 := Nat.xor_lt_two_pow (n := 5) (h5_lt i_lt2) (h5_lt j_ge2)
            have hu_pop : popcnt 5 u = 2 := h5_pop2 i_lt2 j_ge2 hne
            let z := mkZ0 piv (reqBit 5 lin quad u)
            have hz_lt : z < 32 := mkZ0_lt piv _
            have hpar : ∀ t : Fin 5, popcnt 5 (z &&& bas t) % 2 = reqBit 5 lin quad u t := by
              intro t; have h := mkZ0_and_basis piv bas (reqBit 5 lin quad u) (fun a => (hbm a).1) hbr t
              dsimp only [z]; have hlt : reqBit 5 lin quad u t < 2 := Nat.mod_lt _ (by decide); omega
            rcases canonVec_pauliEigen_of_parity ⟨5, hk, piv, bas, sh, lin, quad, hpm, hbl, hbm, hbr, hsl, hsp⟩ u z hpar with ⟨hs_lt, heig⟩
            have hqs_e5 : ∀ a b : Fin 5, quadSym quad a b = false := by
              intro a b; unfold quadSym
              cases Decidable.em (a.val < b.val) with
              | inl h => simp [h, hq_false a b h]
              | inr h =>
                cases Decidable.em (b.val < a.val) with
                | inl h' => simp [h, h', hq_false b a h']
                | inr h' => simp [h, h']
            have hcs_u : ∀ t : Fin 5, countEdgesSym 5 quad u t = 0 := by
              intro t; rw [countEdgesSym_pair quad i_lt2 j_ge2 t hne, hqs_e5, hqs_e5]; rfl
            have hnz0 : popcnt 5 (z &&& (31 ^^^ u)) = 0 := by
              have hz0 : z &&& (31 ^^^ u) = 0 := by
                apply Nat.eq_of_testBit_eq; intro b; rw [Nat.testBit_and, Nat.zero_testBit]
                cases Decidable.em (b < 5) with
                | inr hge =>
                  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ b by omega)))]; rfl
                | inl hb =>
                  rw [hmkz5 u ⟨b, hb⟩, Nat.testBit_xor, h31 ⟨b, hb⟩]
                  unfold reqBit; rw [hcs_u ⟨b, hb⟩]
                  cases u.testBit b <;> simp
              rw [hz0]; rfl
            have hpop_uz : popcnt 5 (u &&& z) = (lin i_lt2).val % 2 + (lin j_ge2).val % 2 := by
              have huz_lt : u &&& z < 32 := by
                apply lt_two_pow_of_testBit (n := 5); intro b hb; rw [Nat.testBit_and]
                rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hb))]; rfl
              rw [hpop5_sum _ huz_lt]
              have hbit : ∀ t : Fin 5, (if (u &&& z).testBit t.val then 1 else 0) =
                  (if t = i_lt2 then (lin i_lt2).val % 2 else 0) + (if t = j_ge2 then (lin j_ge2).val % 2 else 0) := by
                intro t; rw [Nat.testBit_and, hmkz5 u t]; unfold reqBit; rw [hcs_u t]
                have hut : u.testBit t.val = (i_lt2.val == t.val || j_ge2.val == t.val) := testBit_xor_two_pow i_lt2 j_ge2 hne t
                cases Decidable.em (t = i_lt2) with
                | inl ht =>
                  subst ht; have hu1 : u.testBit t.val = true := by rw [hut, nat_beq_self]; rfl
                  rw [hu1]; simp only [hne, ↓reduceIte, Bool.true_and, Nat.add_zero, Nat.mod_mod]
                  cases hc : ((lin t).val % 2 == 1) with
                  | true => have h1 := Nat.eq_of_beq_eq_true hc; rw [h1]; rfl
                  | false => have : (lin t).val % 2 ≠ 1 := fun h => by rw [h] at hc; cases hc
                             simp only [Bool.false_eq_true, ↓reduceIte]; omega
                | inr hti =>
                  cases Decidable.em (t = j_ge2) with
                  | inl ht =>
                    subst ht; have hu1 : u.testBit t.val = true := by rw [hut, nat_beq_self, Bool.or_true]
                    rw [hu1]; simp only [hti, ↓reduceIte, Bool.true_and, Nat.zero_add, Nat.add_zero, Nat.mod_mod]
                    cases hc : ((lin t).val % 2 == 1) with
                    | true => have h1 := Nat.eq_of_beq_eq_true hc; rw [h1]; rfl
                    | false => have : (lin t).val % 2 ≠ 1 := fun h => by rw [h] at hc; cases hc
                               simp only [Bool.false_eq_true, ↓reduceIte]; omega
                  | inr htj =>
                    have hu0 : u.testBit t.val = false := by
                      rw [hut, nat_beq_false_of_ne (fun hv => hti (Fin.ext hv.symm)),
                          nat_beq_false_of_ne (fun hv => htj (Fin.ext hv.symm))]; rfl
                    rw [hu0]; simp only [Bool.false_and, Bool.false_eq_true, hti, htj, ↓reduceIte, Nat.add_zero]
              rw [hbit ⟨0, by decide⟩, hbit ⟨1, by decide⟩, hbit ⟨2, by decide⟩, hbit ⟨3, by decide⟩, hbit ⟨4, by decide⟩]
              have hsum5 : ∀ (p : Fin 5) (v : Nat),
                  (if (⟨0, by decide⟩ : Fin 5) = p then v else 0) + (if (⟨1, by decide⟩ : Fin 5) = p then v else 0) +
                  (if (⟨2, by decide⟩ : Fin 5) = p then v else 0) + (if (⟨3, by decide⟩ : Fin 5) = p then v else 0) +
                  (if (⟨4, by decide⟩ : Fin 5) = p then v else 0) = v := fun p v => by
                match p with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => simp
              have hs1 := hsum5 i_lt2 ((lin i_lt2).val % 2)
              have hs2 := hsum5 j_ge2 ((lin j_ge2).val % 2)
              omega
            have hqp_u : quadPhase 5 lin quad u = ((lin i_lt2).val + (lin j_ge2).val) % 4 := by
              rw [hce0 u]
              have hterm : ∀ t : Fin 5, (if u.testBit t.val then (lin t).val else 0) =
                  (if t = i_lt2 then (lin i_lt2).val else 0) + (if t = j_ge2 then (lin j_ge2).val else 0) := by
                intro t; rw [testBit_xor_two_pow i_lt2 j_ge2 hne t]
                cases Decidable.em (t = i_lt2) with
                | inl h => subst h; rw [nat_beq_self]; simp only [Bool.true_or, hne, ↓reduceIte, Nat.add_zero]
                | inr hti =>
                  cases Decidable.em (t = j_ge2) with
                  | inl h => subst h; rw [nat_beq_self, Bool.or_true]; simp only [hti, ↓reduceIte, Nat.zero_add]
                  | inr htj =>
                    rw [nat_beq_false_of_ne (fun hv => hti (Fin.ext hv.symm)),
                        nat_beq_false_of_ne (fun hv => htj (Fin.ext hv.symm))]
                    simp only [Bool.false_or, Bool.false_eq_true, hti, htj, ↓reduceIte, Nat.add_zero]
              rw [hterm ⟨0, by decide⟩, hterm ⟨1, by decide⟩, hterm ⟨2, by decide⟩, hterm ⟨3, by decide⟩, hterm ⟨4, by decide⟩]
              have hsum5 : ∀ (p : Fin 5) (v : Nat),
                  (if (⟨0, by decide⟩ : Fin 5) = p then v else 0) + (if (⟨1, by decide⟩ : Fin 5) = p then v else 0) +
                  (if (⟨2, by decide⟩ : Fin 5) = p then v else 0) + (if (⟨3, by decide⟩ : Fin 5) = p then v else 0) +
                  (if (⟨4, by decide⟩ : Fin 5) = p then v else 0) = v := fun p v => by
                match p with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => simp
              have hs1 := hsum5 i_lt2 (lin i_lt2).val
              have hs2 := hsum5 j_ge2 (lin j_ge2).val
              congr 1; omega
            have hs_eq1 : ((3 * popcnt 5 (xorLin 5 bas u &&& z) + 2 * popcnt 5 (z &&& sh) + quadPhase 5 lin quad u) % 4) / 2 = 1 := by
              rw [hxl5 u hu_lt, hsh_0, Nat.and_zero, hpop_uz, hqp_u]
              have h0 : popcnt 5 0 = 0 := rfl; rw [h0]
              have h1 : (lin i_lt2).val = 0 ∨ (lin i_lt2).val = 1 := by
                cases Decidable.em ((lin i_lt2).val = 0) with | inl h => exact Or.inl h | inr h => exact Or.inr (by omega)
              have h2 : (lin j_ge2).val = 2 ∨ (lin j_ge2).val = 3 := by
                cases Decidable.em ((lin j_ge2).val = 2) with | inl h => exact Or.inl h | inr h => exact Or.inr (by omega)
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2]
            apply hnoforb_r (xorLin 5 bas u) z _ (xorLin_lt bas hbl u) hz_lt hs_lt _ heig
            unfold isForbiddenPauli5; rw [hs_eq1, hxl5 u hu_lt, hnz0, hu_pop]; rfl
  | k + 6 => exact False.elim (by omega)

end Wirkung.ExactStabilizerRankT5T6.Rays5Classify
