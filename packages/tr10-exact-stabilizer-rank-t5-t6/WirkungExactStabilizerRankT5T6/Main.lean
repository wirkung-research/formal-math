import WirkungExactStabilizerRankT5T6.Core
import WirkungExactStabilizerRankT5T6.Galois65537
import WirkungExactStabilizerRankT5T6.PauliProj
import WirkungExactStabilizerRankT5T6.RaysCanon
import WirkungExactStabilizerRankT5T6.Rays5Classify
import WirkungExactStabilizerRankT5T6.Final224
import WirkungExactStabilizerRankT5T6.Forbidden9

/-!
# Exact Stabilizer Rank `χ(|T⟩^{⊗5}) = 6` and `χ(|T⟩^{⊗6}) = 6` (`Main`)

Combines:
- `Forbidden9.no_forbidden_pauli_in_T5_decomp` (all `1,320` forbidden 5-qubit Paulis)
- `Rays5Classify.surviving_ray5_mem_224` (`2,423,520 → 224` canonical surviving rays)
- `Final224.no_T5_decomp_in_224` (`170` bit-packed `HexCert`s over `F_65537`)
- Exact `⟨0|_6` slice lifting (`|T⟩^{⊗6} → |T⟩^{⊗5}`)
- Constructive 6-term Bravyi–Smith–Smolin Magic-Cat upper-bound witnesses

to establish the exact stabilizer ranks:
  `χ(|T⟩^{⊗5}) = 6` and `χ(|T⟩^{⊗6}) = 6`
over EVERY `Cyclo8Ring R` (with `2` invertible for the upper bound; in particular `ℂ` and `ℚ(ζ_8)`),
in pure Lean 4.36.0 Core (`import Init` only, zero Mathlib, zero `Classical.choice`, zero `sorry`).
-/

namespace Wirkung.ExactStabilizerRankT5T6.Main

open Wirkung.ExactStabilizerRankT5T6
open Wirkung.ExactStabilizerRankT5T6.Galois65537
open Wirkung.ExactStabilizerRankT5T6.PauliProj
open Wirkung.ExactStabilizerRankT5T6.RaysCanon
open Wirkung.ExactStabilizerRankT5T6.Rays5Classify
open Wirkung.ExactStabilizerRankT5T6.Final224Orbits
open Wirkung.ExactStabilizerRankT5T6.Final224
open Wirkung.ExactStabilizerRankT5T6.Forbidden9

/-! ### Equivalence of `HasStabDecomp` (`List.finRange.foldl`) and `sumR` -/

private theorem foldl_finRange_eq_sumR {R : Type} [Cyclo8Ring R] :
    ∀ (k : Nat) (f : Fin k → R),
      (List.finRange k).foldl (fun acc j => Cyclo8Ring.add acc (f j)) Cyclo8Ring.zero =
      sumR k f := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
    intro f
    have hfr : List.finRange (m + 1) =
        (List.finRange m).map (fun j => ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ++ [⟨m, Nat.lt_succ_self m⟩] := by
      have hlen : ∀ n, List.finRange (n + 1) =
          (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
        intro n; exact List.finRange_succ_last
      exact hlen m
    rw [hfr, List.foldl_append, List.foldl_map]
    change Cyclo8Ring.add
      ((List.finRange m).foldl (fun acc j => Cyclo8Ring.add acc (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) Cyclo8Ring.zero)
      (f ⟨m, Nat.lt_succ_self m⟩) =
      Cyclo8Ring.add (sumR m (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) (f ⟨m, Nat.lt_succ_self m⟩)
    rw [ih]

/-! ### Theorem 1: `χ(|T⟩^{⊗5}) ≥ 6` -/

/-- **Main Lower Bound for `|T⟩^{⊗5}`:**
    NO `k`-term (`k ≤ 5`) stabilizer decomposition of `|T⟩^{⊗5}` exists over ANY `Cyclo8Ring R`! -/
theorem stabilizerRankT5_ge_6 {R : Type} [Cyclo8Ring R] {k : Nat} (hk : k ≤ 5) :
    ¬HasStabDecomp 5 k (tState (R := R) 5) := by
  rintro ⟨sv, c, hstab, hfold⟩
  have hdecomp : ∀ x : Fin 32,
      sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (sv j x))) = tState 5 x := by
    intro x; rw [← foldl_finRange_eq_sumR]; exact hfold x
  have hdecompEO : ∀ x : Fin 32,
      sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (sv j x))) =
      Cyclo8Ring.add (Cyclo8Ring.ofZi (tState5E x)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (tState5O x))) := by
    intro x; rw [hdecomp x, tState5_eq_EO x]
  -- Every ray `sv j` has ZERO forbidden 5-qubit Paulis (`Forbidden9`), hence lies in the 224 surviving rays!
  have hmem : ∀ j : Fin k, ∃ (q : Fin 4) (idx : Fin 224), ∀ x : Fin 32, sv j x = Zi.powI q.val * ray224Zi idx x := by
    intro j
    apply surviving_ray5_mem_224 (sv j) (hstab j)
    intro a b s ha hb hs hforb heig
    exact no_forbidden_pauli_in_T5_decomp hk sv c hstab hdecompEO j a b s ha hb hs hforb heig
  -- Constructively extract `(q, idx)` for all `j : Fin k` without `Classical.choice`!
  have hextract : ∀ (m : Nat) (hm : m ≤ k),
      ∃ (q : Fin m → Fin 4) (idx : Fin m → Fin 224),
        ∀ j x, sv ⟨j.val, by omega⟩ x = Zi.powI (q j).val * ray224Zi (idx j) x := by
    intro m; induction m with
    | zero => intro _; exact ⟨Fin.elim0, Fin.elim0, fun j => Fin.elim0 j⟩
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨q, idx, hprev⟩
      rcases hmem ⟨r, by omega⟩ with ⟨qr, idxr, hr_eq⟩
      refine ⟨fun j => if h : j.val < r then q ⟨j.val, h⟩ else qr,
              fun j => if h : j.val < r then idx ⟨j.val, h⟩ else idxr, ?_⟩
      intro j x
      cases Decidable.em (j.val < r) with
      | inl h => simp only [h, ↓reduceDIte]; exact hprev ⟨j.val, h⟩ x
      | inr h =>
        simp only [h, ↓reduceDIte]
        have hj : (⟨j.val, by omega⟩ : Fin k) = ⟨r, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
        rw [hj]; exact hr_eq x
  rcases hextract k (Nat.le_refl k) with ⟨q, idx, hidx_eq⟩
  let c' : Fin k → R := fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (Zi.powI (q j).val))
  apply no_T5_decomp_in_224 hk idx c'
  intro x
  rw [← hdecomp x]
  apply sumR_congr; intro j
  dsimp only [c']
  rw [hidx_eq j x, Cyclo8Ring.ofZi_mul, Cyclo8Ring.mul_assoc]

/-! ### `⟨0|_6` Slice Lifting (`6 → 5` Qubits) & Theorem 2: `χ(|T⟩^{⊗6}) ≥ 6` -/

def embed5to6_0 (x : Fin 32) : Fin 64 := ⟨x.val, by have := x.isLt; omega⟩

private theorem popcnt6_embed (x : Fin 32) : popcnt 6 (embed5to6_0 x).val = popcnt 5 x.val := by
  have h : ∀ y : Fin 32, popcnt 6 y.val = popcnt 5 y.val := by decide
  exact h x

private theorem tState6_embed (x : Fin 32) {R : Type} [Cyclo8Ring R] :
    tState (R := R) 6 (embed5to6_0 x) = tState (R := R) 5 x := by
  unfold tState tEven tOdd
  rw [popcnt6_embed x]

private theorem slice6_0_is_stab5_or_zero {v : Fin 64 → Zi} (hv : IsStabilizerState 6 v) :
    IsStabilizerState 5 (fun x => v (embed5to6_0 x)) ∨ (∀ x : Fin 32, v (embed5to6_0 x) = 0) := by
  rcases hv with ⟨supp, θ, _, haff, hd2, hd3, hval⟩
  cases hfind : (List.finRange 32).find? (fun x => supp (embed5to6_0 x)) with
  | some x0 =>
    left
    have hx0 : supp (embed5to6_0 x0) = true := List.find?_some (p := fun x => supp (embed5to6_0 x)) hfind
    refine ⟨fun x => supp (embed5to6_0 x), fun x => θ (embed5to6_0 x), ⟨x0, hx0⟩, ?_, ?_, ?_, ?_⟩
    · intro a b c ha hb hc; exact haff (embed5to6_0 a) (embed5to6_0 b) (embed5to6_0 c) ha hb hc
    · intro o a b ho ha hb; exact hd2 (embed5to6_0 o) (embed5to6_0 a) (embed5to6_0 b) ho ha hb
    · intro o a b c ho ha hb hc; exact hd3 (embed5to6_0 o) (embed5to6_0 a) (embed5to6_0 b) (embed5to6_0 c) ho ha hb hc
    · intro x; exact hval (embed5to6_0 x)
  | none =>
    right; intro x
    have hfalse : supp (embed5to6_0 x) = false := by
      have hn := List.find?_eq_none.mp hfind x (List.mem_finRange x)
      cases hs : supp (embed5to6_0 x) with | false => rfl | true => exact False.elim (hn hs)
    rw [hval (embed5to6_0 x), hfalse]; rfl

private def basisZero5 : Fin 32 → Zi := fun x => if x.val == 0 then 1 else 0

private theorem basisZero5_isStab : IsStabilizerState 5 basisZero5 := by
  refine ⟨fun x => x.val == 0, fun _ => ⟨0, by decide⟩, ⟨⟨0, by decide⟩, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro a b c ha hb hc
    have ha0 := Nat.eq_of_beq_eq_true ha; have hb0 := Nat.eq_of_beq_eq_true hb; have hc0 := Nat.eq_of_beq_eq_true hc
    change ((a.val ^^^ b.val ^^^ c.val) == 0) = true; rw [ha0, hb0, hc0]; rfl
  · intro _ _ _ _ _ _; rfl
  · intro _ _ _ _ _ _ _ _; rfl
  · intro x; unfold basisZero5; cases h : (x.val == 0) <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> decide

/-- **Main Lower Bound for `|T⟩^{⊗6}`:**
    NO `k`-term (`k ≤ 5`) stabilizer decomposition of `|T⟩^{⊗6}` exists over ANY `Cyclo8Ring R`! -/
theorem stabilizerRankT6_ge_6 {R : Type} [Cyclo8Ring R] {k : Nat} (hk : k ≤ 5) :
    ¬HasStabDecomp 6 k (tState (R := R) 6) := by
  rintro ⟨sv, c, hstab, hfold⟩
  have hfix : ∀ (m : Nat) (hm : m ≤ k),
      ∃ (sv5 : Fin m → Fin 32 → Zi) (c5 : Fin m → R),
        (∀ j, IsStabilizerState 5 (sv5 j)) ∧
        ∀ j x, Cyclo8Ring.mul (c5 j) (Cyclo8Ring.ofZi (sv5 j x)) =
               Cyclo8Ring.mul (c ⟨j.val, by omega⟩) (Cyclo8Ring.ofZi (sv ⟨j.val, by omega⟩ (embed5to6_0 x))) := by
    intro m; induction m with
    | zero => intro _; exact ⟨Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨sv5, c5, hst, heq⟩
      have hsl := slice6_0_is_stab5_or_zero (hstab ⟨r, by omega⟩)
      rcases hsl with hst_r | hz_r
      · refine ⟨fun j => if h : j.val < r then sv5 ⟨j.val, h⟩ else fun x => sv ⟨r, by omega⟩ (embed5to6_0 x),
                fun j => if h : j.val < r then c5 ⟨j.val, h⟩ else c ⟨r, by omega⟩, ?_, ?_⟩
        · intro j; cases Decidable.em (j.val < r) with
          | inl h => simp only [h, ↓reduceDIte]; exact hst ⟨j.val, h⟩
          | inr h => simp only [h, ↓reduceDIte]; exact hst_r
        · intro j x; cases Decidable.em (j.val < r) with
          | inl h => simp only [h, ↓reduceDIte]; exact heq ⟨j.val, h⟩ x
          | inr h =>
            simp only [h, ↓reduceDIte]
            have hj : (⟨j.val, by omega⟩ : Fin k) = ⟨r, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
            rw [hj]
      · refine ⟨fun j => if h : j.val < r then sv5 ⟨j.val, h⟩ else basisZero5,
                fun j => if h : j.val < r then c5 ⟨j.val, h⟩ else Cyclo8Ring.zero, ?_, ?_⟩
        · intro j; cases Decidable.em (j.val < r) with
          | inl h => simp only [h, ↓reduceDIte]; exact hst ⟨j.val, h⟩
          | inr h => simp only [h, ↓reduceDIte]; exact basisZero5_isStab
        · intro j x; cases Decidable.em (j.val < r) with
          | inl h => simp only [h, ↓reduceDIte]; exact heq ⟨j.val, h⟩ x
          | inr h =>
            simp only [h, ↓reduceDIte]
            have hj : (⟨j.val, by omega⟩ : Fin k) = ⟨r, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
            rw [hj, hz_r x, Cyclo8Ring.ofZi_zero, Cyclo8Ring.mul_zero, Cyclo8Ring.zero_mul]
  rcases hfix k (Nat.le_refl k) with ⟨sv5, c5, hst5, heq5⟩
  apply stabilizerRankT5_ge_6 (R := R) hk
  refine ⟨sv5, c5, hst5, fun x => ?_⟩
  rw [foldl_finRange_eq_sumR]
  have hsum : sumR k (fun j => Cyclo8Ring.mul (c5 j) (Cyclo8Ring.ofZi (sv5 j x))) =
      sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (sv j (embed5to6_0 x)))) :=
    sumR_congr (fun j => heq5 j x)
  rw [hsum, ← foldl_finRange_eq_sumR, hfold (embed5to6_0 x), tState6_embed x]

/-! ### Constructive 6-Term Magic-Cat Upper Bounds: `χ(|T⟩^{⊗6}) ≤ 6` & `χ(|T⟩^{⊗5}) ≤ 6` -/

def cat6_e1 (x : Fin 64) : Zi :=
  if x.val == 0 then 1 else if x.val == 63 then -Zi.I else 0

def cat6_e2 (x : Fin 64) : Zi :=
  if popcnt 6 x.val % 2 == 0 then 1 else 0

def cat6_e3 (x : Fin 64) : Zi :=
  if popcnt 6 x.val % 2 == 0 then (if (popcnt 6 x.val / 2) % 2 == 0 then 1 else -1) else 0

def applyB0_6 (v : Fin 64 → Zi) (x : Fin 64) : Zi :=
  let y : Fin 64 := ⟨x.val ^^^ 1, Nat.xor_lt_two_pow (n := 6) x.isLt (by decide)⟩
  if x.val % 2 == 1 then v y else (-Zi.I) * v y

def cat6_f1 : Fin 64 → Zi := applyB0_6 cat6_e1
def cat6_f2 : Fin 64 → Zi := applyB0_6 cat6_e2
def cat6_f3 : Fin 64 → Zi := applyB0_6 cat6_e3

private theorem popcnt6_xor_parity (a b : Fin 64) :
    popcnt 6 (a.val ^^^ b.val) % 2 = (popcnt 6 a.val + popcnt 6 b.val) % 2 :=
  popcnt_xor_mod2 6 a.val b.val

private theorem popcnt6_quad_xor (a b : Fin 64) (ha : popcnt 6 a.val % 2 = 0) (hb : popcnt 6 b.val % 2 = 0) :
    (popcnt 6 (a.val ^^^ b.val) / 2) % 2 =
    (popcnt 6 a.val / 2 + popcnt 6 b.val / 2 + popcnt 6 (a.val &&& b.val)) % 2 := by
  have h : ∀ u v : Fin 64,
      popcnt 6 u.val % 2 = 0 → popcnt 6 v.val % 2 = 0 →
      (popcnt 6 (u.val ^^^ v.val) / 2) % 2 =
      (popcnt 6 u.val / 2 + popcnt 6 v.val / 2 + popcnt 6 (u.val &&& v.val)) % 2 := by decide
  exact h a b ha hb

private theorem cat6_e1_isStab : IsStabilizerState 6 cat6_e1 := by
  refine ⟨fun x => x.val == 0 || x.val == 63,
          fun x => if x.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩,
          ⟨⟨0, by decide⟩, by decide⟩, ?_, ?_, ?_, ?_⟩
  · intro a b c ha hb hc
    have hmem : ∀ u : Fin 64, (u.val == 0 || u.val == 63) = true → u = ⟨0, by decide⟩ ∨ u = ⟨63, by decide⟩ := by decide
    rcases hmem a ha with rfl | rfl <;> rcases hmem b hb with rfl | rfl <;> rcases hmem c hc with rfl | rfl <;> decide
  · intro o a b ho ha hb
    have hmem : ∀ u : Fin 64, (u.val == 0 || u.val == 63) = true → u = ⟨0, by decide⟩ ∨ u = ⟨63, by decide⟩ := by decide
    rcases hmem o ho with rfl | rfl <;> rcases hmem a ha with rfl | rfl <;> rcases hmem b hb with rfl | rfl <;> decide
  · intro o a b c ho ha hb hc
    have hmem : ∀ u : Fin 64, (u.val == 0 || u.val == 63) = true → u = ⟨0, by decide⟩ ∨ u = ⟨63, by decide⟩ := by decide
    rcases hmem o ho with rfl | rfl <;> rcases hmem a ha with rfl | rfl <;>
      rcases hmem b hb with rfl | rfl <;> rcases hmem c hc with rfl | rfl <;> decide
  · intro x; revert x; decide

private theorem cat6_e2_isStab : IsStabilizerState 6 cat6_e2 := by
  refine ⟨fun x => popcnt 6 x.val % 2 == 0, fun _ => ⟨0, by decide⟩, ⟨⟨0, by decide⟩, by decide⟩, ?_, ?_, ?_, ?_⟩
  · intro a b c ha hb hc
    have ha' := Nat.eq_of_beq_eq_true ha; have hb' := Nat.eq_of_beq_eq_true hb; have hc' := Nat.eq_of_beq_eq_true hc
    have h1 := popcnt_xor_mod2 6 (a.val ^^^ b.val) c.val; have h2 := popcnt_xor_mod2 6 a.val b.val
    have h3 : popcnt 6 (a.val ^^^ b.val ^^^ c.val) % 2 = 0 := by omega
    change (popcnt 6 (a.val ^^^ b.val ^^^ c.val) % 2 == 0) = true; rw [h3]; rfl
  · intro _ _ _ _ _ _; rfl
  · intro _ _ _ _ _ _ _ _; rfl
  · intro x; rfl

private theorem cat6_e3_isStab : IsStabilizerState 6 cat6_e3 := by
  let θ : Fin 64 → Fin 4 := fun x => ⟨2 * ((popcnt 6 x.val / 2) % 2), by omega⟩
  refine ⟨fun x => popcnt 6 x.val % 2 == 0, θ, ⟨⟨0, by decide⟩, by decide⟩, ?_, ?_, ?_, ?_⟩
  · intro a b c ha hb hc
    have ha' := Nat.eq_of_beq_eq_true ha; have hb' := Nat.eq_of_beq_eq_true hb; have hc' := Nat.eq_of_beq_eq_true hc
    have h1 := popcnt_xor_mod2 6 (a.val ^^^ b.val) c.val; have h2 := popcnt_xor_mod2 6 a.val b.val
    have h3 : popcnt 6 (a.val ^^^ b.val ^^^ c.val) % 2 = 0 := by omega
    change (popcnt 6 (a.val ^^^ b.val ^^^ c.val) % 2 == 0) = true; rw [h3]; rfl
  · intro _ _ _ _ _ _; dsimp only [θ]; omega
  · intro o a b c ho ha hb hc
    have ho' := Nat.eq_of_beq_eq_true ho; have ha' := Nat.eq_of_beq_eq_true ha
    have hb' := Nat.eq_of_beq_eq_true hb; have hc' := Nat.eq_of_beq_eq_true hc
    -- Since `θ` only takes values in `{0, 2}`, `θ(x) = 2 * q(x)` where `q(x) = (popcnt 6 x / 2) % 2`!
    -- Moreover `q(u ^^^ v) ≡ q(u) + q(v) + popcnt 6 (u &&& v) (mod 2)` on even-weight vectors!
    have hq_tri : ∀ u v w : Fin 64, popcnt 6 u.val % 2 = 0 → popcnt 6 v.val % 2 = 0 → popcnt 6 w.val % 2 = 0 →
        (popcnt 6 (u.val ^^^ v.val ^^^ w.val) / 2) % 2 =
        (popcnt 6 u.val / 2 + popcnt 6 v.val / 2 + popcnt 6 w.val / 2 +
         popcnt 6 (u.val &&& v.val) + popcnt 6 (u.val &&& w.val) + popcnt 6 (v.val &&& w.val)) % 2 := by
      intro u v w hu hv hw
      have huv_ev : popcnt 6 (u.val ^^^ v.val) % 2 = 0 := by rw [popcnt_xor_mod2]; omega
      let uv : Fin 64 := ⟨u.val ^^^ v.val, Nat.xor_lt_two_pow (n := 6) u.isLt v.isLt⟩
      have h1 := popcnt6_quad_xor uv w huv_ev hw
      have h2 := popcnt6_quad_xor u v hu hv
      have h3 : popcnt 6 ((u.val ^^^ v.val) &&& w.val) % 2 =
          (popcnt 6 (u.val &&& w.val) + popcnt 6 (v.val &&& w.val)) % 2 := by
        rw [Nat.and_comm _ w.val, and_xor_distrib, popcnt_xor_mod2, Nat.and_comm w.val, Nat.and_comm w.val]
      dsimp only [uv] at h1; omega
    dsimp only [θ]
    rw [hq_tri a b c ha' hb' hc', hq_tri o a b ho' ha' hb', hq_tri o a c ho' ha' hc', hq_tri o b c ho' hb' hc']
    omega
  · intro x; revert x; decide

private theorem applyB0_6_isStab {v : Fin 64 → Zi} (hv : IsStabilizerState 6 v) :
    IsStabilizerState 6 (applyB0_6 v) := by
  rcases hv with ⟨supp, θ, ⟨x0, hx0⟩, haff, hd2, hd3, hval⟩
  let flip1 : Fin 64 → Fin 64 := fun x => ⟨x.val ^^^ 1, Nat.xor_lt_two_pow (n := 6) x.isLt (by decide)⟩
  have hinv : ∀ x : Fin 64, flip1 (flip1 x) = x := fun x => by
    apply Fin.ext; dsimp only [flip1]; apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_xor]; cases x.val.testBit k <;> cases (1 : Nat).testBit k <;> rfl
  have haff_f : ∀ a b c : Fin 64,
      flip1 ⟨a.val ^^^ b.val ^^^ c.val, Nat.xor_lt_two_pow (n := 6) (Nat.xor_lt_two_pow (n := 6) a.isLt b.isLt) c.isLt⟩ =
      ⟨(flip1 a).val ^^^ (flip1 b).val ^^^ (flip1 c).val,
       Nat.xor_lt_two_pow (n := 6) (Nat.xor_lt_two_pow (n := 6) (flip1 a).isLt (flip1 b).isLt) (flip1 c).isLt⟩ := by
    intro a b c; apply Fin.ext; dsimp only [flip1]; apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_xor]
    cases a.val.testBit k <;> cases b.val.testBit k <;> cases c.val.testBit k <;> cases (1 : Nat).testBit k <;> rfl
  let ph : Fin 64 → Nat := fun x => if x.val % 2 == 1 then 0 else 3
  let θ' : Fin 64 → Fin 4 := fun x => ⟨((θ (flip1 x)).val + ph x) % 4, Nat.mod_lt _ (by decide)⟩
  have hmod2_xor : ∀ u v : Nat, (u ^^^ v) % 2 = (u % 2) ^^^ (v % 2) := fun u v => by
    have h1 : ∀ z, z % 2 = if z.testBit 0 then 1 else 0 := fun z => by
      rw [Nat.testBit_zero]; have : z % 2 = 0 ∨ z % 2 = 1 := by omega
      rcases this with h | h <;> rw [h] <;> decide
    rw [h1, h1, h1, Nat.testBit_xor]; cases u.testBit 0 <;> cases v.testBit 0 <;> decide
  have hph2 : ∀ u v w : Fin 2,
      ((if ((u.val ^^^ v.val) ^^^ w.val) == 1 then 0 else 3) + (if u.val == 1 then 0 else 3) +
       3 * (if v.val == 1 then 0 else 3) + 3 * (if w.val == 1 then 0 else 3)) % 2 = 0 := by decide
  have hph3 : ∀ u a b c : Fin 2,
      ((if ((a.val ^^^ b.val) ^^^ c.val) == 1 then 0 else 3) +
       (if a.val == 1 then 0 else 3) + (if b.val == 1 then 0 else 3) + (if c.val == 1 then 0 else 3)) % 4 =
      ((if ((u.val ^^^ a.val) ^^^ b.val) == 1 then 0 else 3) +
       (if ((u.val ^^^ a.val) ^^^ c.val) == 1 then 0 else 3) +
       (if ((u.val ^^^ b.val) ^^^ c.val) == 1 then 0 else 3) +
       (if u.val == 1 then 0 else 3)) % 4 := by decide
  refine ⟨fun x => supp (flip1 x), θ', ⟨flip1 x0, by dsimp only; rw [hinv]; exact hx0⟩, ?_, ?_, ?_, ?_⟩
  · intro a b c ha hb hc; dsimp only at ha hb hc ⊢; rw [haff_f]; exact haff _ _ _ ha hb hc
  · intro o a b ho ha hb
    have h1 := hd2 (flip1 o) (flip1 a) (flip1 b) ho ha hb
    have h2 := hph2 ⟨o.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨b.val % 2, Nat.mod_lt _ (by decide)⟩
    dsimp only [θ', ph] at h2 ⊢
    rw [haff_f o a b, hmod2_xor, hmod2_xor]
    dsimp only at h1 ⊢; omega
  · intro o a b c ho ha hb hc
    have h1 := hd3 (flip1 o) (flip1 a) (flip1 b) (flip1 c) ho ha hb hc
    have h2 := hph3 ⟨o.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩
                    ⟨b.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩
    dsimp only [θ', ph] at h2 ⊢
    rw [haff_f a b c, haff_f o a b, haff_f o a c, haff_f o b c]
    simp only [hmod2_xor]
    dsimp only at h1 ⊢; omega
  · intro x; unfold applyB0_6; dsimp only [θ', ph, flip1]
    let y : Fin 64 := ⟨x.val ^^^ 1, Nat.xor_lt_two_pow (n := 6) x.isLt (by decide)⟩
    have hvy : v y = if supp y = true then Zi.powI (θ y).val else 0 := hval y
    change (if (x.val % 2 == 1) = true then v y else -Zi.I * v y) =
           if supp y = true then Zi.powI (((θ y).val + if (x.val % 2 == 1) = true then 0 else 3) % 4) else 0
    rw [hvy]
    have hsy : supp y = false ∨ supp y = true := by cases supp y <;> simp
    have hpar_or : (x.val % 2 == 1) = true ∨ (x.val % 2 == 1) = false := by cases (x.val % 2 == 1) <;> simp
    rcases hsy with hs | hs
    · rw [hs]; simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hpar_or with hp | hp
      · rw [hp]; simp only [↓reduceIte]
      · rw [hp]; simp only [Bool.false_eq_true, ↓reduceIte]; exact Zi.mul_zero (-Zi.I)
    · rw [hs]; simp only [↓reduceIte]
      rcases hpar_or with hp | hp
      · rw [hp]; simp only [↓reduceIte, Nat.add_zero]
        unfold Zi.powI; rw [Nat.mod_mod]
      · rw [hp]; simp only [Bool.false_eq_true, ↓reduceIte]
        have h3 : ∀ q : Fin 4, (-Zi.I) * Zi.powI q.val = Zi.powI ((q.val + 3) % 4) := by decide
        exact h3 (θ y)

private theorem cat6_E6_id : ∀ x : Fin 64,
    (⟨4, 0⟩ : Zi) * cat6_e1 x + ⟨-1, 1⟩ * cat6_e2 x + ⟨-1, -1⟩ * cat6_e3 x = ⟨2, 0⟩ * tEven 6 x := by
  decide

private theorem cat6_O6_id : ∀ x : Fin 64,
    (⟨4, 0⟩ : Zi) * cat6_f1 x + ⟨-1, 1⟩ * cat6_f2 x + ⟨-1, -1⟩ * cat6_f3 x = ⟨2, 0⟩ * tOdd 6 x := by
  decide

/-- **Constructive 6-Term Upper Bound for `|T⟩^{⊗6}`:**
    `χ(|T⟩^{⊗6}) ≤ 6` over EVERY `Cyclo8Ring R` with `2` invertible (in particular `ℂ` and `ℚ(ζ_8)`). -/
theorem stabilizerRankT6_le_6 {R : Type} [Cyclo8Ring R]
    (inv2 : R) (hinv2 : Cyclo8Ring.mul inv2 (Cyclo8Ring.ofZi ⟨2, 0⟩) = Cyclo8Ring.one) :
    HasStabDecomp 6 6 (tState (R := R) 6) := by
  let a1 : R := Cyclo8Ring.mul inv2 (Cyclo8Ring.ofZi ⟨4, 0⟩)
  let a2 : R := Cyclo8Ring.mul inv2 (Cyclo8Ring.ofZi ⟨-1, 1⟩)
  let a3 : R := Cyclo8Ring.mul inv2 (Cyclo8Ring.ofZi ⟨-1, -1⟩)
  let sv : Fin 6 → Fin 64 → Zi := fun j =>
    match j.val with
    | 0 => cat6_e1 | 1 => cat6_e2 | 2 => cat6_e3
    | 3 => cat6_f1 | 4 => cat6_f2 | _ => cat6_f3
  let c : Fin 6 → R := fun j =>
    match j.val with
    | 0 => a1 | 1 => a2 | 2 => a3
    | 3 => Cyclo8Ring.mul Cyclo8Ring.ζ8 a1 | 4 => Cyclo8Ring.mul Cyclo8Ring.ζ8 a2 | _ => Cyclo8Ring.mul Cyclo8Ring.ζ8 a3
  refine ⟨sv, c, ?_, ?_⟩
  · intro j; rcases j with ⟨jv, hjv⟩
    match jv, hjv with
    | 0, _ => exact cat6_e1_isStab
    | 1, _ => exact cat6_e2_isStab
    | 2, _ => exact cat6_e3_isStab
    | 3, _ => exact applyB0_6_isStab cat6_e1_isStab
    | 4, _ => exact applyB0_6_isStab cat6_e2_isStab
    | 5, _ => exact applyB0_6_isStab cat6_e3_isStab
  · intro x
    rw [foldl_finRange_eq_sumR]
    change Cyclo8Ring.add (Cyclo8Ring.add (Cyclo8Ring.add (Cyclo8Ring.add (Cyclo8Ring.add
      (Cyclo8Ring.add Cyclo8Ring.zero (Cyclo8Ring.mul a1 (Cyclo8Ring.ofZi (cat6_e1 x))))
      (Cyclo8Ring.mul a2 (Cyclo8Ring.ofZi (cat6_e2 x))))
      (Cyclo8Ring.mul a3 (Cyclo8Ring.ofZi (cat6_e3 x))))
      (Cyclo8Ring.mul (Cyclo8Ring.mul Cyclo8Ring.ζ8 a1) (Cyclo8Ring.ofZi (cat6_f1 x))))
      (Cyclo8Ring.mul (Cyclo8Ring.mul Cyclo8Ring.ζ8 a2) (Cyclo8Ring.ofZi (cat6_f2 x))))
      (Cyclo8Ring.mul (Cyclo8Ring.mul Cyclo8Ring.ζ8 a3) (Cyclo8Ring.ofZi (cat6_f3 x))) = tState 6 x
    rw [Cyclo8Ring.zero_add]
    have hE : Cyclo8Ring.add (Cyclo8Ring.add (Cyclo8Ring.mul a1 (Cyclo8Ring.ofZi (cat6_e1 x)))
                                             (Cyclo8Ring.mul a2 (Cyclo8Ring.ofZi (cat6_e2 x))))
                             (Cyclo8Ring.mul a3 (Cyclo8Ring.ofZi (cat6_e3 x))) =
              Cyclo8Ring.ofZi (tEven 6 x) := by
      dsimp only [a1, a2, a3]
      rw [Cyclo8Ring.mul_assoc inv2, Cyclo8Ring.mul_assoc inv2, Cyclo8Ring.mul_assoc inv2,
          ← Cyclo8Ring.ofZi_mul, ← Cyclo8Ring.ofZi_mul, ← Cyclo8Ring.ofZi_mul,
          ← Cyclo8Ring.left_distrib, ← Cyclo8Ring.left_distrib,
          ← Cyclo8Ring.ofZi_add, ← Cyclo8Ring.ofZi_add,
          cat6_E6_id x, Cyclo8Ring.ofZi_mul, ← Cyclo8Ring.mul_assoc, hinv2, Cyclo8Ring.one_mul]
    have hO : Cyclo8Ring.add (Cyclo8Ring.add (Cyclo8Ring.mul (Cyclo8Ring.mul Cyclo8Ring.ζ8 a1) (Cyclo8Ring.ofZi (cat6_f1 x)))
                                             (Cyclo8Ring.mul (Cyclo8Ring.mul Cyclo8Ring.ζ8 a2) (Cyclo8Ring.ofZi (cat6_f2 x))))
                             (Cyclo8Ring.mul (Cyclo8Ring.mul Cyclo8Ring.ζ8 a3) (Cyclo8Ring.ofZi (cat6_f3 x))) =
              Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (tOdd 6 x)) := by
      dsimp only [a1, a2, a3]
      rw [Cyclo8Ring.mul_assoc Cyclo8Ring.ζ8, Cyclo8Ring.mul_assoc Cyclo8Ring.ζ8, Cyclo8Ring.mul_assoc Cyclo8Ring.ζ8,
          ← Cyclo8Ring.left_distrib, ← Cyclo8Ring.left_distrib]
      congr 1
      rw [Cyclo8Ring.mul_assoc inv2, Cyclo8Ring.mul_assoc inv2, Cyclo8Ring.mul_assoc inv2,
          ← Cyclo8Ring.ofZi_mul, ← Cyclo8Ring.ofZi_mul, ← Cyclo8Ring.ofZi_mul,
          ← Cyclo8Ring.left_distrib, ← Cyclo8Ring.left_distrib,
          ← Cyclo8Ring.ofZi_add, ← Cyclo8Ring.ofZi_add,
          cat6_O6_id x, Cyclo8Ring.ofZi_mul, ← Cyclo8Ring.mul_assoc, hinv2, Cyclo8Ring.one_mul]
    unfold tState
    rw [hE, Cyclo8Ring.add_assoc (Cyclo8Ring.add (Cyclo8Ring.ofZi (tEven 6 x)) _),
        Cyclo8Ring.add_assoc (Cyclo8Ring.ofZi (tEven 6 x)),
        ← Cyclo8Ring.add_assoc (Cyclo8Ring.mul (Cyclo8Ring.mul Cyclo8Ring.ζ8 a1) _), hO]

/-- **Constructive 6-Term Upper Bound for `|T⟩^{⊗5}`:**
    `χ(|T⟩^{⊗5}) ≤ 6` obtained by slicing the 6-qubit Magic-Cat witness at `⟨0|_6`. -/
theorem stabilizerRankT5_le_6 {R : Type} [Cyclo8Ring R]
    (inv2 : R) (hinv2 : Cyclo8Ring.mul inv2 (Cyclo8Ring.ofZi ⟨2, 0⟩) = Cyclo8Ring.one) :
    HasStabDecomp 5 6 (tState (R := R) 5) := by
  rcases stabilizerRankT6_le_6 (R := R) inv2 hinv2 with ⟨sv6, c6, hst6, hfold6⟩
  have hfix : ∀ (m : Nat) (hm : m ≤ 6),
      ∃ (sv5 : Fin m → Fin 32 → Zi) (c5 : Fin m → R),
        (∀ j, IsStabilizerState 5 (sv5 j)) ∧
        ∀ j x, Cyclo8Ring.mul (c5 j) (Cyclo8Ring.ofZi (sv5 j x)) =
               Cyclo8Ring.mul (c6 ⟨j.val, by omega⟩) (Cyclo8Ring.ofZi (sv6 ⟨j.val, by omega⟩ (embed5to6_0 x))) := by
    intro m; induction m with
    | zero => intro _; exact ⟨Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨sv5, c5, hst, heq⟩
      rcases slice6_0_is_stab5_or_zero (hst6 ⟨r, by omega⟩) with hst_r | hz_r
      · refine ⟨fun j => if h : j.val < r then sv5 ⟨j.val, h⟩ else fun x => sv6 ⟨r, by omega⟩ (embed5to6_0 x),
                fun j => if h : j.val < r then c5 ⟨j.val, h⟩ else c6 ⟨r, by omega⟩, ?_, ?_⟩
        · intro j; cases Decidable.em (j.val < r) with
          | inl h => simp only [h, ↓reduceDIte]; exact hst ⟨j.val, h⟩
          | inr h => simp only [h, ↓reduceDIte]; exact hst_r
        · intro j x; cases Decidable.em (j.val < r) with
          | inl h => simp only [h, ↓reduceDIte]; exact heq ⟨j.val, h⟩ x
          | inr h =>
            simp only [h, ↓reduceDIte]
            have hj : (⟨j.val, by omega⟩ : Fin 6) = ⟨r, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
            rw [hj]
      · refine ⟨fun j => if h : j.val < r then sv5 ⟨j.val, h⟩ else basisZero5,
                fun j => if h : j.val < r then c5 ⟨j.val, h⟩ else Cyclo8Ring.zero, ?_, ?_⟩
        · intro j; cases Decidable.em (j.val < r) with
          | inl h => simp only [h, ↓reduceDIte]; exact hst ⟨j.val, h⟩
          | inr h => simp only [h, ↓reduceDIte]; exact basisZero5_isStab
        · intro j x; cases Decidable.em (j.val < r) with
          | inl h => simp only [h, ↓reduceDIte]; exact heq ⟨j.val, h⟩ x
          | inr h =>
            simp only [h, ↓reduceDIte]
            have hj : (⟨j.val, by omega⟩ : Fin 6) = ⟨r, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
            rw [hj, hz_r x, Cyclo8Ring.ofZi_zero, Cyclo8Ring.mul_zero, Cyclo8Ring.zero_mul]
  rcases hfix 6 (Nat.le_refl 6) with ⟨sv5, c5, hst5, heq5⟩
  refine ⟨sv5, c5, hst5, fun x => ?_⟩
  rw [foldl_finRange_eq_sumR]
  have hsum : sumR 6 (fun j => Cyclo8Ring.mul (c5 j) (Cyclo8Ring.ofZi (sv5 j x))) =
      sumR 6 (fun j => Cyclo8Ring.mul (c6 j) (Cyclo8Ring.ofZi (sv6 j (embed5to6_0 x)))) :=
    sumR_congr (fun j => heq5 j x)
  rw [hsum, ← foldl_finRange_eq_sumR, hfold6 (embed5to6_0 x), tState6_embed x]

/-! ### Exact Main Theorems: `χ(|T⟩^{⊗5}) = 6` and `χ(|T⟩^{⊗6}) = 6` -/

/-- **Exact Stabilizer Rank of `|T⟩^{⊗5}`:**
    Over EVERY `Cyclo8Ring R` with `2` invertible (including `ℂ` and `ℚ(ζ_8)`),
    `|T⟩^{⊗5}` admits a 6-term stabilizer decomposition and NO `≤ 5`-term stabilizer decomposition. -/
theorem stabilizerRankT5_exact {R : Type} [Cyclo8Ring R]
    (inv2 : R) (hinv2 : Cyclo8Ring.mul inv2 (Cyclo8Ring.ofZi ⟨2, 0⟩) = Cyclo8Ring.one) :
    HasStabDecomp 5 6 (tState (R := R) 5) ∧
    (∀ k : Nat, k ≤ 5 → ¬HasStabDecomp 5 k (tState (R := R) 5)) :=
  ⟨stabilizerRankT5_le_6 inv2 hinv2, fun _ hk => stabilizerRankT5_ge_6 hk⟩

/-- **Exact Stabilizer Rank of `|T⟩^{⊗6}`:**
    Over EVERY `Cyclo8Ring R` with `2` invertible (including `ℂ` and `ℚ(ζ_8)`),
    `|T⟩^{⊗6}` admits a 6-term stabilizer decomposition and NO `≤ 5`-term stabilizer decomposition. -/
theorem stabilizerRankT6_exact {R : Type} [Cyclo8Ring R]
    (inv2 : R) (hinv2 : Cyclo8Ring.mul inv2 (Cyclo8Ring.ofZi ⟨2, 0⟩) = Cyclo8Ring.one) :
    HasStabDecomp 6 6 (tState (R := R) 6) ∧
    (∀ k : Nat, k ≤ 5 → ¬HasStabDecomp 6 k (tState (R := R) 6)) :=
  ⟨stabilizerRankT6_le_6 inv2 hinv2, fun _ hk => stabilizerRankT6_ge_6 hk⟩

end Wirkung.ExactStabilizerRankT5T6.Main
