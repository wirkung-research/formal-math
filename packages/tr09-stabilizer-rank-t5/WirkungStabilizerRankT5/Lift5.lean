/-
  Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
  Pure Lean 4.36.0 Core (Init only, zero Mathlib, zero Classical.choice):
    - Soundness of the 5-qubit slice collapse (`S_4 × S_4 × 4 -> S5_192`),
      SWAR 32-coordinate quotient `toQ30Fast`, `checkAddTbl5`, and `proj5Key`.
    - Theorem 2 (`stabilizerRankT5_ge_5`): `χ(|T⟩^⊗5) ≥ 5` over any `Cyclo8Ring R`.
    - Theorem 3 (`stabilizerRankT5_le_6`): `χ(|T⟩^⊗5) ≤ 6` over any `Cyclo8Ring R` with `1/2`.
    - Theorem 4 (`stabilizerRankT6_ge_5`): `χ(|T⟩^⊗6) ≥ 5` over any `Cyclo8Ring R`.
    - Theorem 5 (`stabilizerRankT6_le_6`): `χ(|T⟩^⊗6) ≤ 6` over any `Cyclo8Ring R` with `1/2`.
-/
import WirkungStabilizerRankT5.PeelBridge
import WirkungStabilizerRankT5.Lift5Data

set_option maxHeartbeats 800000
set_option maxRecDepth 200000

namespace Wirkung.StabilizerRankT5.Lift5

open Wirkung.StabilizerRankT5
open Wirkung.StabilizerRankT5.Peel

-- ============================================================================
-- 1. 5-QUBIT AND 6-QUBIT STABILIZER STATES & MAGIC STATES |T⟩^⊗5, |T⟩^⊗6
-- ============================================================================

def xor32 (a b : Fin 32) : Fin 32 :=
  ⟨Nat.xor a.val b.val, Nat.xor_lt_two_pow (n := 5) a.isLt b.isLt⟩

def xor64 (a b : Fin 64) : Fin 64 :=
  ⟨Nat.xor a.val b.val, Nat.xor_lt_two_pow (n := 6) a.isLt b.isLt⟩

def weight5 (x : Fin 32) : Nat :=
  (x.val % 2) + ((x.val / 2) % 2) + ((x.val / 4) % 2) +
  ((x.val / 8) % 2) + ((x.val / 16) % 2)

def weight6 (x : Fin 64) : Nat :=
  (x.val % 2) + ((x.val / 2) % 2) + ((x.val / 4) % 2) +
  ((x.val / 8) % 2) + ((x.val / 16) % 2) + ((x.val / 32) % 2)

def E5 (x : Fin 32) : Zi :=
  if weight5 x % 2 == 0 then iPow (weight5 x / 2) else 0

def O5 (x : Fin 32) : Zi :=
  if weight5 x % 2 == 1 then iPow (weight5 x / 2) else 0

def E6 (x : Fin 64) : Zi :=
  if weight6 x % 2 == 0 then iPow (weight6 x / 2) else 0

def O6 (x : Fin 64) : Zi :=
  if weight6 x % 2 == 1 then iPow (weight6 x / 2) else 0

def IsStabilizerState5 (v : Fin 32 → Zi) : Prop :=
  ∃ (A : Fin 32 → Bool) (x0 : Fin 32) (θ : Fin 32 → Fin 4),
    A x0 = true ∧
    (∀ a b c : Fin 32, A a = true → A b = true → A c = true →
      A (xor32 (xor32 a b) c) = true) ∧
    (∀ x : Fin 32, v x = if A x then iPow (θ x).val else 0) ∧
    (∀ a b : Fin 32, A a = true → A b = true →
      ((θ (xor32 (xor32 x0 a) b)).val + (θ x0).val) % 2 = ((θ a).val + (θ b).val) % 2) ∧
    (∀ a b c : Fin 32, A a = true → A b = true → A c = true →
      ((θ (xor32 (xor32 a b) c)).val + (θ a).val + (θ b).val + (θ c).val) % 4 =
      ((θ (xor32 (xor32 x0 a) b)).val + (θ (xor32 (xor32 x0 a) c)).val +
       (θ (xor32 (xor32 x0 b) c)).val + (θ x0).val) % 4)

def IsStabilizerState6 (v : Fin 64 → Zi) : Prop :=
  ∃ (A : Fin 64 → Bool) (x0 : Fin 64) (θ : Fin 64 → Fin 4),
    A x0 = true ∧
    (∀ a b c : Fin 64, A a = true → A b = true → A c = true →
      A (xor64 (xor64 a b) c) = true) ∧
    (∀ x : Fin 64, v x = if A x then iPow (θ x).val else 0) ∧
    (∀ a b : Fin 64, A a = true → A b = true →
      ((θ (xor64 (xor64 x0 a) b)).val + (θ x0).val) % 2 = ((θ a).val + (θ b).val) % 2) ∧
    (∀ a b c : Fin 64, A a = true → A b = true → A c = true →
      ((θ (xor64 (xor64 a b) c)).val + (θ a).val + (θ b).val + (θ c).val) % 4 =
      ((θ (xor64 (xor64 x0 a) b)).val + (θ (xor64 (xor64 x0 a) c)).val +
       (θ (xor64 (xor64 x0 b) c)).val + (θ x0).val) % 4)

-- ============================================================================
-- 2. BASE-POINT SHIFT & COMPUTATIONAL-BASIS SLICES
-- ============================================================================

private theorem base_shift_mod2 {s1 u1 a b p y : Nat}
    (h1 : (u1 + y) % 2 = (p + a) % 2)
    (h2 : (s1 + y) % 2 = (u1 + b) % 2) :
    (s1 + p) % 2 = (a + b) % 2 := by omega

private theorem base_shift_mod4 {s0 s1 s2 s3 u1 u2 u3 v1 v2 v3 a b c p y : Nat}
    (hT1 : (s1 + p + a + b) % 4 = (u1 + u2 + v1 + y) % 4)
    (hT2 : (s2 + p + a + c) % 4 = (u1 + u3 + v2 + y) % 4)
    (hT3 : (s3 + p + b + c) % 4 = (u2 + u3 + v3 + y) % 4)
    (hT4 : (s0 + a + b + c) % 4 = (v1 + v2 + v3 + y) % 4)
    (hD1 : (u1 + y) % 2 = (p + a) % 2)
    (hD2 : (u2 + y) % 2 = (p + b) % 2)
    (hD3 : (u3 + y) % 2 = (p + c) % 2) :
    (s0 + a + b + c) % 4 = (s1 + s2 + s3 + p) % 4 := by omega

private theorem testBit_land (a b k : Nat) : (Nat.land a b).testBit k = (a.testBit k && b.testBit k) := Nat.testBit_and a b k
private theorem testBit_lor (a b k : Nat) : (Nat.lor a b).testBit k = (a.testBit k || b.testBit k) := Nat.testBit_or a b k
private theorem testBit_xor' (a b k : Nat) : (Nat.xor a b).testBit k = xor (a.testBit k) (b.testBit k) := Nat.testBit_xor a b k
private theorem testBit_shr (a s k : Nat) : (Nat.shiftRight a s).testBit k = a.testBit (s + k) := Nat.testBit_shiftRight a
private theorem testBit_shl (a s k : Nat) : (Nat.shiftLeft a s).testBit k = (decide (k ≥ s) && a.testBit (k - s)) := Nat.testBit_shiftLeft a
private theorem lor_zero' (a : Nat) : Nat.lor a 0 = a := Nat.or_zero a
private theorem zero_lor' (a : Nat) : Nat.lor 0 a = a := Nat.zero_or a
private theorem land_zero' (a : Nat) : Nat.land a 0 = 0 := Nat.and_zero a
private theorem zi_add_re5 (a b : Zi) : (a + b).re = a.re + b.re := rfl
private theorem zi_add_im5 (a b : Zi) : (a + b).im = a.im + b.im := rfl
private theorem zi_sub_re5 (a b : Zi) : (a - b).re = a.re - b.re := rfl
private theorem zi_sub_im5 (a b : Zi) : (a - b).im = a.im - b.im := rfl
private theorem zi_ext5 {a b : Zi} (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by cases a; cases b; congr
private theorem zi_sub_zero5 (a : Zi) : a - 0 = a := zi_ext5 (by cases a; change _ - 0 = _; omega) (by cases a; change _ - 0 = _; omega)
private theorem iPow_ne_zero5 (q : Nat) : iPow q ≠ 0 := by
  have h : ∀ r : Fin 4, iPow r.val ≠ 0 := by decide
  have hm : iPow q = iPow (q % 4) := by dsimp only [iPow]; rw [Nat.mod_mod]
  rw [hm]; exact h ⟨q % 4, Nat.mod_lt _ (by decide)⟩
private def ones5 : Nat := 0x1111111111111111
private theorem nibFast_lt16 (w x : Nat) : nibFast w x < 16 := by
  dsimp only [nibFast]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem lt64_of_nib15 {z k : Nat} (hz : z < 2 ^ 64) (h15 : nibFast z 15 < k) :
    z < k * 16 ^ 15 := by
  rw [nibFast_eq] at h15
  have h16 : (16 ^ 15 : Nat) * 16 = 2 ^ 64 := by decide
  have hdiv : z / 16 ^ 15 < k := by omega
  have h1 : (z / 16 ^ 15) * 16 ^ 15 + z % 16 ^ 15 = z := by rw [Nat.mul_comm]; exact Nat.div_add_mod z _
  have h2 : z % 16 ^ 15 < 16 ^ 15 := Nat.mod_lt z (by decide)
  have h3 : (z / 16 ^ 15 + 1) * 16 ^ 15 ≤ k * 16 ^ 15 := Nat.mul_le_mul_right _ hdiv
  rw [Nat.add_mul, Nat.one_mul] at h3; omega

private theorem add_mod5_word {a b : Nat} (ha : ValidF5Word a) (hb : ValidF5Word b) :
    ValidF5Word (mod5Fast (Nat.add a b)) ∧
    ∀ x < 16, nibFast (mod5Fast (Nat.add a b)) x = (nibFast a x + nibFast b x) % 5 := by
  have hnc : ∀ x, nibFast a x + nibFast b x < 16 := fun x => by
    rcases Decidable.em (x < 16) with hx | hx
    · have := ha.2 x hx; have := hb.2 x hx; omega
    · rw [nibFast_ge16 ha.1 (by omega), nibFast_ge16 hb.1 (by omega)]; decide
  have hadd := nibFast_add_nocarry hnc
  have h64 : Nat.add a b < 2 ^ 64 := by
    have hta := lt64_of_nib15 ha.1 (ha.2 15 (by decide))
    have htb := lt64_of_nib15 hb.1 (hb.2 15 (by decide))
    have hbig : 5 * 16 ^ 15 + 5 * 16 ^ 15 ≤ 2 ^ 64 := by decide
    change a + b < 2 ^ 64; omega
  have hlt10 : ∀ x < 16, nibFast (Nat.add a b) x < 10 := fun x hx => by
    change nibFast (a + b) x < 10; rw [hadd x]; have := ha.2 x hx; have := hb.2 x hx; omega
  obtain ⟨hm64, hmn⟩ := nibFast_mod5Fast h64 hlt10
  refine ⟨⟨hm64, fun x hx => by rw [hmn x hx]; exact Nat.mod_lt _ (by decide)⟩, fun x hx => ?_⟩
  rw [hmn x hx]; change nibFast (a + b) x % 5 = _; rw [hadd x]

private theorem dbl_mod5_word {a : Nat} (ha : ValidF5Word a) :
    ValidF5Word (mod5Fast (Nat.mul 2 a)) ∧
    ∀ x < 16, nibFast (mod5Fast (Nat.mul 2 a)) x = (2 * nibFast a x) % 5 := by
  have hmul := nibFast_mul_small (c := 2) (a := a) (fun x => by
    rcases Decidable.em (x < 16) with hx | hx
    · have := ha.2 x hx; omega
    · rw [nibFast_ge16 ha.1 (by omega)]; decide)
  have h64 : Nat.mul 2 a < 2 ^ 64 := by
    have hta := lt64_of_nib15 ha.1 (ha.2 15 (by decide))
    have hbig : 2 * (5 * 16 ^ 15) ≤ 2 ^ 64 := by decide
    change 2 * a < 2 ^ 64; omega
  have hlt10 : ∀ x < 16, nibFast (Nat.mul 2 a) x < 10 := fun x hx => by
    change nibFast (2 * a) x < 10; rw [hmul x]; have := ha.2 x hx; omega
  obtain ⟨hm64, hmn⟩ := nibFast_mod5Fast h64 hlt10
  refine ⟨⟨hm64, fun x hx => by rw [hmn x hx]; exact Nat.mod_lt _ (by decide)⟩, fun x hx => ?_⟩
  rw [hmn x hx]; change nibFast (2 * a) x % 5 = _; rw [hmul x]

private theorem xor32_cancel (y0 y1 a b : Fin 32) :
    xor32 (xor32 y0 (xor32 (xor32 y0 y1) a)) b = xor32 (xor32 y1 a) b := by
  apply Fin.ext; dsimp only [xor32]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [testBit_xor']
  cases y0.val.testBit k <;> cases y1.val.testBit k <;>
  cases a.val.testBit k <;> cases b.val.testBit k <;> rfl

private theorem xor64_cancel (y0 y1 a b : Fin 64) :
    xor64 (xor64 y0 (xor64 (xor64 y0 y1) a)) b = xor64 (xor64 y1 a) b := by
  apply Fin.ext; dsimp only [xor64]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [testBit_xor']
  cases y0.val.testBit k <;> cases y1.val.testBit k <;>
  cases a.val.testBit k <;> cases b.val.testBit k <;> rfl

def embed4to5Val (q b x : Nat) : Nat :=
  let lo := x % (2 ^ q)
  let hi := x / (2 ^ q)
  lo + b * (2 ^ q) + hi * (2 ^ (q + 1))

private theorem embed4to5_lt32 (q : Fin 5) (b : Bool) (x : Fin 16) :
    embed4to5Val q.val (if b then 1 else 0) x.val < 32 := by
  revert q b x; decide

def embed4to5 (q : Fin 5) (b : Bool) (x : Fin 16) : Fin 32 :=
  ⟨embed4to5Val q.val (if b then 1 else 0) x.val, embed4to5_lt32 q b x⟩

def embed5to6_0 (x : Fin 32) : Fin 64 := ⟨x.val, by omega⟩

private theorem embed4to5_testBit : ∀ (q : Fin 5) (b : Bool) (x : Fin 16) (k : Fin 5),
    (embed4to5 q b x).val.testBit k.val =
      if k.val < q.val then x.val.testBit k.val
      else if k.val == q.val then b
      else x.val.testBit (k.val - 1) := by decide

private theorem embed4to5_affine (q : Fin 5) (b : Bool) (x y z : Fin 16) :
    embed4to5 q b (xor16 (xor16 x y) z) =
    xor32 (xor32 (embed4to5 q b x) (embed4to5 q b y)) (embed4to5 q b z) := by
  apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
  rcases Decidable.em (k < 5) with hk | hk
  · dsimp only [xor32]
    rw [testBit_xor', testBit_xor',
        embed4to5_testBit q b (xor16 (xor16 x y) z) ⟨k, hk⟩,
        embed4to5_testBit q b x ⟨k, hk⟩,
        embed4to5_testBit q b y ⟨k, hk⟩,
        embed4to5_testBit q b z ⟨k, hk⟩]
    have hx : ∀ u v w : Fin 16, ∀ j, (xor16 (xor16 u v) w).val.testBit j =
        xor (xor (u.val.testBit j) (v.val.testBit j)) (w.val.testBit j) := fun u v w j => by
      dsimp only [xor16]
      have h1 : (u.val ^^^ v.val) % 16 = u.val ^^^ v.val :=
        Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 4) u.isLt v.isLt)
      have h2 : (((u.val ^^^ v.val) % 16) ^^^ w.val) % 16 = (u.val ^^^ v.val) ^^^ w.val := by
        rw [h1]; exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 4) (Nat.xor_lt_two_pow (n := 4) u.isLt v.isLt) w.isLt)
      rw [h2, Nat.testBit_xor, Nat.testBit_xor]
    split
    · exact hx x y z k
    · split
      · cases b <;> rfl
      · exact hx x y z (k - 1)
  · have hge : 5 ≤ k := by omega
    have h2 : 32 ≤ 2 ^ k := by
      have : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
      omega
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (embed4to5 q b _).isLt h2),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (xor32 _ _).isLt h2)]

private theorem E5_embed4to5_false : ∀ (q : Fin 5) (x : Fin 16), E5 (embed4to5 q false x) = E4 x := by decide
private theorem O5_embed4to5_false : ∀ (q : Fin 5) (x : Fin 16), O5 (embed4to5 q false x) = O4 x := by decide
private theorem E5_embed4to5_true : ∀ (q : Fin 5) (x : Fin 16), E5 (embed4to5 q true x) = Zi.I * O4 x := by decide
private theorem O5_embed4to5_true : ∀ (q : Fin 5) (x : Fin 16), O5 (embed4to5 q true x) = E4 x := by decide

private theorem E6_embed5to6_0 : ∀ x : Fin 32, E6 (embed5to6_0 x) = E5 x := by decide
private theorem O6_embed5to6_0 : ∀ x : Fin 32, O6 (embed5to6_0 x) = O5 x := by decide

private theorem exists_fin_dec {n : Nat} (P : Fin n → Bool) :
    (∃ x : Fin n, P x = true) ∨ (∀ x : Fin n, P x = false) := by
  suffices h : ∀ k (hk : k ≤ n), (∃ x : Fin n, x.val < k ∧ P x = true) ∨ (∀ x : Fin n, x.val < k → P x = false) by
    rcases h n (Nat.le_refl n) with ⟨x, _, hx⟩ | hall
    · exact Or.inl ⟨x, hx⟩
    · exact Or.inr (fun x => hall x x.isLt)
  intro k; induction k with
  | zero => intro _; exact Or.inr (fun x hx => False.elim (Nat.not_lt_zero _ hx))
  | succ k ih =>
    intro hk
    cases hpk : P ⟨k, hk⟩ with
    | true => exact Or.inl ⟨⟨k, hk⟩, Nat.lt_succ_self k, hpk⟩
    | false =>
      rcases ih (Nat.le_of_lt hk) with ⟨x, hxk, hx⟩ | hall
      · exact Or.inl ⟨x, Nat.lt_succ_of_lt hxk, hx⟩
      · refine Or.inr (fun x hxs => ?_)
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hxs) with
        | inl hlt => exact hall x hlt
        | inr heq =>
          have hx_eq : x = ⟨k, hk⟩ := Fin.ext heq
          rw [hx_eq]; exact hpk

theorem slice5_is_stab4_or_zero {v : Fin 32 → Zi} (hv : IsStabilizerState5 v)
    (q : Fin 5) (b : Bool) :
    IsStabilizerState4 (fun x => v (embed4to5 q b x)) ∨
    (∀ x : Fin 16, v (embed4to5 q b x) = 0) := by
  obtain ⟨A, y0, θ, hy0, haff, hval, hΔ2, hΔ3⟩ := hv
  rcases exists_fin_dec (fun x : Fin 16 => A (embed4to5 q b x)) with ⟨x0, hx0⟩ | hnone
  · left
    let y1 := embed4to5 q b x0
    refine ⟨fun x => A (embed4to5 q b x), x0, fun x => θ (embed4to5 q b x), hx0, ?_, ?_, ?_, ?_⟩
    · intro a c d ha hc hd
      dsimp only at ha hc hd ⊢
      rw [embed4to5_affine q b a c d]
      exact haff _ _ _ ha hc hd
    · intro x; exact hval (embed4to5 q b x)
    · intro a c ha hc
      dsimp only at ha hc ⊢
      rw [embed4to5_affine q b x0 a c]
      have huA : A (xor32 (xor32 y0 y1) (embed4to5 q b a)) = true := haff y0 y1 _ hy0 hx0 ha
      have h1 := hΔ2 y1 (embed4to5 q b a) hx0 ha
      have h2 := hΔ2 (xor32 (xor32 y0 y1) (embed4to5 q b a)) (embed4to5 q b c) huA hc
      rw [xor32_cancel y0 y1 (embed4to5 q b a) (embed4to5 q b c)] at h2
      exact base_shift_mod2 h1 h2
    · intro a c d ha hc hd
      dsimp only at ha hc hd ⊢
      rw [embed4to5_affine q b a c d, embed4to5_affine q b x0 a c,
          embed4to5_affine q b x0 a d, embed4to5_affine q b x0 c d]
      exact base_shift_mod4
        (hΔ3 y1 (embed4to5 q b a) (embed4to5 q b c) hx0 ha hc)
        (hΔ3 y1 (embed4to5 q b a) (embed4to5 q b d) hx0 ha hd)
        (hΔ3 y1 (embed4to5 q b c) (embed4to5 q b d) hx0 hc hd)
        (hΔ3 (embed4to5 q b a) (embed4to5 q b c) (embed4to5 q b d) ha hc hd)
        (hΔ2 y1 (embed4to5 q b a) hx0 ha)
        (hΔ2 y1 (embed4to5 q b c) hx0 hc)
        (hΔ2 y1 (embed4to5 q b d) hx0 hd)
  · right
    intro x; rw [hval (embed4to5 q b x), hnone x]; rfl

theorem slice6_0_is_stab5_or_zero {v : Fin 64 → Zi} (hv : IsStabilizerState6 v) :
    IsStabilizerState5 (fun x => v (embed5to6_0 x)) ∨
    (∀ x : Fin 32, v (embed5to6_0 x) = 0) := by
  obtain ⟨A, y0, θ, hy0, haff, hval, hΔ2, hΔ3⟩ := hv
  have hem : ∀ a b c : Fin 32,
      embed5to6_0 (xor32 (xor32 a b) c) = xor64 (xor64 (embed5to6_0 a) (embed5to6_0 b)) (embed5to6_0 c) := by
    intro a b c; apply Fin.ext; rfl
  rcases exists_fin_dec (fun x : Fin 32 => A (embed5to6_0 x)) with ⟨x0, hx0⟩ | hnone
  · left
    let y1 := embed5to6_0 x0
    refine ⟨fun x => A (embed5to6_0 x), x0, fun x => θ (embed5to6_0 x), hx0, ?_, ?_, ?_, ?_⟩
    · intro a c d ha hc hd; dsimp only at ha hc hd ⊢; rw [hem a c d]; exact haff _ _ _ ha hc hd
    · intro x; exact hval (embed5to6_0 x)
    · intro a c ha hc
      dsimp only at ha hc ⊢
      rw [hem x0 a c]
      have huA : A (xor64 (xor64 y0 y1) (embed5to6_0 a)) = true := haff y0 y1 _ hy0 hx0 ha
      have h1 := hΔ2 y1 (embed5to6_0 a) hx0 ha
      have h2 := hΔ2 (xor64 (xor64 y0 y1) (embed5to6_0 a)) (embed5to6_0 c) huA hc
      rw [xor64_cancel y0 y1 (embed5to6_0 a) (embed5to6_0 c)] at h2
      exact base_shift_mod2 h1 h2
    · intro a c d ha hc hd
      dsimp only at ha hc hd ⊢
      rw [hem a c d, hem x0 a c, hem x0 a d, hem x0 c d]
      exact base_shift_mod4
        (hΔ3 y1 (embed5to6_0 a) (embed5to6_0 c) hx0 ha hc)
        (hΔ3 y1 (embed5to6_0 a) (embed5to6_0 d) hx0 ha hd)
        (hΔ3 y1 (embed5to6_0 c) (embed5to6_0 d) hx0 hc hd)
        (hΔ3 (embed5to6_0 a) (embed5to6_0 c) (embed5to6_0 d) ha hc hd)
        (hΔ2 y1 (embed5to6_0 a) hx0 ha)
        (hΔ2 y1 (embed5to6_0 c) hx0 hc)
        (hΔ2 y1 (embed5to6_0 d) hx0 hd)
  · right
    intro x; rw [hval (embed5to6_0 x), hnone x]; rfl

-- ============================================================================
-- 3. SWAR SOUNDNESS FOR `slice5Fast`, `S5_192`, `toQ30Fast`, `proj5Key`
-- ============================================================================

private theorem nibFast_testBit (w x r : Nat) (hr : r < 4) :
    (nibFast w x).testBit r = w.testBit (4 * x + r) := by
  dsimp only [nibFast]
  rw [testBit_land, testBit_shr]
  have h15 : (15 : Nat).testBit r = true := by
    have h4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;> decide
  rw [h15, Bool.and_true]; rfl

private theorem testBit_eq_of_lt4 {a b : Nat} (ha : a < 16) (hb : b < 16)
    (h : ∀ r < 4, a.testBit r = b.testBit r) : a = b := by
  apply Nat.eq_of_testBit_eq; intro r
  rcases Decidable.em (r < 4) with hr | hr
  · exact h r hr
  · have hge : 4 ≤ r := by omega
    have h2 : 16 ≤ 2 ^ r := by
      have hle : 2 ^ 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hge
      omega
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

private theorem packHalf5_lt32 (w q : Nat) : packHalf5 w q < 2 ^ 32 := by
  have h1 : ∀ a b, a < 2 ^ 32 → b < 2 ^ 32 → Nat.lor a b < 2 ^ 32 :=
    fun a b ha hb => Nat.or_lt_two_pow ha hb
  have h2 : ∀ u, Nat.land u 0xFFFFFFFF < 2 ^ 32 := fun u =>
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have h3 : ∀ u, Nat.land u 0x0000FFFF < 2 ^ 32 := fun u =>
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have h4 : ∀ u, Nat.shiftRight (Nat.land u 0x0000FFFF00000000) 16 < 2 ^ 32 := fun u => by
    have hle : Nat.land u 0x0000FFFF00000000 ≤ 0x0000FFFF00000000 := Nat.and_le_right
    change (Nat.land u 0x0000FFFF00000000 >>> 16) < 2 ^ 32
    rw [Nat.shiftRight_eq_div_pow]; omega
  dsimp only [packHalf5]
  split
  · exact h2 _
  · exact h1 _ _ (h3 _) (h4 _)
  · exact h1 _ _ (h3 _) (h4 _)
  · exact h1 _ _ (h3 _) (h4 _)

private theorem stage16_bit (u : Nat) (k : Nat) (hk : k < 32) :
    (Nat.lor (Nat.land u 0x0000FFFF) (Nat.shiftRight (Nat.land u 0x0000FFFF00000000) 16)).testBit k =
    u.testBit (if k < 16 then k else k + 16) := by
  rw [testBit_lor, testBit_land, testBit_shr, testBit_land]
  have hm0 : ∀ i : Fin 32, (0x0000FFFF : Nat).testBit i.val = decide (i.val < 16) := by decide
  have hm1 : ∀ i : Fin 32, (0x0000FFFF00000000 : Nat).testBit (16 + i.val) = decide (16 ≤ i.val) := by decide
  rw [hm0 ⟨k, hk⟩, hm1 ⟨k, hk⟩]
  rcases Decidable.em (k < 16) with h16 | h16
  · have hnot : ¬ (16 ≤ k) := by omega
    simp [h16, hnot]
  · have hge : 16 ≤ k := by omega
    have hadd : 16 + k = k + 16 := by omega
    simp [h16, hge, hadd]

private theorem stage8_bit (u : Nat) (k : Nat) (hk : k < 64) (h16 : k % 32 < 16) :
    (Nat.lor (Nat.land u 0x000000FF000000FF) (Nat.shiftRight (Nat.land u 0x00FF000000FF0000) 8)).testBit k =
    u.testBit (if k % 16 < 8 then k else k + 8) := by
  rw [testBit_lor, testBit_land, testBit_shr, testBit_land]
  have hm0 : ∀ i : Fin 64, i.val % 32 < 16 → (0x000000FF000000FF : Nat).testBit i.val = decide (i.val % 16 < 8) := by decide
  have hm1 : ∀ i : Fin 64, i.val % 32 < 16 → (0x00FF000000FF0000 : Nat).testBit (8 + i.val) = decide (8 ≤ i.val % 16) := by decide
  rw [hm0 ⟨k, hk⟩ h16, hm1 ⟨k, hk⟩ h16]
  rcases Decidable.em (k % 16 < 8) with h8 | h8
  · have hnot : ¬ (8 ≤ k % 16) := by omega
    simp [h8, hnot]
  · have hge : 8 ≤ k % 16 := by omega
    have hadd : 8 + k = k + 8 := by omega
    simp [h8, hge, hadd]

private theorem stage4_bit (u : Nat) (k : Nat) (hk : k < 64) (h8 : k % 16 < 8) :
    (Nat.lor (Nat.land u 0x000F000F000F000F) (Nat.shiftRight (Nat.land u 0x0F000F000F000F00) 4)).testBit k =
    u.testBit (if k % 8 < 4 then k else k + 4) := by
  rw [testBit_lor, testBit_land, testBit_shr, testBit_land]
  have hm0 : ∀ i : Fin 64, i.val % 16 < 8 → (0x000F000F000F000F : Nat).testBit i.val = decide (i.val % 8 < 4) := by decide
  have hm1 : ∀ i : Fin 64, i.val % 16 < 8 → (0x0F000F000F000F00 : Nat).testBit (4 + i.val) = decide (4 ≤ i.val % 8) := by decide
  rw [hm0 ⟨k, hk⟩ h8, hm1 ⟨k, hk⟩ h8]
  rcases Decidable.em (k % 8 < 4) with h4 | h4
  · have hnot : ¬ (4 ≤ k % 8) := by omega
    simp [h4, hnot]
  · have hge : 4 ≤ k % 8 := by omega
    have hadd : 4 + k = k + 4 := by omega
    simp [h4, hge, hadd]

private theorem packHalf5_3 (w : Nat) : packHalf5 w 3 = Nat.land w 0xFFFFFFFF := rfl
private theorem packHalf5_2 (w : Nat) : packHalf5 w 2 =
    Nat.lor (Nat.land w 0x0000FFFF) (Nat.shiftRight (Nat.land w 0x0000FFFF00000000) 16) := rfl
private theorem packHalf5_1 (w : Nat) : packHalf5 w 1 =
    let a := Nat.land w 0x00FF00FF00FF00FF
    let b := Nat.lor (Nat.land a 0x000000FF000000FF) (Nat.shiftRight (Nat.land a 0x00FF000000FF0000) 8)
    Nat.lor (Nat.land b 0x0000FFFF) (Nat.shiftRight (Nat.land b 0x0000FFFF00000000) 16) := rfl
private theorem packHalf5_0 (w : Nat) : packHalf5 w 0 =
    let a := Nat.land w 0x0F0F0F0F0F0F0F0F
    let b := Nat.lor (Nat.land a 0x000F000F000F000F) (Nat.shiftRight (Nat.land a 0x0F000F000F000F00) 4)
    let c := Nat.lor (Nat.land b 0x000000FF000000FF) (Nat.shiftRight (Nat.land b 0x00FF000000FF0000) 8)
    Nat.lor (Nat.land c 0x0000FFFF) (Nat.shiftRight (Nat.land c 0x0000FFFF00000000) 16) := rfl

private theorem packHalf5_nib (w : Nat) (q : Fin 4) (x : Fin 8) :
    nibFast (packHalf5 w q.val) x.val = nibFast w (embed4to5Val q.val 0 x.val) := by
  apply testBit_eq_of_lt4 (nibFast_lt16 _ _) (nibFast_lt16 _ _)
  intro r hr
  rw [nibFast_testBit _ _ _ hr, nibFast_testBit _ _ _ hr]
  let k := 4 * x.val + r
  have hk32 : k < 32 := by omega
  have hq4 : q.val = 0 ∨ q.val = 1 ∨ q.val = 2 ∨ q.val = 3 := by omega
  rcases hq4 with hq | hq | hq | hq
  · have hq_eq : q = ⟨0, by decide⟩ := Fin.ext hq; subst hq_eq
    change (packHalf5 w 0).testBit k = w.testBit (4 * embed4to5Val 0 0 x.val + r)
    rw [packHalf5_0]; dsimp only
    rw [stage16_bit _ k hk32]
    let k1 := if k < 16 then k else k + 16
    have hk1_p : ∀ x' : Fin 8, ∀ r' : Fin 4,
        let kk := 4 * x'.val + r'.val
        let kk1 := if kk < 16 then kk else kk + 16
        let kk2 := if kk1 % 16 < 8 then kk1 else kk1 + 8
        let kk3 := if kk2 % 8 < 4 then kk2 else kk2 + 4
        kk1 < 64 ∧ kk1 % 32 < 16 ∧ kk2 < 64 ∧ kk2 % 16 < 8 ∧
        kk3 = 4 * embed4to5Val 0 0 x'.val + r'.val := by decide
    obtain ⟨hk1_64, hk1_16, hk2_64, hk2_8, hk3_eq⟩ := hk1_p x ⟨r, hr⟩
    rw [stage8_bit _ k1 hk1_64 hk1_16]
    let k2 := if k1 % 16 < 8 then k1 else k1 + 8
    rw [stage4_bit _ k2 hk2_64 hk2_8, testBit_land]
    let k3 := if k2 % 8 < 4 then k2 else k2 + 4
    have hm : ∀ (x' : Fin 8) (r' : Fin 4), (0x0F0F0F0F0F0F0F0F : Nat).testBit (4 * embed4to5Val 0 0 x'.val + r'.val) = true := by decide
    change (w.testBit k3 && (0x0F0F0F0F0F0F0F0F : Nat).testBit k3) = _
    dsimp only [k3, k2, k1, k]
    rw [hk3_eq, hm x ⟨r, hr⟩, Bool.and_true]
  · have hq_eq : q = ⟨1, by decide⟩ := Fin.ext hq; subst hq_eq
    change (packHalf5 w 1).testBit k = w.testBit (4 * embed4to5Val 1 0 x.val + r)
    rw [packHalf5_1]; dsimp only
    rw [stage16_bit _ k hk32]
    have hk1_p : ∀ x' : Fin 8, ∀ r' : Fin 4,
        let kk := 4 * x'.val + r'.val
        let kk1 := if kk < 16 then kk else kk + 16
        let kk2 := if kk1 % 16 < 8 then kk1 else kk1 + 8
        kk1 < 64 ∧ kk1 % 32 < 16 ∧ kk2 = 4 * embed4to5Val 1 0 x'.val + r'.val := by decide
    obtain ⟨hk1_64, hk1_16, hk2_eq⟩ := hk1_p x ⟨r, hr⟩
    let k1 := if k < 16 then k else k + 16
    rw [stage8_bit _ k1 hk1_64 hk1_16, testBit_land]
    let k2 := if k1 % 16 < 8 then k1 else k1 + 8
    have hm : ∀ (x' : Fin 8) (r' : Fin 4), (0x00FF00FF00FF00FF : Nat).testBit (4 * embed4to5Val 1 0 x'.val + r'.val) = true := by decide
    change (w.testBit k2 && (0x00FF00FF00FF00FF : Nat).testBit k2) = _
    dsimp only [k2, k1, k]
    rw [hk2_eq, hm x ⟨r, hr⟩, Bool.and_true]
  · have hq_eq : q = ⟨2, by decide⟩ := Fin.ext hq; subst hq_eq
    change (packHalf5 w 2).testBit k = w.testBit (4 * embed4to5Val 2 0 x.val + r)
    rw [packHalf5_2, stage16_bit _ k hk32]
    have hk1_eq : ∀ x' : Fin 8, ∀ r' : Fin 4,
        let kk := 4 * x'.val + r'.val
        (if kk < 16 then kk else kk + 16) = 4 * embed4to5Val 2 0 x'.val + r'.val := by decide
    rw [hk1_eq x ⟨r, hr⟩]
  · have hq_eq : q = ⟨3, by decide⟩ := Fin.ext hq; subst hq_eq
    have he : embed4to5Val 3 0 x.val = x.val := by dsimp only [embed4to5Val]; omega
    rw [he]
    change (packHalf5 w 3).testBit (4 * x.val + r) = _
    rw [packHalf5_3, testBit_land]
    have h32 : ∀ (x' : Fin 8) (r' : Fin 4), (0xFFFFFFFF : Nat).testBit (4 * x'.val + r'.val) = true := by decide
    rw [h32 x ⟨r, hr⟩, Bool.and_true]

private theorem slice5Fast_valid_and_nib {lo hi : Nat}
    (hlo : ValidF5Word lo) (hhi : ValidF5Word hi) (q : Fin 4) (b : Bool) :
    let bn := if b then 1 else 0
    ValidF5Word (slice5Fast lo hi q.val bn) ∧
    ∀ x : Fin 16, nibFast (slice5Fast lo hi q.val bn) x.val =
      nib5 lo hi (embed4to5Val q.val bn x.val) := by
  intro bn
  let sh := match Nat.beq bn 0 with | true => 0 | false => Nat.shiftLeft 4 q.val
  have hsh_eq : sh = 4 * (bn * 2 ^ q.val) := by
    cases b <;> dsimp only [sh, bn]
    · show 0 = 4 * (0 * 2 ^ q.val); simp
    · have hq4 : q.val = 0 ∨ q.val = 1 ∨ q.val = 2 ∨ q.val = 3 := by omega
      rcases hq4 with h | h | h | h <;> rw [h] <;> decide
  have hpL := packHalf5_lt32 (Nat.shiftRight lo sh) q.val
  have hpH := packHalf5_lt32 (Nat.shiftRight hi sh) q.val
  have hlt64 : slice5Fast lo hi q.val bn < 2 ^ 64 := by
    dsimp only [slice5Fast]
    apply Nat.or_lt_two_pow (Nat.lt_trans hpL (by decide))
    change (packHalf5 (Nat.shiftRight hi sh) q.val <<< 32) < 2 ^ 64
    rw [Nat.shiftLeft_eq]; omega
  have hnib_eq : ∀ x : Fin 16, nibFast (slice5Fast lo hi q.val bn) x.val =
      nib5 lo hi (embed4to5Val q.val bn x.val) := by
    intro x
    have hsh_nib : ∀ u k, nibFast (Nat.shiftRight u sh) k = nibFast u (k + bn * 2 ^ q.val) := fun u k => by
      apply testBit_eq_of_lt4 (nibFast_lt16 _ _) (nibFast_lt16 _ _)
      intro r hr; rw [nibFast_testBit _ _ _ hr, nibFast_testBit _ _ _ hr, testBit_shr, hsh_eq]
      have hmul : 4 * (bn * 2 ^ q.val) + (4 * k + r) = 4 * (k + bn * 2 ^ q.val) + r := by omega
      rw [hmul]
    rcases Decidable.em (x.val < 8) with hx8 | hx8
    · -- Low half: `embed4to5Val q bn x < 16`
      have he_lt16 : embed4to5Val q.val bn x.val < 16 := by
        have h : ∀ (q' : Fin 4) (b' : Fin 2) (x' : Fin 8), embed4to5Val q'.val b'.val x'.val < 16 := by decide
        exact h q ⟨bn, by cases b <;> decide⟩ ⟨x.val, hx8⟩
      have he_add : embed4to5Val q.val bn x.val = embed4to5Val q.val 0 x.val + bn * 2 ^ q.val := by
        dsimp only [embed4to5Val]; omega
      have hble : Nat.ble 16 (embed4to5Val q.val bn x.val) = false := by
        cases hb' : Nat.ble 16 (embed4to5Val q.val bn x.val)
        · rfl
        · have := Nat.ble_eq.mp hb'; omega
      dsimp only [nib5]; rw [hble]
      have hlor : nibFast (slice5Fast lo hi q.val bn) x.val = nibFast (packHalf5 (Nat.shiftRight lo sh) q.val) x.val := by
        change nibFast (Nat.lor (packHalf5 (Nat.shiftRight lo sh) q.val) (Nat.shiftLeft (packHalf5 (Nat.shiftRight hi sh) q.val) 32)) x.val = _
        rw [nibFast_lor]
        have hhi0 : nibFast (Nat.shiftLeft (packHalf5 (Nat.shiftRight hi sh) q.val) 32) x.val = 0 := by
          apply testBit_eq_of_lt4 (nibFast_lt16 _ _) (by decide)
          intro r hr; rw [nibFast_testBit _ _ _ hr, Nat.zero_testBit, testBit_shl]
          have hge : ¬ (32 ≤ 4 * x.val + r) := by omega
          simp [hge]
        rw [hhi0, lor_zero']
      rw [hlor, packHalf5_nib _ q ⟨x.val, hx8⟩, hsh_nib, he_add]
    · -- High half: `16 ≤ embed4to5Val q bn x < 32`
      have hx_sub : x.val - 8 < 8 := by omega
      have he_ge16 : 16 ≤ embed4to5Val q.val bn x.val := by
        have h : ∀ (q' : Fin 4) (b' : Fin 2) (x' : Fin 16), 8 ≤ x'.val → 16 ≤ embed4to5Val q'.val b'.val x'.val := by decide
        exact h q ⟨bn, by cases b <;> decide⟩ x (by omega)
      have he_sub : embed4to5Val q.val bn x.val - 16 = embed4to5Val q.val 0 (x.val - 8) + bn * 2 ^ q.val := by
        have h : ∀ (q' : Fin 4) (b' : Fin 2) (x' : Fin 16), 8 ≤ x'.val →
            embed4to5Val q'.val b'.val x'.val - 16 = embed4to5Val q'.val 0 (x'.val - 8) + b'.val * 2 ^ q'.val := by decide
        exact h q ⟨bn, by cases b <;> decide⟩ x (by omega)
      have hble : Nat.ble 16 (embed4to5Val q.val bn x.val) = true := Nat.ble_eq.mpr he_ge16
      dsimp only [nib5]; rw [hble]
      have hlor : nibFast (slice5Fast lo hi q.val bn) x.val = nibFast (packHalf5 (Nat.shiftRight hi sh) q.val) (x.val - 8) := by
        change nibFast (Nat.lor (packHalf5 (Nat.shiftRight lo sh) q.val) (Nat.shiftLeft (packHalf5 (Nat.shiftRight hi sh) q.val) 32)) x.val = _
        rw [nibFast_lor]
        have hlo0 : nibFast (packHalf5 (Nat.shiftRight lo sh) q.val) x.val = 0 := by
          apply testBit_eq_of_lt4 (nibFast_lt16 _ _) (by decide)
          intro r hr; rw [nibFast_testBit _ _ _ hr, Nat.zero_testBit]
          apply Nat.testBit_lt_two_pow
          have h2 : 2 ^ 32 ≤ 2 ^ (4 * x.val + r) := Nat.pow_le_pow_right (by decide) (by omega)
          exact Nat.lt_of_lt_of_le hpL h2
        rw [hlo0, zero_lor']
        apply testBit_eq_of_lt4 (nibFast_lt16 _ _) (nibFast_lt16 _ _)
        intro r hr; rw [nibFast_testBit _ _ _ hr, nibFast_testBit _ _ _ hr, testBit_shl]
        have hge : 32 ≤ 4 * x.val + r := by omega
        have heq : 4 * x.val + r - 32 = 4 * (x.val - 8) + r := by omega
        simp [hge, heq]
      rw [hlor, packHalf5_nib _ q ⟨x.val - 8, hx_sub⟩, hsh_nib]
      change nibFast hi (embed4to5Val q.val 0 (x.val - 8) + bn * 2 ^ q.val) = nibFast hi (embed4to5Val q.val bn x.val - 16)
      rw [he_sub]
  refine ⟨⟨hlt64, fun x hx => ?_⟩, hnib_eq⟩
  rw [hnib_eq ⟨x, hx⟩]
  dsimp only [nib5]
  cases hb' : Nat.ble 16 (embed4to5Val q.val bn x) with
  | false =>
    have hlt16 : embed4to5Val q.val bn x < 16 := by
      rcases Decidable.em (16 ≤ embed4to5Val q.val bn x) with h | h
      · rw [Nat.ble_eq.mpr h] at hb'; cases hb'
      · omega
    exact hlo.2 _ hlt16
  | true =>
    have hge16 : 16 ≤ embed4to5Val q.val bn x := Nat.ble_eq.mp hb'
    have hlt32 : embed4to5Val q.val bn x < 32 := embed4to5_lt32 ⟨q.val, by omega⟩ b ⟨x, hx⟩
    exact hhi.2 (Nat.sub (embed4to5Val q.val bn x) 16) (by change embed4to5Val q.val bn x - 16 < 16; omega)

private theorem ziOfF5_inj {a b : Nat} (ha : a < 5) (hb : b < 5) (h : ziOfF5 a = ziOfF5 b) : a = b := by
  have h5 : ∀ x y : Fin 5, ziOfF5 x.val = ziOfF5 y.val → x.val = y.val := by decide
  exact h5 ⟨a, ha⟩ ⟨b, hb⟩ h

private theorem word_eq_of_wordToZi_eq {w1 w2 : Nat}
    (h1 : ValidF5Word w1) (h2 : ValidF5Word w2)
    (heq : ∀ x : Fin 16, wordToZi w1 x = wordToZi w2 x) : w1 = w2 := by
  apply Nat.eq_of_testBit_eq; intro k
  rcases Decidable.em (k < 64) with hk | hk
  · let x := k / 4; let r := k % 4
    have hx : x < 16 := by omega
    have hr : r < 4 := by omega
    have hk_eq : k = 4 * x + r := by omega
    rw [hk_eq, ← nibFast_testBit w1 x r hr, ← nibFast_testBit w2 x r hr]
    have hzi := heq ⟨x, hx⟩
    dsimp only [wordToZi] at hzi
    rw [ziOfF5_inj (h1.2 x hx) (h2.2 x hx) hzi]
  · have hge : 64 ≤ k := by omega
    have h2k : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1.1 h2k), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2.1 h2k)]

private theorem s4Ray_eq_orbRay {k : Nat} (hk : k < 124) : s4Ray k = orbRay (36596 + k) := by
  have h := checkRange_get s4_matches_orbRay_ok (by omega) hk
  exact Nat.eq_of_beq_eq_true h

private theorem s4Ray_valid {k : Nat} (hk : k < 124) : ValidF5Word (s4Ray k) := by
  rw [s4Ray_eq_orbRay hk]; exact orbRay_valid_all (by omega)

private theorem s4_in_tab_all {k q : Nat} (hk : k < 124) (hq : q < 4) :
    isInS4 (scaleRawFast q (s4Ray k)) = true := by
  have h1 := checkRange_get s4_in_tab_ok (by omega) hk
  exact checkRange_get h1 (by omega) hq

private theorem iPow_sub_cancel {p0 p1 : Nat} (hp0 : p0 < 4) (hp1 : p1 < 4) :
    iPow p0 * iPow ((p1 + 4 - p0) % 4) = iPow p1 := by
  have h : ∀ a b : Fin 4, iPow a.val * iPow ((b.val + 4 - a.val) % 4) = iPow b.val := by decide
  exact h ⟨p0, hp0⟩ ⟨p1, hp1⟩

private theorem iPow_inv_cancel {p : Nat} (hp : p < 4) :
    iPow ((4 - p) % 4) * iPow p = 1 := by
  have h : ∀ a : Fin 4, iPow ((4 - a.val) % 4) * iPow a.val = 1 := by decide
  exact h ⟨p, hp⟩

theorem stab5_allSlices_in_S5_192 {v : Fin 32 → Zi}
    (hslices : ∀ (q : Fin 5) (b : Bool),
      ∃ k < 124, ∃ p < 4, ∀ x : Fin 16, v (embed4to5 q b x) = iPow p * wordToZi (orbRay (36596 + k)) x) :
    ∃ m < 192, ∃ p < 4, ∀ y : Fin 32, v y = iPow p * word5ToZi (s5Lo m) (s5Hi m) y := by
  obtain ⟨u, hu, p0, hp0, hlo_eq⟩ := hslices ⟨4, by decide⟩ false
  obtain ⟨w, hw, p1, hp1, hhi_eq⟩ := hslices ⟨4, by decide⟩ true
  let r := (p1 + 4 - p0) % 4
  have hr : r < 4 := Nat.mod_lt _ (by decide)
  let lo := s4Ray u
  let hi := scaleRawFast r (s4Ray w)
  have hloV : ValidF5Word lo := s4Ray_valid hu
  obtain ⟨hhiV, hhiZ⟩ := validF5Word_scaleRawFast (s4Ray_valid hw) r
  have hv_eq : ∀ y : Fin 32, v y = iPow p0 * word5ToZi lo hi y := by
    intro y
    rcases Decidable.em (y.val < 16) with hy | hy
    · have hem : embed4to5 ⟨4, by decide⟩ false ⟨y.val, hy⟩ = y := by
        apply Fin.ext; dsimp only [embed4to5, embed4to5Val]; change y.val % 16 + 0 * 16 + y.val / 16 * 32 = y.val; omega
      have h1 := hlo_eq ⟨y.val, hy⟩; rw [hem, ← s4Ray_eq_orbRay hu] at h1
      rw [h1]; congr 1
      dsimp only [word5ToZi, wordToZi, nib5]
      have hble : Nat.ble 16 y.val = false := by
        cases hb : Nat.ble 16 y.val; rfl; have := Nat.ble_eq.mp hb; omega
      rw [hble]
    · have hy16 : y.val - 16 < 16 := by omega
      have hem : embed4to5 ⟨4, by decide⟩ true ⟨y.val - 16, hy16⟩ = y := by
        apply Fin.ext; dsimp only [embed4to5, embed4to5Val]; change (y.val - 16) % 16 + 1 * 16 + (y.val - 16) / 16 * 32 = y.val; omega
      have h1 := hhi_eq ⟨y.val - 16, hy16⟩; rw [hem, ← s4Ray_eq_orbRay hw] at h1
      rw [h1]
      have hble : Nat.ble 16 y.val = true := Nat.ble_eq.mpr (by omega)
      change iPow p1 * wordToZi (s4Ray w) ⟨y.val - 16, hy16⟩ =
        iPow p0 * ziOfF5 (nib5 lo hi y.val)
      dsimp only [nib5]; rw [hble]
      change iPow p1 * wordToZi (s4Ray w) ⟨y.val - 16, hy16⟩ =
        iPow p0 * wordToZi (scaleRawFast r (s4Ray w)) ⟨y.val - 16, hy16⟩
      rw [hhiZ ⟨y.val - 16, hy16⟩, ← Zi.mul_assoc, iPow_sub_cancel hp0 hp1]
  have hslice_in : ∀ (q : Fin 4) (b : Bool), isInS4 (slice5Fast lo hi q.val (if b then 1 else 0)) = true := by
    intro q b
    obtain ⟨kq, hkq, pq, hpq, hq_eq⟩ := hslices ⟨q.val, by omega⟩ b
    obtain ⟨hslV, hslN⟩ := slice5Fast_valid_and_nib hloV hhiV q b
    let rq := (pq + 4 - p0) % 4
    have hrq : rq < 4 := Nat.mod_lt _ (by decide)
    obtain ⟨hscV, hscZ⟩ := validF5Word_scaleRawFast (s4Ray_valid hkq) rq
    have hw_eq : slice5Fast lo hi q.val (if b then 1 else 0) = scaleRawFast rq (s4Ray kq) := by
      apply word_eq_of_wordToZi_eq hslV hscV
      intro x
      rw [hscZ x]
      have h1 := hq_eq x; rw [← s4Ray_eq_orbRay hkq] at h1
      have h2 := hv_eq (embed4to5 ⟨q.val, by omega⟩ b x)
      have h3 : iPow p0 * wordToZi (slice5Fast lo hi q.val (if b then 1 else 0)) x =
                iPow p0 * (iPow rq * wordToZi (s4Ray kq) x) := by
        rw [← Zi.mul_assoc, iPow_sub_cancel hp0 hpq, ← h1, h2]
        congr 1; dsimp only [wordToZi, word5ToZi]; rw [hslN x]; rfl
      have h4 := congrArg (fun z => iPow ((4 - p0) % 4) * z) h3
      rw [← Zi.mul_assoc, ← Zi.mul_assoc, iPow_inv_cancel hp0, Zi.one_mul, Zi.one_mul] at h4
      exact h4
    rw [hw_eq]; exact s4_in_tab_all hkq hrq
  have hall : allSlicesInS4 lo hi = true := by
    have h30 : isInS4 (slice5Fast lo hi 3 0) = true := hslice_in ⟨3, by decide⟩ false
    have h31 : isInS4 (slice5Fast lo hi 3 1) = true := hslice_in ⟨3, by decide⟩ true
    have h20 : isInS4 (slice5Fast lo hi 2 0) = true := hslice_in ⟨2, by decide⟩ false
    have h21 : isInS4 (slice5Fast lo hi 2 1) = true := hslice_in ⟨2, by decide⟩ true
    have h10 : isInS4 (slice5Fast lo hi 1 0) = true := hslice_in ⟨1, by decide⟩ false
    have h11 : isInS4 (slice5Fast lo hi 1 1) = true := hslice_in ⟨1, by decide⟩ true
    have h00 : isInS4 (slice5Fast lo hi 0 0) = true := hslice_in ⟨0, by decide⟩ false
    have h01 : isInS4 (slice5Fast lo hi 0 1) = true := hslice_in ⟨0, by decide⟩ true
    dsimp only [allSlicesInS4]
    rw [h30, h31, h20, h21, h10, h11, h00, h01]
    rfl
  have hU := checkRange_get s4_triples_to_s5_ok (by omega) hu
  have hV := checkRange_get hU (by omega) hw
  obtain ⟨h012, h3⟩ := Bool.and_eq_true_iff.mp hV
  obtain ⟨h01, h2⟩ := Bool.and_eq_true_iff.mp h012
  obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h01
  have htri : checkTriple u w r = true := by
    have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr4 with h | h | h | h <;> rw [h]
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  dsimp only [checkTriple] at htri
  change (match allSlicesInS4 lo hi with | false => true | true => _) = true at htri
  rw [hall] at htri
  obtain ⟨hm_lo, hhi_m⟩ := Bool.and_eq_true_iff.mp htri
  obtain ⟨hm_lt, hlo_m⟩ := Bool.and_eq_true_iff.mp hm_lo
  refine ⟨s5Idx u w r, ?_, p0, hp0, fun y => ?_⟩
  · have hle : s5Idx u w r + 1 ≤ 192 := Nat.ble_eq.mp hm_lt
    omega
  · rw [Nat.eq_of_beq_eq_true hlo_m, Nat.eq_of_beq_eq_true hhi_m]; exact hv_eq y

-- Validity of all 192 `S5_192` tables (SWAR 3-op `checkValidF5`, ~0.2s total):
private theorem checkValidF5_sound5 {r : Nat} (hr64 : r < 2 ^ 64) (h : checkValidF5 0 r = true) :
    ValidF5Word r := by
  dsimp only [checkValidF5] at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have hz1 : Nat.land r eightOnes = 0 := Nat.eq_of_beq_eq_true h1
  have hz2 : Nat.land (Nat.add r threeOnes) eightOnes = 0 := Nat.eq_of_beq_eq_true h2
  have h8_fin : ∀ k : Fin 64, eightOnes.testBit k.val = decide (k.val % 4 = 3) := by decide
  have h3_fin : ∀ x : Fin 16, nibFast threeOnes x.val = 3 := by decide
  have hlt8 : ∀ x < 16, nibFast r x < 8 := by
    intro x hx
    have hlt16 : nibFast r x < 16 := nibFast_lt16 r x
    have hbit3 : (nibFast r x).testBit 3 = false := by
      rw [nibFast_testBit r x 3 (by decide)]
      have htb := congrArg (fun z => z.testBit (4 * x + 3)) hz1
      rw [testBit_land, Nat.zero_testBit, h8_fin ⟨4 * x + 3, by omega⟩,
          decide_eq_true (show (4 * x + 3) % 4 = 3 by omega), Bool.and_true] at htb
      exact htb
    have hch : ∀ d : Fin 16, d.val.testBit 3 = false → d.val < 8 := by decide
    exact hch ⟨nibFast r x, hlt16⟩ hbit3
  have h3_nib : ∀ x, nibFast threeOnes x = if x < 16 then 3 else 0 := fun x => by
    rcases Decidable.em (x < 16) with hx | hx
    · simp only [hx, ite_true]; exact h3_fin ⟨x, hx⟩
    · simp only [hx, ite_false]; exact nibFast_ge16 (by decide) (Nat.le_of_not_lt hx)
  have hnc : ∀ x, nibFast r x + nibFast threeOnes x < 16 := fun x => by
    rw [h3_nib x]
    rcases Decidable.em (x < 16) with hx | hx
    · simp only [hx, ite_true]; have := hlt8 x hx; omega
    · simp only [hx, ite_false, nibFast_ge16 hr64 (Nat.le_of_not_lt hx)]; omega
  have hadd := nibFast_add_nocarry hnc
  refine ⟨hr64, fun x hx => ?_⟩
  have hbit3 : (nibFast (r + threeOnes) x).testBit 3 = false := by
    rw [nibFast_testBit _ x 3 (by decide)]
    have htb := congrArg (fun z => z.testBit (4 * x + 3)) hz2
    rw [testBit_land, Nat.zero_testBit, h8_fin ⟨4 * x + 3, by omega⟩,
        decide_eq_true (show (4 * x + 3) % 4 = 3 by omega), Bool.and_true] at htb
    exact htb
  rw [hadd x, h3_nib x] at hbit3
  simp only [hx, ite_true] at hbit3
  have hch : ∀ d : Fin 8, (d.val + 3).testBit 3 = false → d.val < 5 := by decide
  exact hch ⟨nibFast r x, hlt8 x hx⟩ hbit3

private theorem s5Lo_vok    : checkRange (fun m => checkValidF5 0 (s5Lo m)) 0 192 = true := rfl
private theorem s5Hi_vok    : checkRange (fun m => checkValidF5 0 (s5Hi m)) 0 192 = true := rfl
private theorem s5Q30Lo_vok : checkRange (fun m => checkValidF5 0 (s5Q30Lo m)) 0 192 = true := rfl
private theorem s5Q30Hi_vok : checkRange (fun m => checkValidF5 0 (s5Q30Hi m)) 0 192 = true := rfl
private theorem add5Lo1_vok : checkRange (fun m => checkValidF5 0 (add5Lo1 m)) 0 192 = true := rfl
private theorem add5Hi1_vok : checkRange (fun m => checkValidF5 0 (add5Hi1 m)) 0 192 = true := rfl
private theorem add5Lo2_vok : checkRange (fun m => checkValidF5 0 (add5Lo2 m)) 0 192 = true := rfl
private theorem add5Hi2_vok : checkRange (fun m => checkValidF5 0 (add5Hi2 m)) 0 192 = true := rfl
private theorem add5Lo3_vok : checkRange (fun m => checkValidF5 0 (add5Lo3 m)) 0 192 = true := rfl
private theorem add5Hi3_vok : checkRange (fun m => checkValidF5 0 (add5Hi3 m)) 0 192 = true := rfl
private theorem add5Lo4_vok : checkRange (fun m => checkValidF5 0 (add5Lo4 m)) 0 192 = true := rfl
private theorem add5Hi4_vok : checkRange (fun m => checkValidF5 0 (add5Hi4 m)) 0 192 = true := rfl

private theorem s5_tables_valid {m : Nat} (hm : m < 192) :
    ValidF5Word (s5Lo m) ∧ ValidF5Word (s5Hi m) ∧
    ValidF5Word (s5Q30Lo m) ∧ ValidF5Word (s5Q30Hi m) ∧
    ValidF5Word (add5Lo1 m) ∧ ValidF5Word (add5Hi1 m) ∧
    ValidF5Word (add5Lo2 m) ∧ ValidF5Word (add5Hi2 m) ∧
    ValidF5Word (add5Lo3 m) ∧ ValidF5Word (add5Hi3 m) ∧
    ValidF5Word (add5Lo4 m) ∧ ValidF5Word (add5Hi4 m) := by
  have hlt64 : ∀ u, Nat.land u 0xffffffffffffffff < 2 ^ 64 := fun u =>
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact ⟨checkValidF5_sound5 (hlt64 _) (checkRange_get s5Lo_vok (by omega) hm),
         checkValidF5_sound5 (hlt64 _) (checkRange_get s5Hi_vok (by omega) hm),
         checkValidF5_sound5 (hlt64 _) (checkRange_get s5Q30Lo_vok (by omega) hm),
         checkValidF5_sound5 (hlt64 _) (checkRange_get s5Q30Hi_vok (by omega) hm),
         checkValidF5_sound5 (hlt64 _) (checkRange_get add5Lo1_vok (by omega) hm),
         checkValidF5_sound5 (hlt64 _) (checkRange_get add5Hi1_vok (by omega) hm),
         checkValidF5_sound5 (hlt64 _) (checkRange_get add5Lo2_vok (by omega) hm),
         checkValidF5_sound5 (hlt64 _) (checkRange_get add5Hi2_vok (by omega) hm),
         checkValidF5_sound5 (hlt64 _) (checkRange_get add5Lo3_vok (by omega) hm),
         checkValidF5_sound5 (hlt64 _) (checkRange_get add5Hi3_vok (by omega) hm),
         checkValidF5_sound5 (hlt64 _) (checkRange_get add5Lo4_vok (by omega) hm),
         checkValidF5_sound5 (hlt64 _) (checkRange_get add5Hi4_vok (by omega) hm)⟩

-- 5-qubit diagonal rotation & quotient:
def invDiag5 (x : Fin 32) : Zi :=
  let w := weight5 x
  if w < 2 then 1 else if w < 4 then -Zi.I else -1

def evenZi5 (x : Fin 32) : Zi := if weight5 x % 2 == 0 then 1 else 0
def oddZi5  (x : Fin 32) : Zi := if weight5 x % 2 == 1 then 1 else 0

private theorem invDiag5_mul_E5 : ∀ x : Fin 32, invDiag5 x * E5 x = evenZi5 x := by decide
private theorem invDiag5_mul_O5 : ∀ x : Fin 32, invDiag5 x * O5 x = oddZi5 x := by decide
private theorem evenZi5_0 : evenZi5 ⟨0, by decide⟩ = 1 := by decide
private theorem oddZi5_0  : oddZi5  ⟨0, by decide⟩ = 0 := by decide
private theorem evenZi5_1 : evenZi5 ⟨1, by decide⟩ = 0 := by decide
private theorem oddZi5_1  : oddZi5  ⟨1, by decide⟩ = 1 := by decide

def quotVecZi5 (e o u : Fin 32 → Zi) (x : Fin 32) : Zi :=
  u x - e x * u ⟨0, by decide⟩ - o x * u ⟨1, by decide⟩

def q5Zi (u : Fin 32 → Zi) (x : Fin 32) : Zi :=
  quotVecZi5 evenZi5 oddZi5 (fun y => invDiag5 y * u y) x

private theorem q5Zi_kills_A (c1 c2 c3 c4 d : Zi) (u1 u2 u3 u4 : Fin 32 → Zi)
    (h : ∀ x : Fin 32, c1 * u1 x + c2 * u2 x + c3 * u3 x + c4 * u4 x = d * evenZi5 x) :
    ∀ x : Fin 32, c1 * quotVecZi5 evenZi5 oddZi5 u1 x + c2 * quotVecZi5 evenZi5 oddZi5 u2 x +
                  c3 * quotVecZi5 evenZi5 oddZi5 u3 x + c4 * quotVecZi5 evenZi5 oddZi5 u4 x = 0 := by
  intro x
  have hx := h x; have h0 := h ⟨0, by decide⟩; have h1 := h ⟨1, by decide⟩
  rw [evenZi5_0, Zi.mul_one] at h0
  rw [evenZi5_1, Zi.mul_zero] at h1
  dsimp only [quotVecZi5]
  have hlin : ∀ (a1 a2 a3 a4 b1 b2 b3 b4 e1 e2 e3 e4 : Zi) (ev od : Zi),
      c1 * (a1 - ev * b1 - od * e1) + c2 * (a2 - ev * b2 - od * e2) +
      c3 * (a3 - ev * b3 - od * e3) + c4 * (a4 - ev * b4 - od * e4) =
      (c1 * a1 + c2 * a2 + c3 * a3 + c4 * a4) - ev * (c1 * b1 + c2 * b2 + c3 * b3 + c4 * b4) -
      od * (c1 * e1 + c2 * e2 + c3 * e3 + c4 * e4) := by
    intro a1 a2 a3 a4 b1 b2 b3 b4 e1 e2 e3 e4 ev od
    have mv : ∀ p q r : Zi, p * (q * r) = q * (p * r) := fun p q r => by rw [← Zi.mul_assoc, Zi.mul_comm p q, Zi.mul_assoc]
    simp only [Zi.mul_sub, Zi.mul_add, mv _ ev, mv _ od]
    exact zi_ext5 (by simp only [zi_add_re5, zi_sub_re5]; omega) (by simp only [zi_add_im5, zi_sub_im5]; omega)
  rw [hlin, hx, h0, h1, Zi.mul_zero, zi_sub_zero5, Zi.mul_comm (evenZi5 x) d, Zi.sub_self]

private theorem q5Zi_kills_B (c1 c2 c3 c4 d : Zi) (u1 u2 u3 u4 : Fin 32 → Zi)
    (h : ∀ x : Fin 32, c1 * u1 x + c2 * u2 x + c3 * u3 x + c4 * u4 x = d * oddZi5 x) :
    ∀ x : Fin 32, c1 * quotVecZi5 evenZi5 oddZi5 u1 x + c2 * quotVecZi5 evenZi5 oddZi5 u2 x +
                  c3 * quotVecZi5 evenZi5 oddZi5 u3 x + c4 * quotVecZi5 evenZi5 oddZi5 u4 x = 0 := by
  intro x
  have hx := h x; have h0 := h ⟨0, by decide⟩; have h1 := h ⟨1, by decide⟩
  rw [oddZi5_0, Zi.mul_zero] at h0
  rw [oddZi5_1, Zi.mul_one] at h1
  dsimp only [quotVecZi5]
  have hlin : ∀ (a1 a2 a3 a4 b1 b2 b3 b4 e1 e2 e3 e4 : Zi) (ev od : Zi),
      c1 * (a1 - ev * b1 - od * e1) + c2 * (a2 - ev * b2 - od * e2) +
      c3 * (a3 - ev * b3 - od * e3) + c4 * (a4 - ev * b4 - od * e4) =
      (c1 * a1 + c2 * a2 + c3 * a3 + c4 * a4) - ev * (c1 * b1 + c2 * b2 + c3 * b3 + c4 * b4) -
      od * (c1 * e1 + c2 * e2 + c3 * e3 + c4 * e4) := by
    intro a1 a2 a3 a4 b1 b2 b3 b4 e1 e2 e3 e4 ev od
    have mv : ∀ p q r : Zi, p * (q * r) = q * (p * r) := fun p q r => by rw [← Zi.mul_assoc, Zi.mul_comm p q, Zi.mul_assoc]
    simp only [Zi.mul_sub, Zi.mul_add, mv _ ev, mv _ od]
    exact zi_ext5 (by simp only [zi_add_re5, zi_sub_re5]; omega) (by simp only [zi_add_im5, zi_sub_im5]; omega)
  rw [hlin, hx, h0, h1, Zi.mul_zero, zi_sub_zero5, Zi.mul_comm (oddZi5 x) d, Zi.sub_self]

-- Helper for `rotL` and `rotH` in `toQ30Fast`:
private theorem rotWord_spec {w m1 m3 m4 : Nat} (hw : ValidF5Word w)
    (_hm1 : m1 < 2 ^ 64) (_hm3 : m3 < 2 ^ 64) (_hm4 : m4 < 2 ^ 64)
    (hpart : ∀ x : Fin 16,
      (nibFast m1 x.val = 15 ∧ nibFast m3 x.val = 0 ∧ nibFast m4 x.val = 0) ∨
      (nibFast m1 x.val = 0 ∧ nibFast m3 x.val = 15 ∧ nibFast m4 x.val = 0) ∨
      (nibFast m1 x.val = 0 ∧ nibFast m3 x.val = 0 ∧ nibFast m4 x.val = 15)) :
    let u1 := Nat.land w m1
    let u3 := Nat.land w m3
    let u4 := Nat.land w m4
    let rot := Nat.add u1 (Nat.add (mod5Fast (Nat.add u3 (mod5Fast (Nat.mul 2 u3))))
                                   (mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 u4)))))
    ValidF5Word rot ∧
    ∀ x : Fin 16, nibFast rot x.val =
      (if nibFast m1 x.val == 15 then nibFast w x.val
       else if nibFast m3 x.val == 15 then (3 * nibFast w x.val) % 5
       else (4 * nibFast w x.val) % 5) := by
  intro u1 u3 u4 rot
  have hu1_64 : u1 < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left hw.1
  have hu3_64 : u3 < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left hw.1
  have hu4_64 : u4 < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left hw.1
  have hu_nib : ∀ x : Fin 16,
      (nibFast m1 x.val = 15 → nibFast u1 x.val = nibFast w x.val ∧ nibFast u3 x.val = 0 ∧ nibFast u4 x.val = 0) ∧
      (nibFast m3 x.val = 15 → nibFast u1 x.val = 0 ∧ nibFast u3 x.val = nibFast w x.val ∧ nibFast u4 x.val = 0) ∧
      (nibFast m4 x.val = 15 → nibFast u1 x.val = 0 ∧ nibFast u3 x.val = 0 ∧ nibFast u4 x.val = nibFast w x.val) := fun x => by
    have hlt16 : nibFast w x.val < 16 := nibFast_lt16 w x.val
    have ha15 : Nat.land (nibFast w x.val) 15 = nibFast w x.val := by
      change nibFast w x.val &&& 15 = nibFast w x.val
      rw [land_15_eq_mod16]; exact Nat.mod_eq_of_lt hlt16
    dsimp only [u1, u3, u4]
    rw [nibFast_land, nibFast_land, nibFast_land]
    rcases hpart x with ⟨h1, h3, h4⟩ | ⟨h1, h3, h4⟩ | ⟨h1, h3, h4⟩ <;>
    rw [h1, h3, h4]
    · exact ⟨fun _ => by rw [ha15, land_zero']; exact ⟨rfl, rfl, rfl⟩, fun h => by omega, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun _ => by rw [ha15, land_zero']; exact ⟨rfl, rfl, rfl⟩, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun _ => by rw [ha15, land_zero']; exact ⟨rfl, rfl, rfl⟩⟩
  have hu1V : ValidF5Word u1 := ⟨hu1_64, fun x hx => by
    have hwx := hw.2 x hx
    rcases hpart ⟨x, hx⟩ with ⟨h1, _, _⟩ | ⟨_, h3, _⟩ | ⟨_, _, h4⟩
    · have := ((hu_nib ⟨x, hx⟩).1 h1).1; dsimp only at this; omega
    · have := ((hu_nib ⟨x, hx⟩).2.1 h3).1; dsimp only at this; omega
    · have := ((hu_nib ⟨x, hx⟩).2.2 h4).1; dsimp only at this; omega⟩
  have hu3V : ValidF5Word u3 := ⟨hu3_64, fun x hx => by
    have hwx := hw.2 x hx
    rcases hpart ⟨x, hx⟩ with ⟨h1, _, _⟩ | ⟨_, h3, _⟩ | ⟨_, _, h4⟩
    · have := ((hu_nib ⟨x, hx⟩).1 h1).2.1; dsimp only at this; omega
    · have := ((hu_nib ⟨x, hx⟩).2.1 h3).2.1; dsimp only at this; omega
    · have := ((hu_nib ⟨x, hx⟩).2.2 h4).2.1; dsimp only at this; omega⟩
  have hu4V : ValidF5Word u4 := ⟨hu4_64, fun x hx => by
    have hwx := hw.2 x hx
    rcases hpart ⟨x, hx⟩ with ⟨h1, _, _⟩ | ⟨_, h3, _⟩ | ⟨_, _, h4⟩
    · have := ((hu_nib ⟨x, hx⟩).1 h1).2.2; dsimp only at this; omega
    · have := ((hu_nib ⟨x, hx⟩).2.1 h3).2.2; dsimp only at this; omega
    · have := ((hu_nib ⟨x, hx⟩).2.2 h4).2.2; dsimp only at this; omega⟩
  obtain ⟨hm2u3V, hm2u3N⟩ := dbl_mod5_word hu3V
  obtain ⟨hr3V, hr3N⟩ := add_mod5_word hu3V hm2u3V
  obtain ⟨hm2u4V, hm2u4N⟩ := dbl_mod5_word hu4V
  obtain ⟨hr4V, hr4N⟩ := dbl_mod5_word hm2u4V
  have hr34_nc : ∀ x, nibFast (mod5Fast (Nat.add u3 (mod5Fast (Nat.mul 2 u3)))) x +
                      nibFast (mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 u4)))) x < 16 := fun x => by
    rcases Decidable.em (x < 16) with hx | hx
    · have := hr3V.2 x hx; have := hr4V.2 x hx; omega
    · rw [nibFast_ge16 hr3V.1 (by omega), nibFast_ge16 hr4V.1 (by omega)]; decide
  have hr34_n := nibFast_add_nocarry hr34_nc
  have hr34_64 : Nat.add (mod5Fast (Nat.add u3 (mod5Fast (Nat.mul 2 u3))))
                         (mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 u4)))) < 2 ^ 64 := by
    have hta := lt64_of_nib15 hr3V.1 (hr3V.2 15 (by decide))
    have htb := lt64_of_nib15 hr4V.1 (hr4V.2 15 (by decide))
    have hbig : 5 * 16 ^ 15 + 5 * 16 ^ 15 ≤ 2 ^ 64 := by decide
    change _ + _ < 2 ^ 64; omega
  have hrot_nc : ∀ x, nibFast u1 x + nibFast (Nat.add (mod5Fast (Nat.add u3 (mod5Fast (Nat.mul 2 u3))))
                                                      (mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 u4))))) x < 16 := fun x => by
    change nibFast u1 x + nibFast (_ + _) x < 16
    rw [hr34_n x]
    rcases Decidable.em (x < 16) with hx | hx
    · have := hu1V.2 x hx; have := hr3V.2 x hx; have := hr4V.2 x hx; omega
    · rw [nibFast_ge16 hu1V.1 (by omega), nibFast_ge16 hr3V.1 (by omega), nibFast_ge16 hr4V.1 (by omega)]; decide
  have hrot_n := nibFast_add_nocarry hrot_nc
  have hrot_eq : ∀ x : Fin 16, nibFast rot x.val =
      (if nibFast m1 x.val == 15 then nibFast w x.val
       else if nibFast m3 x.val == 15 then (3 * nibFast w x.val) % 5
       else (4 * nibFast w x.val) % 5) := fun x => by
    change nibFast (u1 + Nat.add (mod5Fast (Nat.add u3 (mod5Fast (Nat.mul 2 u3))))
                          (mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 u4))))) x.val = _
    rw [hrot_n x.val]
    change nibFast u1 x.val + nibFast (mod5Fast (Nat.add u3 (mod5Fast (Nat.mul 2 u3))) +
                                       mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 u4)))) x.val = _
    rw [hr34_n x.val, hr3N x.val x.isLt, hm2u3N x.val x.isLt,
        hr4N x.val x.isLt, hm2u4N x.val x.isLt]
    have hwx := hw.2 x.val x.isLt
    have h015 : (0 == 15) = false := by decide
    have h1515 : (15 == 15) = true := by decide
    rcases hpart x with ⟨h1, h3, h4⟩ | ⟨h1, h3, h4⟩ | ⟨h1, h3, h4⟩
    · obtain ⟨e1, e3, e4⟩ := (hu_nib x).1 h1
      simp only [h1, h1515, ite_true, e1, e3, e4]; omega
    · obtain ⟨e1, e3, e4⟩ := (hu_nib x).2.1 h3
      simp only [h1, h3, h015, h1515, Bool.false_eq_true, ite_false, ite_true, e1, e3, e4]; omega
    · obtain ⟨e1, e3, e4⟩ := (hu_nib x).2.2 h4
      simp only [h1, h3, h015, Bool.false_eq_true, ite_false, e1, e3, e4]; omega
  have hrot64 : rot < 2 ^ 64 := by
    have ha := lt64_of_nib15 hu1V.1 (hu1V.2 15 (by decide))
    have hb := lt64_of_nib15 hr3V.1 (hr3V.2 15 (by decide))
    have hc := lt64_of_nib15 hr4V.1 (hr4V.2 15 (by decide))
    have hbig : 5 * 16 ^ 15 + (5 * 16 ^ 15 + 5 * 16 ^ 15) ≤ 2 ^ 64 := by decide
    change u1 + (_ + _) < 2 ^ 64; omega
  refine ⟨⟨hrot64, fun x hx => ?_⟩, hrot_eq⟩
  rw [hrot_eq ⟨x, hx⟩]
  have hwx := hw.2 x hx
  split
  · exact hwx
  · split <;> exact Nat.mod_lt _ (by decide)

private theorem le_ones5 {u : Nat} (hu : u < 2 ^ 64) (hle : ∀ x, nibFast u x ≤ 1) : u ≤ ones5 := by
  have haux : ∀ k v, v < 16 ^ k → (∀ x < k, nibFast v x ≤ 1) → v * 15 + 1 ≤ 16 ^ k := by
    intro k; induction k with
    | zero => intro v hv _; simp only [Nat.pow_zero] at hv ⊢; omega
    | succ k ih =>
      intro v hv hle'
      have hd_lt : v / 16 < 16 ^ k := by rw [Nat.pow_succ] at hv; omega
      have hd_le : ∀ x < k, nibFast (v / 16) x ≤ 1 := fun x hx => by
        rw [nibFast_eq, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
        have := hle' (x + 1) (by omega); rwa [nibFast_eq] at this
      have h0 : v % 16 ≤ 1 := by have := hle' 0 (by omega); rwa [nibFast_eq, Nat.pow_zero, Nat.div_one] at this
      have := ih (v / 16) hd_lt hd_le; rw [Nat.pow_succ]; omega
  have h16 : (16 ^ 16 : Nat) = 2 ^ 64 := by decide
  have ho : ones5 * 15 + 1 = 16 ^ 16 := by decide
  have := haux 16 u (h16 ▸ hu) (fun x _ => hle x)
  omega

private theorem toQ30Fast_nib {lo hi : Nat} (hlo : ValidF5Word lo) (hhi : ValidF5Word hi) :
    let p := toQ30Fast lo hi
    ValidF5Word p.1 ∧ ValidF5Word p.2 ∧
    ∀ x : Fin 32, nib5 p.1 p.2 x.val = (Zi.phi (q5Zi (word5ToZi lo hi) x)).val := by
  have hpartL : ∀ x : Fin 16,
      (nibFast 0x0000000F000F0FFF x.val = 15 ∧ nibFast 0x0FFFFFF0FFF0F000 x.val = 0 ∧ nibFast 0xF000000000000000 x.val = 0) ∨
      (nibFast 0x0000000F000F0FFF x.val = 0 ∧ nibFast 0x0FFFFFF0FFF0F000 x.val = 15 ∧ nibFast 0xF000000000000000 x.val = 0) ∨
      (nibFast 0x0000000F000F0FFF x.val = 0 ∧ nibFast 0x0FFFFFF0FFF0F000 x.val = 0 ∧ nibFast 0xF000000000000000 x.val = 15) := by decide
  have hpartH : ∀ x : Fin 16,
      (nibFast 0x000000000000000F x.val = 15 ∧ nibFast 0x000F0FFF0FFFFFF0 x.val = 0 ∧ nibFast 0xFFF0F000F0000000 x.val = 0) ∨
      (nibFast 0x000000000000000F x.val = 0 ∧ nibFast 0x000F0FFF0FFFFFF0 x.val = 15 ∧ nibFast 0xFFF0F000F0000000 x.val = 0) ∨
      (nibFast 0x000000000000000F x.val = 0 ∧ nibFast 0x000F0FFF0FFFFFF0 x.val = 0 ∧ nibFast 0xFFF0F000F0000000 x.val = 15) := by decide
  obtain ⟨hrLV, hrLN⟩ := rotWord_spec hlo (by decide) (by decide) (by decide) hpartL
  obtain ⟨hrHV, hrHN⟩ := rotWord_spec hhi (by decide) (by decide) (by decide) hpartH
  let l1 := Nat.land lo 0x0000000F000F0FFF
  let l3 := Nat.land lo 0x0FFFFFF0FFF0F000
  let l4 := Nat.land lo 0xF000000000000000
  let rotL := Nat.add l1 (Nat.add (mod5Fast (Nat.add l3 (mod5Fast (Nat.mul 2 l3)))) (mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 l4)))))
  let h1 := Nat.land hi 0x000000000000000F
  let h3 := Nat.land hi 0x000F0FFF0FFFFFF0
  let h4 := Nat.land hi 0xFFF0F000F0000000
  let rotH := Nat.add h1 (Nat.add (mod5Fast (Nat.add h3 (mod5Fast (Nat.mul 2 h3)))) (mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 h4)))))
  have hsub_gen : ∀ (rot : Nat) (hrot : ValidF5Word rot) (s0 s1 : Nat) (hs0 : s0 < 5) (hs1 : s1 < 5)
      (mA mB : Nat) (hmA : mA < 2 ^ 64) (hmB : mB < 2 ^ 64)
      (hdisj : ∀ x : Fin 16, (nibFast mA x.val = 1 ∧ nibFast mB x.val = 0) ∨ (nibFast mA x.val = 0 ∧ nibFast mB x.val = 1)),
      let out := mod5Fast (Nat.add rot (Nat.add (Nat.mul s0 mA) (Nat.mul s1 mB)))
      ValidF5Word out ∧
      ∀ x : Fin 16, nibFast out x.val = (nibFast rot x.val + s0 * nibFast mA x.val + s1 * nibFast mB x.val) % 5 := by
    intro rot hrot s0 s1 hs0 hs1 mA mB hmA hmB hdisj out
    have hA_le1 : ∀ x, nibFast mA x ≤ 1 := fun x => by
      rcases Decidable.em (x < 16) with hx | hx
      · rcases hdisj ⟨x, hx⟩ with ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp only at h <;> omega
      · rw [nibFast_ge16 hmA (by omega)]; decide
    have hB_le1 : ∀ x, nibFast mB x ≤ 1 := fun x => by
      rcases Decidable.em (x < 16) with hx | hx
      · rcases hdisj ⟨x, hx⟩ with ⟨_, h⟩ | ⟨_, h⟩ <;> dsimp only at h <;> omega
      · rw [nibFast_ge16 hmB (by omega)]; decide
    have hsA := nibFast_mul_small (c := s0) (a := mA) (fun x => by
      have h1 := Nat.mul_le_mul (Nat.le_of_lt hs0) (hA_le1 x); omega)
    have hsB := nibFast_mul_small (c := s1) (a := mB) (fun x => by
      have h1 := Nat.mul_le_mul (Nat.le_of_lt hs1) (hB_le1 x); omega)
    have hAB_nc : ∀ x, nibFast (s0 * mA) x + nibFast (s1 * mB) x < 16 := fun x => by
      rw [hsA x, hsB x]
      have h1 := Nat.mul_le_mul (Nat.le_of_lt hs0) (hA_le1 x)
      have h2 := Nat.mul_le_mul (Nat.le_of_lt hs1) (hB_le1 x)
      omega
    have hAB_n := nibFast_add_nocarry hAB_nc
    have htot_nc : ∀ x, nibFast rot x + nibFast (s0 * mA + s1 * mB) x < 16 := fun x => by
      rw [hAB_n x, hsA x, hsB x]
      rcases Decidable.em (x < 16) with hx | hx
      · have := hrot.2 x hx
        rcases hdisj ⟨x, hx⟩ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> dsimp only at ha hb <;> rw [ha, hb] <;> omega
      · rw [nibFast_ge16 hrot.1 (by omega), nibFast_ge16 hmA (by omega), nibFast_ge16 hmB (by omega)]; omega
    have htot_n := nibFast_add_nocarry htot_nc
    have htot_lt10 : ∀ x < 16, nibFast (Nat.add rot (Nat.add (Nat.mul s0 mA) (Nat.mul s1 mB))) x < 10 := fun x hx => by
      change nibFast (rot + (s0 * mA + s1 * mB)) x < 10
      rw [htot_n x, hAB_n x, hsA x, hsB x]
      have := hrot.2 x hx
      rcases hdisj ⟨x, hx⟩ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> dsimp only at ha hb <;> rw [ha, hb] <;> omega
    have htot64 : Nat.add rot (Nat.add (Nat.mul s0 mA) (Nat.mul s1 mB)) < 2 ^ 64 := by
      have hrot_t : rot < 5 * 16 ^ 15 := lt64_of_nib15 hrot.1 (hrot.2 15 (by decide))
      have hmA_o : mA ≤ ones5 := le_ones5 hmA hA_le1
      have hmB_o : mB ≤ ones5 := le_ones5 hmB hB_le1
      have hbig2 : 5 * 16 ^ 15 + 4 * ones5 + 4 * ones5 ≤ 2 ^ 64 := by decide
      have hm1 : s0 * mA ≤ 4 * ones5 := Nat.mul_le_mul (by omega) hmA_o
      have hm2 : s1 * mB ≤ 4 * ones5 := Nat.mul_le_mul (by omega) hmB_o
      change rot + (s0 * mA + s1 * mB) < 2 ^ 64; omega
    obtain ⟨hout64, hout_n⟩ := nibFast_mod5Fast htot64 htot_lt10
    refine ⟨⟨hout64, fun x hx => by rw [hout_n x hx]; exact Nat.mod_lt _ (by decide)⟩, fun x => ?_⟩
    rw [hout_n x.val x.isLt]
    change nibFast (rot + (s0 * mA + s1 * mB)) x.val % 5 = _
    rw [htot_n x.val, hAB_n x.val, hsA x.val, hsB x.val]
    have : nibFast rot x.val + (s0 * nibFast mA x.val + s1 * nibFast mB x.val) =
           nibFast rot x.val + s0 * nibFast mA x.val + s1 * nibFast mB x.val := by omega
    rw [this]
  have hdEO : ∀ x : Fin 16, (nibFast evenMask1 x.val = 1 ∧ nibFast oddMask1 x.val = 0) ∨
                            (nibFast evenMask1 x.val = 0 ∧ nibFast oddMask1 x.val = 1) := by decide
  have hdOE : ∀ x : Fin 16, (nibFast oddMask1 x.val = 1 ∧ nibFast evenMask1 x.val = 0) ∨
                            (nibFast oddMask1 x.val = 0 ∧ nibFast evenMask1 x.val = 1) := by decide
  have hphi_zi : ∀ a : Fin 5, (Zi.phi (ziOfF5 a.val)).val = a.val := by decide
  have hinv_phiL : ∀ x : Fin 16,
      (Zi.phi (invDiag5 ⟨x.val, by omega⟩)).val =
      if nibFast 0x0000000F000F0FFF x.val == 15 then 1
      else if nibFast 0x0FFFFFF0FFF0F000 x.val == 15 then 3 else 4 := by decide
  have hinv_phiH : ∀ x : Fin 16,
      (Zi.phi (invDiag5 ⟨x.val + 16, by omega⟩)).val =
      if nibFast 0x000000000000000F x.val == 15 then 1
      else if nibFast 0x000F0FFF0FFFFFF0 x.val == 15 then 3 else 4 := by decide
  have hevL : ∀ x : Fin 16, (Zi.phi (evenZi5 ⟨x.val, by omega⟩)).val = nibFast evenMask1 x.val ∧
                            (Zi.phi (oddZi5  ⟨x.val, by omega⟩)).val = nibFast oddMask1 x.val := by decide
  have hevH : ∀ x : Fin 16, (Zi.phi (evenZi5 ⟨x.val + 16, by omega⟩)).val = nibFast oddMask1 x.val ∧
                            (Zi.phi (oddZi5  ⟨x.val + 16, by omega⟩)).val = nibFast evenMask1 x.val := by decide
  have hrotL_phi : ∀ (rotL : Nat),
      (∀ x : Fin 16, nibFast rotL x.val =
        if nibFast 0x0000000F000F0FFF x.val == 15 then nibFast lo x.val
        else if nibFast 0x0FFFFFF0FFF0F000 x.val == 15 then (3 * nibFast lo x.val) % 5
        else (4 * nibFast lo x.val) % 5) →
      ∀ x : Fin 16, nibFast rotL x.val = (Zi.phi (invDiag5 ⟨x.val, by omega⟩ * word5ToZi lo hi ⟨x.val, by omega⟩)).val := fun rotL hrLN' x => by
    rw [hrLN' x, Zi.phi_mul]
    have hble : Nat.ble 16 x.val = false := by cases hb : Nat.ble 16 x.val; rfl; have := Nat.ble_eq.mp hb; omega
    have hw5 : word5ToZi lo hi ⟨x.val, by omega⟩ = ziOfF5 (nibFast lo x.val) := by
      dsimp only [word5ToZi, nib5]; rw [hble]
    rw [hw5]
    have hlo_lt := hlo.2 x.val x.isLt
    have h1 : (Zi.phi (ziOfF5 (nibFast lo x.val))).val = nibFast lo x.val := hphi_zi ⟨nibFast lo x.val, hlo_lt⟩
    have h2 := hinv_phiL x
    change (if nibFast 0x0000000F000F0FFF x.val == 15 then nibFast lo x.val
            else if nibFast 0x0FFFFFF0FFF0F000 x.val == 15 then (3 * nibFast lo x.val) % 5
            else (4 * nibFast lo x.val) % 5) =
      ((Zi.phi (invDiag5 ⟨x.val, by omega⟩)).val * (Zi.phi (ziOfF5 (nibFast lo x.val))).val) % 5
    rw [h1, h2]; split
    · omega
    · split <;> omega
  have hrotH_phi : ∀ (rotH : Nat),
      (∀ x : Fin 16, nibFast rotH x.val =
        if nibFast 0x000000000000000F x.val == 15 then nibFast hi x.val
        else if nibFast 0x000F0FFF0FFFFFF0 x.val == 15 then (3 * nibFast hi x.val) % 5
        else (4 * nibFast hi x.val) % 5) →
      ∀ x : Fin 16, nibFast rotH x.val = (Zi.phi (invDiag5 ⟨x.val + 16, by omega⟩ * word5ToZi lo hi ⟨x.val + 16, by omega⟩)).val := fun rotH hrHN' x => by
    rw [hrHN' x, Zi.phi_mul]
    have hble : Nat.ble 16 (x.val + 16) = true := Nat.ble_eq.mpr (by omega)
    have hw5 : word5ToZi lo hi ⟨x.val + 16, by omega⟩ = ziOfF5 (nibFast hi x.val) := by
      dsimp only [word5ToZi, nib5]; rw [hble]
      have hsub : Nat.sub (x.val + 16) 16 = x.val := by change x.val + 16 - 16 = x.val; omega
      rw [hsub]
    rw [hw5]
    have hhi_lt := hhi.2 x.val x.isLt
    have h1 : (Zi.phi (ziOfF5 (nibFast hi x.val))).val = nibFast hi x.val := hphi_zi ⟨nibFast hi x.val, hhi_lt⟩
    have h2 := hinv_phiH x
    change (if nibFast 0x000000000000000F x.val == 15 then nibFast hi x.val
            else if nibFast 0x000F0FFF0FFFFFF0 x.val == 15 then (3 * nibFast hi x.val) % 5
            else (4 * nibFast hi x.val) % 5) =
      ((Zi.phi (invDiag5 ⟨x.val + 16, by omega⟩)).val * (Zi.phi (ziOfF5 (nibFast hi x.val))).val) % 5
    rw [h1, h2]; split
    · omega
    · split <;> omega
  have hfin_sub : ∀ (a b c d e : Fin 5) (sb sc : Nat),
      (sb + b.val) % 5 = 0 → (sc + c.val) % 5 = 0 →
      (a.val + sb * d.val + sc * e.val) % 5 = (a - d * b - e * c).val := by
    intro a b c d e sb sc hsb hsc
    have h1 : ∀ a' b' c' d' e' : Fin 5,
        (a' - d' * b' - e' * c').val =
        (a'.val + (5 - (d'.val * b'.val) % 5) + (5 - (e'.val * c'.val) % 5)) % 5 := by decide
    rw [h1 a b c d e]
    have hdb : (sb * d.val + d.val * b.val) % 5 = 0 := by
      have : sb * d.val + d.val * b.val = d.val * (sb + b.val) := by rw [Nat.mul_comm sb d.val, ← Nat.mul_add]
      rw [this, Nat.mul_mod, hsb, Nat.mul_zero]
    have hec : (sc * e.val + e.val * c.val) % 5 = 0 := by
      have : sc * e.val + e.val * c.val = e.val * (sc + c.val) := by rw [Nat.mul_comm sc e.val, ← Nat.mul_add]
      rw [this, Nat.mul_mod, hsc, Nat.mul_zero]
    omega
  have hmain : ∀ (s0 s1 : Nat),
      s0 = (5 - nibFast rotL 0) % 5 →
      s1 = (5 - nibFast rotL 1) % 5 →
      let outL := mod5Fast (Nat.add rotL (Nat.add (Nat.mul s0 evenMask1) (Nat.mul s1 oddMask1)))
      let outH := mod5Fast (Nat.add rotH (Nat.add (Nat.mul s0 oddMask1) (Nat.mul s1 evenMask1)))
      ValidF5Word outL ∧ ValidF5Word outH ∧
      ∀ x : Fin 32, nib5 outL outH x.val = (Zi.phi (q5Zi (word5ToZi lo hi) x)).val := by
    intro s0 s1 hs0_eq hs1_eq outL outH
    have hs0 : s0 < 5 := by rw [hs0_eq]; exact Nat.mod_lt _ (by decide)
    have hs1 : s1 < 5 := by rw [hs1_eq]; exact Nat.mod_lt _ (by decide)
    have hs0m : (s0 + nibFast rotL 0) % 5 = 0 := by
      have h0 : nibFast rotL 0 < 5 := hrLV.2 0 (by decide); rw [hs0_eq]; omega
    have hs1m : (s1 + nibFast rotL 1) % 5 = 0 := by
      have h1 : nibFast rotL 1 < 5 := hrLV.2 1 (by decide); rw [hs1_eq]; omega
    have hrLφ := hrotL_phi rotL hrLN
    have hrHφ := hrotH_phi rotH hrHN
    obtain ⟨hpLV, hpLN⟩ := hsub_gen rotL hrLV s0 s1 hs0 hs1 evenMask1 oddMask1 (by decide) (by decide) hdEO
    obtain ⟨hpHV, hpHN⟩ := hsub_gen rotH hrHV s0 s1 hs0 hs1 oddMask1 evenMask1 (by decide) (by decide) hdOE
    refine ⟨hpLV, hpHV, fun x => ?_⟩
    dsimp only [q5Zi, quotVecZi5]
    rw [Zi.phi_sub, Zi.phi_sub, Zi.phi_mul (evenZi5 x), Zi.phi_mul (oddZi5 x)]
    rcases Decidable.em (x.val < 16) with hx16 | hx16
    · have hble : Nat.ble 16 x.val = false := by cases hb : Nat.ble 16 x.val; rfl; have := Nat.ble_eq.mp hb; omega
      dsimp only [nib5]; rw [hble]; dsimp only
      rw [hpLN ⟨x.val, hx16⟩, hrLφ ⟨x.val, hx16⟩, ← (hevL ⟨x.val, hx16⟩).1, ← (hevL ⟨x.val, hx16⟩).2]
      exact hfin_sub
        (Zi.phi (invDiag5 x * word5ToZi lo hi x))
        (Zi.phi (invDiag5 ⟨0, by decide⟩ * word5ToZi lo hi ⟨0, by decide⟩))
        (Zi.phi (invDiag5 ⟨1, by decide⟩ * word5ToZi lo hi ⟨1, by decide⟩))
        (Zi.phi (evenZi5 x))
        (Zi.phi (oddZi5 x))
        s0 s1 (hrLφ ⟨0, by decide⟩ ▸ hs0m) (hrLφ ⟨1, by decide⟩ ▸ hs1m)
    · have hble : Nat.ble 16 x.val = true := Nat.ble_eq.mpr (by omega)
      dsimp only [nib5]; rw [hble]; dsimp only
      let y : Fin 16 := ⟨x.val - 16, by omega⟩
      have hx_eq : x = ⟨y.val + 16, by omega⟩ := Fin.ext (by dsimp only [y]; omega)
      rw [hx_eq]
      have hsub : Nat.sub (y.val + 16) 16 = y.val := by change y.val + 16 - 16 = y.val; omega
      rw [hsub, hpHN y, hrHφ y, ← (hevH y).1, ← (hevH y).2]
      exact hfin_sub
        (Zi.phi (invDiag5 ⟨y.val + 16, by omega⟩ * word5ToZi lo hi ⟨y.val + 16, by omega⟩))
        (Zi.phi (invDiag5 ⟨0, by decide⟩ * word5ToZi lo hi ⟨0, by decide⟩))
        (Zi.phi (invDiag5 ⟨1, by decide⟩ * word5ToZi lo hi ⟨1, by decide⟩))
        (Zi.phi (evenZi5 ⟨y.val + 16, by omega⟩))
        (Zi.phi (oddZi5 ⟨y.val + 16, by omega⟩))
        s0 s1 (hrLφ ⟨0, by decide⟩ ▸ hs0m) (hrLφ ⟨1, by decide⟩ ▸ hs1m)
  unfold toQ30Fast
  refine hmain _ _ ?_ ?_
  · have h0 : Nat.land (Nat.add (Nat.land lo 0x0000000F000F0FFF)
      (Nat.add (mod5Fast (Nat.add (Nat.land lo 0x0FFFFFF0FFF0F000) (mod5Fast (Nat.mul 2 (Nat.land lo 0x0FFFFFF0FFF0F000)))))
               (mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 (Nat.land lo 0xF000000000000000))))))) 15 = nibFast rotL 0 := rfl
    have h5 : nibFast rotL 0 < 5 := hrLV.2 0 (by decide)
    generalize Nat.land (Nat.add (Nat.land lo 0x0000000F000F0FFF)
      (Nat.add (mod5Fast (Nat.add (Nat.land lo 0x0FFFFFF0FFF0F000) (mod5Fast (Nat.mul 2 (Nat.land lo 0x0FFFFFF0FFF0F000)))))
               (mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 (Nat.land lo 0xF000000000000000))))))) 15 = d0 at h0 ⊢
    rw [← h0] at h5 ⊢
    rcases (by omega : d0 = 0 ∨ d0 = 1 ∨ d0 = 2 ∨ d0 = 3 ∨ d0 = 4) with rfl | rfl | rfl | rfl | rfl <;>
      (split <;> first | omega | contradiction)
  · have h1 : Nat.land (Nat.shiftRight (Nat.add (Nat.land lo 0x0000000F000F0FFF)
      (Nat.add (mod5Fast (Nat.add (Nat.land lo 0x0FFFFFF0FFF0F000) (mod5Fast (Nat.mul 2 (Nat.land lo 0x0FFFFFF0FFF0F000)))))
               (mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 (Nat.land lo 0xF000000000000000))))))) 4) 15 = nibFast rotL 1 := rfl
    have h5 : nibFast rotL 1 < 5 := hrLV.2 1 (by decide)
    generalize Nat.land (Nat.shiftRight (Nat.add (Nat.land lo 0x0000000F000F0FFF)
      (Nat.add (mod5Fast (Nat.add (Nat.land lo 0x0FFFFFF0FFF0F000) (mod5Fast (Nat.mul 2 (Nat.land lo 0x0FFFFFF0FFF0F000)))))
               (mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 (Nat.land lo 0xF000000000000000))))))) 4) 15 = d1 at h1 ⊢
    rw [← h1] at h5 ⊢
    rcases (by omega : d1 = 0 ∨ d1 = 1 ∨ d1 = 2 ∨ d1 = 3 ∨ d1 = 4) with rfl | rfl | rfl | rfl | rfl <;>
      (split <;> first | omega | contradiction)

-- `checkAddTbl5` and `proj5Key` soundness:
private theorem checkAddTbl5_sound {m1 : Nat} (hm1 : m1 < 192) :
    let ql := s5Q30Lo m1; let qh := s5Q30Hi m1; let p := piv5 m1
    nib5 ql qh p ≠ 0 ∧ p < 32 ∧
    ∀ k < 32,
      (nib5 (add5Lo1 m1) (add5Hi1 m1) k : Nat) =
        ((-(1 : Fin 5)) * invFin5 ⟨nib5 ql qh p % 5, Nat.mod_lt _ (by decide)⟩ * ⟨nib5 ql qh k % 5, Nat.mod_lt _ (by decide)⟩).val ∧
      (nib5 (add5Lo2 m1) (add5Hi2 m1) k : Nat) =
        ((-(2 : Fin 5)) * invFin5 ⟨nib5 ql qh p % 5, Nat.mod_lt _ (by decide)⟩ * ⟨nib5 ql qh k % 5, Nat.mod_lt _ (by decide)⟩).val ∧
      (nib5 (add5Lo3 m1) (add5Hi3 m1) k : Nat) =
        ((-(3 : Fin 5)) * invFin5 ⟨nib5 ql qh p % 5, Nat.mod_lt _ (by decide)⟩ * ⟨nib5 ql qh k % 5, Nat.mod_lt _ (by decide)⟩).val ∧
      (nib5 (add5Lo4 m1) (add5Hi4 m1) k : Nat) =
        ((-(4 : Fin 5)) * invFin5 ⟨nib5 ql qh p % 5, Nat.mod_lt _ (by decide)⟩ * ⟨nib5 ql qh k % 5, Nat.mod_lt _ (by decide)⟩).val := by
  have hp32_ok : checkRange (fun m => Nat.ble (Nat.add (piv5 m) 1) 32) 0 192 = true := rfl
  have hp32 : piv5 m1 < 32 := by
    have hle : piv5 m1 + 1 ≤ 32 := Nat.ble_eq.mp (checkRange_get hp32_ok (by omega) hm1); omega
  have hchk := checkRange_get s5_addTbl_ok (by omega) hm1
  dsimp only [checkAddTbl5] at hchk
  have hv_lt5 : nib5 (s5Q30Lo m1) (s5Q30Hi m1) (piv5 m1) < 5 := by
    have hV := s5_tables_valid hm1
    dsimp only [nib5]; cases hb : Nat.ble 16 (piv5 m1) with
    | false =>
      have h16 : piv5 m1 < 16 := if h : 16 ≤ piv5 m1 then (by rw [Nat.ble_eq.mpr h] at hb; cases hb) else Nat.lt_of_not_ge h
      exact hV.2.2.1.2 _ h16
    | true =>
      have : 16 ≤ piv5 m1 := Nat.ble_eq.mp hb
      exact hV.2.2.2.1.2 _ (by change piv5 m1 - 16 < 16; omega)
  have hv_nz : nib5 (s5Q30Lo m1) (s5Q30Hi m1) (piv5 m1) ≠ 0 := by
    intro hz; rw [hz] at hchk; simp only [Nat.beq, ite_true] at hchk; cases hchk
  have hbeq0 : Nat.beq (nib5 (s5Q30Lo m1) (s5Q30Hi m1) (piv5 m1)) 0 = false := by
    cases hb : Nat.beq (nib5 (s5Q30Lo m1) (s5Q30Hi m1) (piv5 m1)) 0; rfl
    exact False.elim (hv_nz (Nat.eq_of_beq_eq_true hb))
  simp only [hbeq0, Bool.false_eq_true, ite_false] at hchk
  refine ⟨hv_nz, hp32, ?_⟩
  let v := nib5 (s5Q30Lo m1) (s5Q30Hi m1) (piv5 m1)
  let iv := match v with | 1 => 1 | 2 => 3 | 3 => 2 | _ => 4
  have hiv : iv = (invFin5 ⟨v % 5, Nat.mod_lt _ (by decide)⟩).val := by
    have h4 : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
    rcases h4 with h | h | h | h <;> dsimp only [iv] <;> rw [h] <;> decide
  have hgo : ∀ n, checkAddTbl5.go m1 (s5Q30Lo m1) (s5Q30Hi m1) iv n = true →
      ∀ k < n,
        let vn := (nib5 (s5Q30Lo m1) (s5Q30Hi m1) k * iv) % 5
        nib5 (add5Lo1 m1) (add5Hi1 m1) k = (5 - vn) % 5 ∧
        nib5 (add5Lo2 m1) (add5Hi2 m1) k = (10 - 2 * vn) % 5 ∧
        nib5 (add5Lo3 m1) (add5Hi3 m1) k = (15 - 3 * vn) % 5 ∧
        nib5 (add5Lo4 m1) (add5Hi4 m1) k = (20 - 4 * vn) % 5 := by
    intro n; induction n with
    | zero => intro _ k hk; exact False.elim (Nat.not_lt_zero k hk)
    | succ n ih =>
      intro hg k hk
      dsimp only [checkAddTbl5.go] at hg
      obtain ⟨h1234, hrest⟩ := Bool.and_eq_true_iff.mp hg
      obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.mp h1234
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h123
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
      | inl hlt => exact ih hrest k hlt
      | inr heq => subst heq; exact ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2,
                                      Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4⟩
  have hfin_eq : ∀ (a iv' : Fin 5),
      ((5 - (a.val * iv'.val) % 5) % 5 = (-(1 : Fin 5) * iv' * a).val) ∧
      ((10 - 2 * ((a.val * iv'.val) % 5)) % 5 = (-(2 : Fin 5) * iv' * a).val) ∧
      ((15 - 3 * ((a.val * iv'.val) % 5)) % 5 = (-(3 : Fin 5) * iv' * a).val) ∧
      ((20 - 4 * ((a.val * iv'.val) % 5)) % 5 = (-(4 : Fin 5) * iv' * a).val) := by decide
  intro k hk
  obtain ⟨e1, e2, e3, e4⟩ := hgo 32 hchk k hk
  have hk_lt5 : nib5 (s5Q30Lo m1) (s5Q30Hi m1) k < 5 := by
    have hV := s5_tables_valid hm1
    dsimp only [nib5]; cases hb : Nat.ble 16 k with
    | false =>
      have h16 : k < 16 := if h : 16 ≤ k then (by rw [Nat.ble_eq.mpr h] at hb; cases hb) else Nat.lt_of_not_ge h
      exact hV.2.2.1.2 _ h16
    | true =>
      have : 16 ≤ k := Nat.ble_eq.mp hb
      exact hV.2.2.2.1.2 _ (by change k - 16 < 16; omega)
  have hmod : nib5 (s5Q30Lo m1) (s5Q30Hi m1) k % 5 = nib5 (s5Q30Lo m1) (s5Q30Hi m1) k := Nat.mod_eq_of_lt hk_lt5
  have hfe := hfin_eq ⟨nib5 (s5Q30Lo m1) (s5Q30Hi m1) k % 5, Nat.mod_lt _ (by decide)⟩
                      (invFin5 ⟨v % 5, Nat.mod_lt _ (by decide)⟩)
  rw [hiv, ← hmod] at e1 e2 e3 e4
  exact ⟨e1.trans hfe.1, e2.trans hfe.2.1, e3.trans hfe.2.2.1, e4.trans hfe.2.2.2⟩

private theorem addMod5_pair_spec {ql qh al ah : Nat}
    (hql : ValidF5Word ql) (hqh : ValidF5Word qh)
    (hal : ValidF5Word al) (hah : ValidF5Word ah) :
    ValidF5Word (mod5Fast (Nat.add ql al)) ∧ ValidF5Word (mod5Fast (Nat.add qh ah)) ∧
    ∀ x : Fin 32, nib5 (mod5Fast (Nat.add ql al)) (mod5Fast (Nat.add qh ah)) x.val =
      (nib5 ql qh x.val + nib5 al ah x.val) % 5 := by
  have h1 := add_mod5_word hql hal
  have h2 := add_mod5_word hqh hah
  refine ⟨h1.1, h2.1, fun x => ?_⟩
  dsimp only [nib5]; cases hb : Nat.ble 16 x.val with
  | false =>
    have h16 : x.val < 16 := if h : 16 ≤ x.val then (by rw [Nat.ble_eq.mpr h] at hb; cases hb) else Nat.lt_of_not_ge h
    exact h1.2 x.val h16
  | true =>
    have : 16 ≤ x.val := Nat.ble_eq.mp hb
    exact h2.2 (Nat.sub x.val 16) (by change x.val - 16 < 16; omega)

private theorem dblMod5_pair_spec {ul uh : Nat}
    (hul : ValidF5Word ul) (huh : ValidF5Word uh) :
    ValidF5Word (mod5Fast (Nat.mul 2 ul)) ∧ ValidF5Word (mod5Fast (Nat.mul 2 uh)) ∧
    ∀ x : Fin 32, nib5 (mod5Fast (Nat.mul 2 ul)) (mod5Fast (Nat.mul 2 uh)) x.val =
      (2 * nib5 ul uh x.val) % 5 := by
  have h1 := dbl_mod5_word hul
  have h2 := dbl_mod5_word huh
  refine ⟨h1.1, h2.1, fun x => ?_⟩
  dsimp only [nib5]; cases hb : Nat.ble 16 x.val with
  | false =>
    have h16 : x.val < 16 := if h : 16 ≤ x.val then (by rw [Nat.ble_eq.mpr h] at hb; cases hb) else Nat.lt_of_not_ge h
    exact h1.2 x.val h16
  | true =>
    have : 16 ≤ x.val := Nat.ble_eq.mp hb
    exact h2.2 (Nat.sub x.val 16) (by change x.val - 16 < 16; omega)

-- Pair ordering for `minKey5`:
private def pairLe (a b : Nat × Nat) : Prop := a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1)

private theorem minKey5_spec (a b : Nat × Nat) :
    (minKey5 a b = a ∧ pairLe a b) ∨ (minKey5 a b = b ∧ pairLe b a) := by
  dsimp only [minKey5, pairLe]
  cases h2 : Nat.beq a.2 b.2 with
  | true =>
    have he2 : a.2 = b.2 := Nat.eq_of_beq_eq_true h2
    cases h1 : Nat.ble a.1 b.1 with
    | true => exact Or.inl ⟨rfl, Or.inr ⟨he2, Nat.ble_eq.mp h1⟩⟩
    | false =>
      have hgt : b.1 ≤ a.1 := by
        rcases Decidable.em (a.1 ≤ b.1) with h | h
        · rw [Nat.ble_eq.mpr h] at h1; cases h1
        · omega
      exact Or.inr ⟨rfl, Or.inr ⟨he2.symm, hgt⟩⟩
  | false =>
    have hne2 : a.2 ≠ b.2 := fun h => by rw [h, Nat.beq_refl] at h2; cases h2
    cases h1 : Nat.ble a.2 b.2 with
    | true =>
      have hle : a.2 ≤ b.2 := Nat.ble_eq.mp h1
      exact Or.inl ⟨rfl, Or.inl (by omega)⟩
    | false =>
      have hlt : b.2 < a.2 := by
        rcases Decidable.em (a.2 ≤ b.2) with h | h
        · rw [Nat.ble_eq.mpr h] at h1; cases h1
        · omega
      exact Or.inr ⟨rfl, Or.inl hlt⟩

private theorem minKey5_comm (a b : Nat × Nat) : minKey5 a b = minKey5 b a := by
  have hanti : ∀ x y, pairLe x y → pairLe y x → x = y := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩ h1 h2
    dsimp only [pairLe] at h1 h2
    have hx1 : x1 = y1 := by rcases h1 with h1 | ⟨h1, _⟩ <;> rcases h2 with h2 | ⟨h2, _⟩ <;> omega
    have hx2 : x2 = y2 := by rcases h1 with h1 | ⟨_, h1⟩ <;> rcases h2 with h2 | ⟨_, h2⟩ <;> omega
    rw [hx1, hx2]
  rcases minKey5_spec a b with ⟨h1, le1⟩ | ⟨h1, le1⟩ <;>
  rcases minKey5_spec b a with ⟨h2, le2⟩ | ⟨h2, le2⟩
  · rw [h1, h2, hanti a b le1 le2]
  · rw [h1, h2]
  · rw [h1, h2]
  · rw [h1, h2, hanti b a le1 le2]

private theorem minKey5_assoc (a b c : Nat × Nat) :
    minKey5 (minKey5 a b) c = minKey5 a (minKey5 b c) := by
  have htr : ∀ x y z, pairLe x y → pairLe y z → pairLe x z := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩ h1 h2; dsimp only [pairLe] at h1 h2 ⊢
    rcases h1 with h1 | ⟨h1, h1'⟩
    · rcases h2 with h2 | ⟨h2, _⟩
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
    · rcases h2 with h2 | ⟨h2, h2'⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega⟩
  have hanti : ∀ x y, pairLe x y → pairLe y x → x = y := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩ h1 h2; dsimp only [pairLe] at h1 h2
    have hx1 : x1 = y1 := by rcases h1 with h1 | ⟨h1, _⟩ <;> rcases h2 with h2 | ⟨h2, _⟩ <;> omega
    have hx2 : x2 = y2 := by rcases h1 with h1 | ⟨_, h1⟩ <;> rcases h2 with h2 | ⟨_, h2⟩ <;> omega
    rw [hx1, hx2]
  rcases minKey5_spec a b with ⟨hab, le_ab⟩ | ⟨hab, le_ba⟩
  · rw [hab]
    rcases minKey5_spec b c with ⟨hbc, le_bc⟩ | ⟨hbc, le_cb⟩
    · rw [hbc, hab]
      rcases minKey5_spec a c with ⟨hac, _⟩ | ⟨hac, le_ca⟩
      · rw [hac]
      · rw [hac]; exact (hanti a c (htr a b c le_ab le_bc) le_ca).symm
    · rw [hbc]
  · rw [hab]
    rcases minKey5_spec b c with ⟨hbc, le_bc⟩ | ⟨hbc, le_cb⟩
    · rw [hbc, hab]
    · rw [hbc]
      rcases minKey5_spec a c with ⟨hac, le_ac⟩ | ⟨hac, _⟩
      · rw [hac]; exact hanti c a (htr c b a le_cb le_ba) le_ac
      · rw [hac]

private theorem minKey5_perm (a b c d : Nat × Nat) :
    minKey5 (minKey5 a b) (minKey5 c d) = minKey5 (minKey5 b c) (minKey5 d a) :=
  calc minKey5 (minKey5 a b) (minKey5 c d)
      = minKey5 a (minKey5 b (minKey5 c d)) := minKey5_assoc a b (minKey5 c d)
    _ = minKey5 (minKey5 b (minKey5 c d)) a := minKey5_comm a _
    _ = minKey5 b (minKey5 (minKey5 c d) a) := minKey5_assoc b (minKey5 c d) a
    _ = minKey5 b (minKey5 c (minKey5 d a)) := by rw [minKey5_assoc c d a]
    _ = minKey5 (minKey5 b c) (minKey5 d a) := (minKey5_assoc b c (minKey5 d a)).symm

private theorem proj5Key_sound {m1 : Nat} (hm1 : m1 < 192) :
    let p := piv5 m1
    let ql0 := s5Q30Lo m1; let qh0 := s5Q30Hi m1
    let qbar (ql qh : Nat) (x : Fin 32) : Fin 5 :=
      ⟨nib5 ql qh x.val % 5, Nat.mod_lt _ (by decide)⟩ -
      ⟨nib5 ql qh p % 5, Nat.mod_lt _ (by decide)⟩ *
      invFin5 ⟨nib5 ql0 qh0 p % 5, Nat.mod_lt _ (by decide)⟩ *
      ⟨nib5 ql0 qh0 x.val % 5, Nat.mod_lt _ (by decide)⟩
    (∀ ql qh, ValidF5Word ql → ValidF5Word qh →
      (∀ x : Fin 32, qbar ql qh x = 0) → proj5Key m1 ql qh = (0, 0)) ∧
    (∀ ql1 qh1 ql2 qh2, ValidF5Word ql1 → ValidF5Word qh1 → ValidF5Word ql2 → ValidF5Word qh2 →
      ∀ α : Fin 5, α ≠ 0 →
      (∀ x : Fin 32, qbar ql2 qh2 x = α * qbar ql1 qh1 x) →
      proj5Key m1 ql1 qh1 = proj5Key m1 ql2 qh2) := by
  intro p ql0 qh0 qbar
  have hV := s5_tables_valid hm1
  obtain ⟨_, hp32, htbl⟩ := checkAddTbl5_sound hm1
  have hstep1 : ∀ ql qh, ValidF5Word ql → ValidF5Word qh →
      let c := nib5 ql qh p
      let al := match c with | 0 => 0 | 1 => add5Lo1 m1 | 2 => add5Lo2 m1 | 3 => add5Lo3 m1 | _ => add5Lo4 m1
      let ah := match c with | 0 => 0 | 1 => add5Hi1 m1 | 2 => add5Hi2 m1 | 3 => add5Hi3 m1 | _ => add5Hi4 m1
      ValidF5Word (mod5Fast (Nat.add ql al)) ∧ ValidF5Word (mod5Fast (Nat.add qh ah)) ∧
      ∀ x : Fin 32, nib5 (mod5Fast (Nat.add ql al)) (mod5Fast (Nat.add qh ah)) x.val = (qbar ql qh x).val := by
    intro ql qh hql hqh c al ah
    have hc5 : c < 5 := by
      dsimp only [c, nib5]; cases hb : Nat.ble 16 p with
      | false =>
        have h16 : p < 16 := if h : 16 ≤ p then (by rw [Nat.ble_eq.mpr h] at hb; cases hb) else Nat.lt_of_not_ge h
        exact hql.2 _ h16
      | true => have : 16 ≤ p := Nat.ble_eq.mp hb; exact hqh.2 _ (by change p - 16 < 16; omega)
    have hV0 : ValidF5Word 0 := ⟨by decide, fun _ _ => by dsimp only [nibFast]; simp⟩
    have hAV : ValidF5Word al ∧ ValidF5Word ah := by
      have h5 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
      rcases h5 with h | h | h | h | h <;> dsimp only [al, ah] <;> rw [h]
      · exact ⟨hV0, hV0⟩
      · exact ⟨hV.2.2.2.2.1, hV.2.2.2.2.2.1⟩
      · exact ⟨hV.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.1⟩
      · exact ⟨hV.2.2.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.2.1⟩
      · exact ⟨hV.2.2.2.2.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.2.2.2⟩
    obtain ⟨hlV, hhV, haddN⟩ := addMod5_pair_spec hql hqh hAV.1 hAV.2
    refine ⟨hlV, hhV, fun x => ?_⟩
    rw [haddN x]
    have hadd_eq : (nib5 al ah x.val : Nat) =
        ((-(⟨c % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) *
         invFin5 ⟨nib5 ql0 qh0 p % 5, Nat.mod_lt _ (by decide)⟩ *
         ⟨nib5 ql0 qh0 x.val % 5, Nat.mod_lt _ (by decide)⟩).val := by
      have h5 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
      rcases h5 with h | h | h | h | h <;> dsimp only [al, ah] <;> rw [h]
      · have h0 : nib5 0 0 x.val = 0 := by dsimp only [nib5, nibFast]; cases Nat.ble 16 x.val <;> simp
        change nib5 0 0 x.val = _
        rw [h0]
        have hzero : ∀ b d : Fin 5, (-(0 : Fin 5) * b * d).val = 0 := by decide
        exact (hzero _ _).symm
      · exact (htbl x.val x.isLt).1
      · exact (htbl x.val x.isLt).2.1
      · exact (htbl x.val x.isLt).2.2.1
      · exact (htbl x.val x.isLt).2.2.2
    have hqx_lt5 : nib5 ql qh x.val < 5 := by
      dsimp only [nib5]; cases hb : Nat.ble 16 x.val with
      | false =>
        have h16 : x.val < 16 := if h : 16 ≤ x.val then (by rw [Nat.ble_eq.mpr h] at hb; cases hb) else Nat.lt_of_not_ge h
        exact hql.2 _ h16
      | true => have : 16 ≤ x.val := Nat.ble_eq.mp hb; exact hqh.2 _ (by change x.val - 16 < 16; omega)
    have hfin_sub : ∀ (a b d e : Fin 5), (a.val + ((-b) * d * e).val) % 5 = (a - b * d * e).val := by decide
    rw [hadd_eq]
    have hmod : nib5 ql qh x.val = (⟨nib5 ql qh x.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5).val :=
      (Nat.mod_eq_of_lt hqx_lt5).symm
    conv => lhs; rw [hmod]
    exact hfin_sub _ _ _ _
  have hpair_eq : ∀ u1 v1 u2 v2, ValidF5Word u1 → ValidF5Word v1 → ValidF5Word u2 → ValidF5Word v2 →
      (∀ x : Fin 32, nib5 u1 v1 x.val = nib5 u2 v2 x.val) → (u1, v1) = (u2, v2) := by
    intro u1 v1 u2 v2 hu1 hv1 hu2 hv2 h
    have h1 : u1 = u2 := word_eq_of_wordToZi_eq hu1 hu2 (fun x => by
      dsimp only [wordToZi]
      have hx := h ⟨x.val, by omega⟩
      have hble : Nat.ble 16 x.val = false := by cases hb : Nat.ble 16 x.val; rfl; have := Nat.ble_eq.mp hb; omega
      dsimp only [nib5] at hx; rw [hble] at hx; dsimp only at hx; rw [hx])
    have h2 : v1 = v2 := word_eq_of_wordToZi_eq hv1 hv2 (fun x => by
      dsimp only [wordToZi]
      have hx := h ⟨x.val + 16, by omega⟩
      have hble : Nat.ble 16 (x.val + 16) = true := Nat.ble_eq.mpr (by omega)
      dsimp only [nib5] at hx; rw [hble] at hx
      have hsub : Nat.sub (x.val + 16) 16 = x.val := by change x.val + 16 - 16 = x.val; omega
      dsimp only at hx; rw [hsub] at hx; rw [hx])
    rw [h1, h2]
  have hproj_quad : ∀ ql qh, ValidF5Word ql → ValidF5Word qh →
      ∃ p1 p2 p3 p4 : Nat × Nat,
        ValidF5Word p1.1 ∧ ValidF5Word p1.2 ∧ ValidF5Word p2.1 ∧ ValidF5Word p2.2 ∧
        ValidF5Word p3.1 ∧ ValidF5Word p3.2 ∧ ValidF5Word p4.1 ∧ ValidF5Word p4.2 ∧
        proj5Key m1 ql qh = minKey5 (minKey5 p1 p2) (minKey5 p3 p4) ∧
        (∀ x : Fin 32, nib5 p1.1 p1.2 x.val = (qbar ql qh x).val) ∧
        (∀ x : Fin 32, nib5 p2.1 p2.2 x.val = ((2 : Fin 5) * qbar ql qh x).val) ∧
        (∀ x : Fin 32, nib5 p3.1 p3.2 x.val = ((4 : Fin 5) * qbar ql qh x).val) ∧
        (∀ x : Fin 32, nib5 p4.1 p4.2 x.val = ((3 : Fin 5) * qbar ql qh x).val) := by
    intro ql qh hql hqh
    have hgen : ∀ (l1 h1 : Nat), ValidF5Word l1 → ValidF5Word h1 →
        (∀ x : Fin 32, nib5 l1 h1 x.val = (qbar ql qh x).val) →
        let l2 := mod5Fast (Nat.mul 2 l1); let h2 := mod5Fast (Nat.mul 2 h1)
        let l3 := mod5Fast (Nat.mul 2 l2); let h3 := mod5Fast (Nat.mul 2 h2)
        let l4 := mod5Fast (Nat.mul 2 l3); let h4 := mod5Fast (Nat.mul 2 h3)
        ∃ p1 p2 p3 p4 : Nat × Nat,
          ValidF5Word p1.1 ∧ ValidF5Word p1.2 ∧ ValidF5Word p2.1 ∧ ValidF5Word p2.2 ∧
          ValidF5Word p3.1 ∧ ValidF5Word p3.2 ∧ ValidF5Word p4.1 ∧ ValidF5Word p4.2 ∧
          minKey5 (minKey5 (l1, h1) (l2, h2)) (minKey5 (l3, h3) (l4, h4)) =
            minKey5 (minKey5 p1 p2) (minKey5 p3 p4) ∧
          (∀ x : Fin 32, nib5 p1.1 p1.2 x.val = (qbar ql qh x).val) ∧
          (∀ x : Fin 32, nib5 p2.1 p2.2 x.val = ((2 : Fin 5) * qbar ql qh x).val) ∧
          (∀ x : Fin 32, nib5 p3.1 p3.2 x.val = ((4 : Fin 5) * qbar ql qh x).val) ∧
          (∀ x : Fin 32, nib5 p4.1 p4.2 x.val = ((3 : Fin 5) * qbar ql qh x).val) := by
      intro l1 h1 hl1 hh1 hn1 l2 h2 l3 h3 l4 h4
      obtain ⟨hl2, hh2, hn2⟩ := dblMod5_pair_spec hl1 hh1
      obtain ⟨hl3, hh3, hn3⟩ := dblMod5_pair_spec hl2 hh2
      obtain ⟨hl4, hh4, hn4⟩ := dblMod5_pair_spec hl3 hh3
      refine ⟨(l1, h1), (l2, h2), (l3, h3), (l4, h4), hl1, hh1, hl2, hh2, hl3, hh3, hl4, hh4, rfl, hn1, ?_, ?_, ?_⟩
      · intro x; dsimp only [l2, h2]; rw [hn2 x, hn1 x]; exact (by decide : ∀ a : Fin 5, (2 * a.val) % 5 = ((2 : Fin 5) * a).val) _
      · intro x; dsimp only [l3, h3, l2, h2]; rw [hn3 x, hn2 x, hn1 x]; exact (by decide : ∀ a : Fin 5, (2 * ((2 * a.val) % 5)) % 5 = ((4 : Fin 5) * a).val) _
      · intro x; dsimp only [l4, h4, l3, h3, l2, h2]; rw [hn4 x, hn3 x, hn2 x, hn1 x]; exact (by decide : ∀ a : Fin 5, (2 * ((2 * ((2 * a.val) % 5)) % 5)) % 5 = ((3 : Fin 5) * a).val) _
    obtain ⟨hl1, hh1, hn1⟩ := hstep1 ql qh hql hqh
    dsimp only [proj5Key]
    exact hgen _ _ hl1 hh1 hn1
  constructor
  · intro ql qh hql hqh hz
    obtain ⟨p1, p2, p3, p4, v1l, v1h, v2l, v2h, v3l, v3h, v4l, v4h, hpk, n1, n2, n3, n4⟩ := hproj_quad ql qh hql hqh
    have hV0 : ValidF5Word 0 := ⟨by decide, fun _ _ => by dsimp only [nibFast]; simp⟩
    have hn0 : ∀ x : Fin 32, nib5 0 0 x.val = 0 := fun x => by dsimp only [nib5, nibFast]; cases Nat.ble 16 x.val <;> simp
    have e1 : p1 = (0, 0) := hpair_eq _ _ 0 0 v1l v1h hV0 hV0 (fun x => by rw [n1 x, hz x, hn0 x]; rfl)
    have e2 : p2 = (0, 0) := hpair_eq _ _ 0 0 v2l v2h hV0 hV0 (fun x => by rw [n2 x, hz x, hn0 x]; rfl)
    have e3 : p3 = (0, 0) := hpair_eq _ _ 0 0 v3l v3h hV0 hV0 (fun x => by rw [n3 x, hz x, hn0 x]; rfl)
    have e4 : p4 = (0, 0) := hpair_eq _ _ 0 0 v4l v4h hV0 hV0 (fun x => by rw [n4 x, hz x, hn0 x]; rfl)
    rw [hpk, e1, e2, e3, e4]; rfl
  · intro ql1 qh1 ql2 qh2 hql1 hqh1 hql2 hqh2 α hα hsc
    obtain ⟨a1, a2, a3, a4, va1l, va1h, va2l, va2h, va3l, va3h, va4l, va4h, hpka, na1, na2, na3, na4⟩ := hproj_quad ql1 qh1 hql1 hqh1
    obtain ⟨b1, b2, b3, b4, vb1l, vb1h, vb2l, vb2h, vb3l, vb3h, vb4l, vb4h, hpkb, nb1, nb2, nb3, nb4⟩ := hproj_quad ql2 qh2 hql2 hqh2
    rw [hpka, hpkb]
    have hα4 : α = 1 ∨ α = 2 ∨ α = 4 ∨ α = 3 := by
      have h5 : ∀ a : Fin 5, a ≠ 0 → a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 3 := by decide
      exact h5 α hα
    rcases hα4 with rfl | rfl | rfl | rfl
    · have e1 : b1 = a1 := hpair_eq _ _ _ _ vb1l vb1h va1l va1h (fun x => by rw [nb1 x, na1 x, hsc x]; exact congrArg Fin.val ((by decide : ∀ u : Fin 5, (1 : Fin 5) * u = u) _))
      have e2 : b2 = a2 := hpair_eq _ _ _ _ vb2l vb2h va2l va2h (fun x => by rw [nb2 x, na2 x, hsc x]; exact congrArg Fin.val ((by decide : ∀ u : Fin 5, (2 : Fin 5) * ((1 : Fin 5) * u) = 2 * u) _))
      have e3 : b3 = a3 := hpair_eq _ _ _ _ vb3l vb3h va3l va3h (fun x => by rw [nb3 x, na3 x, hsc x]; exact congrArg Fin.val ((by decide : ∀ u : Fin 5, (4 : Fin 5) * ((1 : Fin 5) * u) = 4 * u) _))
      have e4 : b4 = a4 := hpair_eq _ _ _ _ vb4l vb4h va4l va4h (fun x => by rw [nb4 x, na4 x, hsc x]; exact congrArg Fin.val ((by decide : ∀ u : Fin 5, (3 : Fin 5) * ((1 : Fin 5) * u) = 3 * u) _))
      rw [e1, e2, e3, e4]
    · have e1 : b1 = a2 := hpair_eq _ _ _ _ vb1l vb1h va2l va2h (fun x => by rw [nb1 x, na2 x, hsc x])
      have e2 : b2 = a3 := hpair_eq _ _ _ _ vb2l vb2h va3l va3h (fun x => by rw [nb2 x, na3 x, hsc x]; exact congrArg Fin.val ((by decide : ∀ u : Fin 5, (2 : Fin 5) * ((2 : Fin 5) * u) = 4 * u) _))
      have e3 : b3 = a4 := hpair_eq _ _ _ _ vb3l vb3h va4l va4h (fun x => by rw [nb3 x, na4 x, hsc x]; exact congrArg Fin.val ((by decide : ∀ u : Fin 5, (4 : Fin 5) * ((2 : Fin 5) * u) = 3 * u) _))
      have e4 : b4 = a1 := hpair_eq _ _ _ _ vb4l vb4h va1l va1h (fun x => by rw [nb4 x, na1 x, hsc x]; exact congrArg Fin.val ((by decide : ∀ u : Fin 5, (3 : Fin 5) * ((2 : Fin 5) * u) = u) _))
      rw [e1, e2, e3, e4]; exact minKey5_perm a1 a2 a3 a4
    · have e1 : b1 = a3 := hpair_eq _ _ _ _ vb1l vb1h va3l va3h (fun x => by rw [nb1 x, na3 x, hsc x])
      have e2 : b2 = a4 := hpair_eq _ _ _ _ vb2l vb2h va4l va4h (fun x => by rw [nb2 x, na4 x, hsc x]; exact congrArg Fin.val ((by decide : ∀ u : Fin 5, (2 : Fin 5) * ((4 : Fin 5) * u) = 3 * u) _))
      have e3 : b3 = a1 := hpair_eq _ _ _ _ vb3l vb3h va1l va1h (fun x => by rw [nb3 x, na1 x, hsc x]; exact congrArg Fin.val ((by decide : ∀ u : Fin 5, (4 : Fin 5) * ((4 : Fin 5) * u) = u) _))
      have e4 : b4 = a2 := hpair_eq _ _ _ _ vb4l vb4h va2l va2h (fun x => by rw [nb4 x, na2 x, hsc x]; exact congrArg Fin.val ((by decide : ∀ u : Fin 5, (3 : Fin 5) * ((4 : Fin 5) * u) = 2 * u) _))
      rw [e1, e2, e3, e4]; exact minKey5_comm (minKey5 a1 a2) (minKey5 a3 a4)
    · have e1 : b1 = a4 := hpair_eq _ _ _ _ vb1l vb1h va4l va4h (fun x => by rw [nb1 x, na4 x, hsc x])
      have e2 : b2 = a1 := hpair_eq _ _ _ _ vb2l vb2h va1l va1h (fun x => by rw [nb2 x, na1 x, hsc x]; exact congrArg Fin.val ((by decide : ∀ u : Fin 5, (2 : Fin 5) * ((3 : Fin 5) * u) = u) _))
      have e3 : b3 = a2 := hpair_eq _ _ _ _ vb3l vb3h va2l va2h (fun x => by rw [nb3 x, na2 x, hsc x]; exact congrArg Fin.val ((by decide : ∀ u : Fin 5, (4 : Fin 5) * ((3 : Fin 5) * u) = 2 * u) _))
      have e4 : b4 = a3 := hpair_eq _ _ _ _ vb4l vb4h va3l va3h (fun x => by rw [nb4 x, na3 x, hsc x]; exact congrArg Fin.val ((by decide : ∀ u : Fin 5, (3 : Fin 5) * ((3 : Fin 5) * u) = 4 * u) _))
      rw [e1, e2, e3, e4]; exact (minKey5_perm a4 a1 a2 a3).symm

-- ============================================================================
-- 4. THEOREM 2 (`stabilizerRankT5_ge_5`) & THEOREM 4 (`stabilizerRankT6_ge_5`)
-- ============================================================================

private theorem zi_mul_nz5 {a b : Zi} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  have h1 : a1 * b1 - a2 * b2 = 0 := congrArg Zi.re h
  have h2 : a1 * b2 + a2 * b1 = 0 := congrArg Zi.im h
  have hnorm : (a1 * a1 + a2 * a2) * (b1 * b1 + b2 * b2) =
      (a1 * b1 - a2 * b2) * (a1 * b1 - a2 * b2) + (a1 * b2 + a2 * b1) * (a1 * b2 + a2 * b1) := by
    have e1 : (a1 * a1 + a2 * a2) * (b1 * b1 + b2 * b2) =
        a1 * a1 * (b1 * b1) + a1 * a1 * (b2 * b2) + a2 * a2 * (b1 * b1) + a2 * a2 * (b2 * b2) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have e2 : (a1 * b1 - a2 * b2) * (a1 * b1 - a2 * b2) =
        a1 * a1 * (b1 * b1) - 2 * (a1 * b1 * (a2 * b2)) + a2 * a2 * (b2 * b2) := by
      have c1 : a1 * b1 * (a1 * b1) = a1 * a1 * (b1 * b1) := by
        rw [Int.mul_assoc, ← Int.mul_assoc b1 a1 b1, Int.mul_comm b1 a1, Int.mul_assoc a1 b1 b1, ← Int.mul_assoc]
      have c2 : a2 * b2 * (a2 * b2) = a2 * a2 * (b2 * b2) := by
        rw [Int.mul_assoc, ← Int.mul_assoc b2 a2 b2, Int.mul_comm b2 a2, Int.mul_assoc a2 b2 b2, ← Int.mul_assoc]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, c1, c2, Int.mul_comm (a2 * b2) (a1 * b1)]
      omega
    have e3 : (a1 * b2 + a2 * b1) * (a1 * b2 + a2 * b1) =
        a1 * a1 * (b2 * b2) + 2 * (a1 * b1 * (a2 * b2)) + a2 * a2 * (b1 * b1) := by
      have c1 : a1 * b2 * (a1 * b2) = a1 * a1 * (b2 * b2) := by
        rw [Int.mul_assoc, ← Int.mul_assoc b2 a1 b2, Int.mul_comm b2 a1, Int.mul_assoc a1 b2 b2, ← Int.mul_assoc]
      have c2 : a2 * b1 * (a2 * b1) = a2 * a2 * (b1 * b1) := by
        rw [Int.mul_assoc, ← Int.mul_assoc b1 a2 b1, Int.mul_comm b1 a2, Int.mul_assoc a2 b1 b1, ← Int.mul_assoc]
      have c3 : a1 * b2 * (a2 * b1) = a1 * b1 * (a2 * b2) := by
        rw [Int.mul_assoc, ← Int.mul_assoc b2 a2 b1, Int.mul_comm b2 a2, Int.mul_assoc a2 b2 b1,
            Int.mul_comm b2 b1, ← Int.mul_assoc a2 b1 b2, Int.mul_comm a2 b1,
            Int.mul_assoc b1 a2 b2, ← Int.mul_assoc]
      rw [Int.add_mul, Int.mul_add, Int.mul_add, c1, c2, Int.mul_comm (a2 * b1) (a1 * b2), c3]
      omega
    rw [e1, e2, e3]; omega
  rw [h1, h2] at hnorm
  have hsq : ∀ z : Int, 0 ≤ z * z := fun z => by
    cases z with
    | ofNat n => exact Int.natCast_nonneg (n * n)
    | negSucc n =>
      have : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
        change (-(↑(n + 1) : Int)) * (-(↑(n + 1) : Int)) = ↑((n + 1) * (n + 1))
        rw [Int.neg_mul_neg]; rfl
      rw [this]; exact Int.natCast_nonneg _
  rcases Int.mul_eq_zero.mp hnorm with ha0 | hb0
  · have : a1 = 0 ∧ a2 = 0 := by
      have s1 : 0 ≤ a1 * a1 := hsq a1
      have s2 : 0 ≤ a2 * a2 := hsq a2
      have z1 : a1 * a1 = 0 := by omega
      have z2 : a2 * a2 = 0 := by omega
      exact ⟨(Int.mul_eq_zero.mp z1).elim id id, (Int.mul_eq_zero.mp z2).elim id id⟩
    exact ha (by rw [this.1, this.2]; rfl)
  · have : b1 = 0 ∧ b2 = 0 := by
      have s1 : 0 ≤ b1 * b1 := hsq b1
      have s2 : 0 ≤ b2 * b2 := hsq b2
      have z1 : b1 * b1 = 0 := by omega
      have z2 : b2 * b2 = 0 := by omega
      exact ⟨(Int.mul_eq_zero.mp z1).elim id id, (Int.mul_eq_zero.mp z2).elim id id⟩
    exact hb (by rw [this.1, this.2]; rfl)

/-- Any 3-term linear dependence among `s1..s4` in a 5-qubit rank-4 Zi-split
    contradicts `scaled_rank3_impossible` on the `<0|_4` slice (where all 4 slices are
    4-qubit stabilizer states!). -/
private theorem rank4_split5_dep_impossible
    (s1 s2 s3 s4 : Fin 32 → Zi)
    (hs1 : IsStabilizerState4 (fun x => s1 (embed4to5 ⟨4, by decide⟩ false x)))
    (hs2 : IsStabilizerState4 (fun x => s2 (embed4to5 ⟨4, by decide⟩ false x)))
    (hs3 : IsStabilizerState4 (fun x => s3 (embed4to5 ⟨4, by decide⟩ false x)))
    (hs4 : IsStabilizerState4 (fun x => s4 (embed4to5 ⟨4, by decide⟩ false x)))
    (D A1 A2 A3 A4 B1 B2 B3 B4 : Zi) (hD : D ≠ 0)
    (hA : ∀ x : Fin 32, A1 * s1 x + A2 * s2 x + A3 * s3 x + A4 * s4 x = D * E5 x)
    (hB : ∀ x : Fin 32, B1 * s1 x + B2 * s2 x + B3 * s3 x + B4 * s4 x = D * O5 x)
    (k1 k2 k3 k4 : Zi) (hk : k1 ≠ 0 ∨ k2 ≠ 0 ∨ k3 ≠ 0 ∨ k4 ≠ 0)
    (hdep : ∀ x : Fin 32, k1 * s1 x + k2 * s2 x + k3 * s3 x + k4 * s4 x = 0) : False := by
  let e := embed4to5 ⟨4, by decide⟩ false
  exact scaled_rank4_dep_impossible (fun x => s1 (e x)) (fun x => s2 (e x)) (fun x => s3 (e x)) (fun x => s4 (e x))
    hs1 hs2 hs3 hs4
    ⟨D, A1, A2, A3, A4, B1, B2, B3, B4, hD,
      fun x => by rw [← E5_embed4to5_false ⟨4, by decide⟩ x]; exact hA (e x),
      fun x => by rw [← O5_embed4to5_false ⟨4, by decide⟩ x]; exact hB (e x)⟩
    k1 k2 k3 k4 hk (fun x => hdep (e x))

/-- Unfold `checkPeel5` once without ever reducing `proj5Key` or `owner5`. -/
private theorem checkPeel5_elim {m1 m2 : Nat} (h : checkPeel5 m1 m2 = true) :
    proj5Key m1 (s5Q30Lo m2) (s5Q30Hi m2) ≠ (0, 0) ∧
    (Nat.ble 256 (owner5 m1 (proj5Key m1 (s5Q30Lo m2) (s5Q30Hi m2))) = true →
      let b1 := pen5Tab (Nat.sub (owner5 m1 (proj5Key m1 (s5Q30Lo m2) (s5Q30Hi m2))) 256)
      checkZi32Span2Packed (s5Lo m2) (s5Hi m2) (s5Lo m1) (s5Hi m1) (s5Lo b1) (s5Hi b1) (wit5 m1 m2) = true) ∧
    (Nat.ble 256 (owner5 m1 (proj5Key m1 (s5Q30Lo m2) (s5Q30Hi m2))) = false →
      Nat.ble 192 (owner5 m1 (proj5Key m1 (s5Q30Lo m2) (s5Q30Hi m2))) = true →
      let pr := pairs5Tab (Nat.sub (owner5 m1 (proj5Key m1 (s5Q30Lo m2) (s5Q30Hi m2))) 192)
      Nat.land pr 255 = m2 ∨ Nat.shiftRight pr 8 = m2) ∧
    (Nat.ble 256 (owner5 m1 (proj5Key m1 (s5Q30Lo m2) (s5Q30Hi m2))) = false →
      Nat.ble 192 (owner5 m1 (proj5Key m1 (s5Q30Lo m2) (s5Q30Hi m2))) = false →
      owner5 m1 (proj5Key m1 (s5Q30Lo m2) (s5Q30Hi m2)) = m2) := by
  have hgen : ∀ (k : Nat × Nat) (w : Nat),
      (if Nat.beq k.1 0 && Nat.beq k.2 0 then false else
        if Nat.ble 256 w then
          let b1 := pen5Tab (Nat.sub w 256)
          checkZi32Span2Packed (s5Lo m2) (s5Hi m2) (s5Lo m1) (s5Hi m1) (s5Lo b1) (s5Hi b1) (wit5 m1 m2)
        else if Nat.ble 192 w then
          let pr := pairs5Tab (Nat.sub w 192)
          Nat.beq (Nat.land pr 255) m2 || Nat.beq (Nat.shiftRight pr 8) m2
        else Nat.beq w m2) = true →
      k ≠ (0, 0) ∧
      (Nat.ble 256 w = true →
        let b1 := pen5Tab (Nat.sub w 256)
        checkZi32Span2Packed (s5Lo m2) (s5Hi m2) (s5Lo m1) (s5Hi m1) (s5Lo b1) (s5Hi b1) (wit5 m1 m2) = true) ∧
      (Nat.ble 256 w = false → Nat.ble 192 w = true →
        let pr := pairs5Tab (Nat.sub w 192)
        Nat.land pr 255 = m2 ∨ Nat.shiftRight pr 8 = m2) ∧
      (Nat.ble 256 w = false → Nat.ble 192 w = false → w = m2) := by
    intro k w h0
    have hk0 : (Nat.beq k.1 0 && Nat.beq k.2 0) = false := by
      cases hb : (Nat.beq k.1 0 && Nat.beq k.2 0)
      · rfl
      · rw [hb] at h0; cases h0
    rw [hk0] at h0
    dsimp only [ite_false] at h0
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hz
      rw [hz] at hk0; cases hk0
    · intro h256
      rw [h256] at h0; exact h0
    · intro h256 h192
      rw [h256, h192] at h0
      rcases Bool.or_eq_true_iff.mp h0 with ha | hb
      · exact Or.inl (Nat.eq_of_beq_eq_true ha)
      · exact Or.inr (Nat.eq_of_beq_eq_true hb)
    · intro h256 h192
      rw [h256, h192] at h0
      exact Nat.eq_of_beq_eq_true h0
  exact hgen (proj5Key m1 (s5Q30Lo m2) (s5Q30Hi m2)) (owner5 m1 (proj5Key m1 (s5Q30Lo m2) (s5Q30Hi m2))) h

/-- Core 5-qubit refutation once `s1..s4` are in `S5_192` with `m1` minimal (`m1 < m2, m3, m4`). -/
private theorem s5_192_sorted_impossible
    (s1 s2 s3 s4 : Fin 32 → Zi)
    (hs1 : IsStabilizerState4 (fun x => s1 (embed4to5 ⟨4, by decide⟩ false x)))
    (hs2 : IsStabilizerState4 (fun x => s2 (embed4to5 ⟨4, by decide⟩ false x)))
    (hs3 : IsStabilizerState4 (fun x => s3 (embed4to5 ⟨4, by decide⟩ false x)))
    (hs4 : IsStabilizerState4 (fun x => s4 (embed4to5 ⟨4, by decide⟩ false x)))
    (m1 m2 m3 m4 : Nat) (hm1 : m1 < 192) (hm2 : m2 < 192) (hm3 : m3 < 192) (hm4 : m4 < 192)
    (h12 : m1 < m2) (h13 : m1 < m3) (h14 : m1 < m4)
    (h23 : m2 ≠ m3) (h24 : m2 ≠ m4) (h34 : m3 ≠ m4)
    (p1 p2 p3 p4 : Nat) (_hp1 : p1 < 4) (hp2 : p2 < 4) (hp3 : p3 < 4) (hp4 : p4 < 4)
    (hq1 : ∀ y, s1 y = iPow p1 * word5ToZi (s5Lo m1) (s5Hi m1) y)
    (hq2 : ∀ y, s2 y = iPow p2 * word5ToZi (s5Lo m2) (s5Hi m2) y)
    (hq3 : ∀ y, s3 y = iPow p3 * word5ToZi (s5Lo m3) (s5Hi m3) y)
    (hq4 : ∀ y, s4 y = iPow p4 * word5ToZi (s5Lo m4) (s5Hi m4) y)
    (D A1 A2 A3 A4 B1 B2 B3 B4 : Zi) (hD : D ≠ 0)
    (hA : ∀ x : Fin 32, A1 * s1 x + A2 * s2 x + A3 * s3 x + A4 * s4 x = D * E5 x)
    (hB : ∀ x : Fin 32, B1 * s1 x + B2 * s2 x + B3 * s3 x + B4 * s4 x = D * O5 x) : False := by
  let u1 := word5ToZi (s5Lo m1) (s5Hi m1)
  let u2 := word5ToZi (s5Lo m2) (s5Hi m2)
  let u3 := word5ToZi (s5Lo m3) (s5Hi m3)
  let u4 := word5ToZi (s5Lo m4) (s5Hi m4)
  have mv : ∀ a b c : Zi, a * (b * c) = b * (a * c) := fun a b c => by rw [← Zi.mul_assoc, Zi.mul_comm a b, Zi.mul_assoc]
  have hAu : ∀ x : Fin 32, (A1 * iPow p1) * (invDiag5 x * u1 x) + (A2 * iPow p2) * (invDiag5 x * u2 x) +
      (A3 * iPow p3) * (invDiag5 x * u3 x) + (A4 * iPow p4) * (invDiag5 x * u4 x) = D * evenZi5 x := by
    intro x; have hx := congrArg (fun z => invDiag5 x * z) (hA x)
    rw [hq1 x, hq2 x, hq3 x, hq4 x, Zi.mul_add, Zi.mul_add, Zi.mul_add,
        mv _ A1, mv _ A2, mv _ A3, mv _ A4, mv _ D, invDiag5_mul_E5 x,
        mv _ (iPow p1), mv _ (iPow p2), mv _ (iPow p3), mv _ (iPow p4),
        ← Zi.mul_assoc A1, ← Zi.mul_assoc A2, ← Zi.mul_assoc A3, ← Zi.mul_assoc A4] at hx
    exact hx
  have hBu : ∀ x : Fin 32, (B1 * iPow p1) * (invDiag5 x * u1 x) + (B2 * iPow p2) * (invDiag5 x * u2 x) +
      (B3 * iPow p3) * (invDiag5 x * u3 x) + (B4 * iPow p4) * (invDiag5 x * u4 x) = D * oddZi5 x := by
    intro x; have hx := congrArg (fun z => invDiag5 x * z) (hB x)
    rw [hq1 x, hq2 x, hq3 x, hq4 x, Zi.mul_add, Zi.mul_add, Zi.mul_add,
        mv _ B1, mv _ B2, mv _ B3, mv _ B4, mv _ D, invDiag5_mul_O5 x,
        mv _ (iPow p1), mv _ (iPow p2), mv _ (iPow p3), mv _ (iPow p4),
        ← Zi.mul_assoc B1, ← Zi.mul_assoc B2, ← Zi.mul_assoc B3, ← Zi.mul_assoc B4] at hx
    exact hx
  obtain ⟨hpiv_nz, hpiv32, _⟩ := checkAddTbl5_sound hm1
  have hq30_eq : ∀ m (hm : m < 192) (x : Fin 32),
      nib5 (s5Q30Lo m) (s5Q30Hi m) x.val = (Zi.phi (q5Zi (word5ToZi (s5Lo m) (s5Hi m)) x)).val := by
    intro m hm x
    have hq := checkRange_get s5_q30_ok (by omega) hm
    obtain ⟨hl, hh⟩ := Bool.and_eq_true_iff.mp hq
    rw [Nat.eq_of_beq_eq_true hl, Nat.eq_of_beq_eq_true hh]
    have hVm := s5_tables_valid hm
    exact (toQ30Fast_nib hVm.1 hVm.2.1).2.2 x
  let pivF : Fin 32 := ⟨piv5 m1, hpiv32⟩
  have hpiv_phi : Zi.phi (q5Zi u1 pivF) ≠ 0 := by
    intro hz; apply hpiv_nz; rw [hq30_eq m1 hm1 pivF, hz]; rfl
  have hplane := zi_split4_to_f5_plane (by decide : 2 ≤ 32) evenZi5 oddZi5
    (fun x => invDiag5 x * u1 x) (fun x => invDiag5 x * u2 x)
    (fun x => invDiag5 x * u3 x) (fun x => invDiag5 x * u4 x)
    evenZi5_0 oddZi5_0 evenZi5_1 oddZi5_1
    (quotVecZi5 evenZi5 oddZi5)
    (fun c1 c2 c3 c4 d h => q5Zi_kills_A c1 c2 c3 c4 d _ _ _ _ h)
    (fun c1 c2 c3 c4 d h => q5Zi_kills_B c1 c2 c3 c4 d _ _ _ _ h)
    D (A1 * iPow p1) (A2 * iPow p2) (A3 * iPow p3) (A4 * iPow p4)
    (B1 * iPow p1) (B2 * iPow p2) (B3 * iPow p3) (B4 * iPow p4)
    hD hAu hBu pivF hpiv_phi
  obtain ⟨hproj0, hprojEq⟩ := proj5Key_sound hm1
  have hqbar_eq : ∀ m (hm : m < 192) (x : Fin 32),
      (⟨nib5 (s5Q30Lo m) (s5Q30Hi m) x.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) -
        ⟨nib5 (s5Q30Lo m) (s5Q30Hi m) (piv5 m1) % 5, Nat.mod_lt _ (by decide)⟩ *
        invFin5 ⟨nib5 (s5Q30Lo m1) (s5Q30Hi m1) (piv5 m1) % 5, Nat.mod_lt _ (by decide)⟩ *
        ⟨nib5 (s5Q30Lo m1) (s5Q30Hi m1) x.val % 5, Nat.mod_lt _ (by decide)⟩ =
      Zi.phi (q5Zi (word5ToZi (s5Lo m) (s5Hi m)) x) -
        Zi.phi (q5Zi (word5ToZi (s5Lo m) (s5Hi m)) pivF) * invFin5 (Zi.phi (q5Zi u1 pivF)) * Zi.phi (q5Zi u1 x) := by
    intro m hm x
    have h1 : (⟨nib5 (s5Q30Lo m) (s5Q30Hi m) x.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
        Zi.phi (q5Zi (word5ToZi (s5Lo m) (s5Hi m)) x) :=
      Fin.ext (by rw [hq30_eq m hm x]; exact Nat.mod_eq_of_lt (Zi.phi _).isLt)
    have h2 : (⟨nib5 (s5Q30Lo m) (s5Q30Hi m) (piv5 m1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
        Zi.phi (q5Zi (word5ToZi (s5Lo m) (s5Hi m)) pivF) :=
      Fin.ext (by rw [hq30_eq m hm pivF]; exact Nat.mod_eq_of_lt (Zi.phi _).isLt)
    have h3 : (⟨nib5 (s5Q30Lo m1) (s5Q30Hi m1) (piv5 m1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
        Zi.phi (q5Zi u1 pivF) :=
      Fin.ext (by rw [hq30_eq m1 hm1 pivF]; exact Nat.mod_eq_of_lt (Zi.phi _).isLt)
    have h4 : (⟨nib5 (s5Q30Lo m1) (s5Q30Hi m1) x.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
        Zi.phi (q5Zi u1 x) :=
      Fin.ext (by rw [hq30_eq m1 hm1 x]; exact Nat.mod_eq_of_lt (Zi.phi _).isLt)
    rw [h1, h2, h3, h4]
  have hrow := checkRange_get s5_peel_ok (by omega) hm1
  have hpeel : ∀ m, m1 < m → m < 192 → checkPeel5 m1 m = true := fun m hgt hlt =>
    checkRange_get hrow (by change m1 + 1 ≤ m; omega) (by change m < (m1 + 1) + (191 - m1); omega)
  have hV2 := s5_tables_valid hm2
  have hV3 := s5_tables_valid hm3
  have hV4 := s5_tables_valid hm4
  have hknz : ∀ m, m1 < m → m < 192 → proj5Key m1 (s5Q30Lo m) (s5Q30Hi m) ≠ (0, 0) :=
    fun m hgt hlt => (checkPeel5_elim (hpeel m hgt hlt)).1
  rcases hplane with hz2 | hz3 | hz4 | ⟨α, β, hα, hβ, h32, h42⟩
  · exact hknz m2 h12 hm2 (hproj0 _ _ hV2.2.2.1 hV2.2.2.2.1 (fun x => by dsimp only; rw [hqbar_eq m2 hm2 x]; exact hz2 x))
  · exact hknz m3 h13 hm3 (hproj0 _ _ hV3.2.2.1 hV3.2.2.2.1 (fun x => by dsimp only; rw [hqbar_eq m3 hm3 x]; exact hz3 x))
  · exact hknz m4 h14 hm4 (hproj0 _ _ hV4.2.2.1 hV4.2.2.2.1 (fun x => by dsimp only; rw [hqbar_eq m4 hm4 x]; exact hz4 x))
  · have hk23 : proj5Key m1 (s5Q30Lo m2) (s5Q30Hi m2) = proj5Key m1 (s5Q30Lo m3) (s5Q30Hi m3) :=
      hprojEq _ _ _ _ hV2.2.2.1 hV2.2.2.2.1 hV3.2.2.1 hV3.2.2.2.1 α hα
        (fun x => by dsimp only; rw [hqbar_eq m3 hm3 x, hqbar_eq m2 hm2 x]; exact h32 x)
    have hk24 : proj5Key m1 (s5Q30Lo m2) (s5Q30Hi m2) = proj5Key m1 (s5Q30Lo m4) (s5Q30Hi m4) :=
      hprojEq _ _ _ _ hV2.2.2.1 hV2.2.2.2.1 hV4.2.2.1 hV4.2.2.2.1 β hβ
        (fun x => by dsimp only; rw [hqbar_eq m4 hm4 x, hqbar_eq m2 hm2 x]; exact h42 x)
    obtain ⟨_, hp2_256, hp2_192, hp2_lt⟩ := checkPeel5_elim (hpeel m2 h12 hm2)
    obtain ⟨_, hp3_256, hp3_192, hp3_lt⟩ := checkPeel5_elim (hpeel m3 h13 hm3)
    obtain ⟨_, hp4_256, hp4_192, _⟩ := checkPeel5_elim (hpeel m4 h14 hm4)
    rw [← hk23] at hp3_256 hp3_192 hp3_lt
    rw [← hk24] at hp4_256 hp4_192
    have hdisp : ∀ (w : Nat),
        (Nat.ble 256 w = true →
          let b1 := pen5Tab (Nat.sub w 256)
          checkZi32Span2Packed (s5Lo m2) (s5Hi m2) (s5Lo m1) (s5Hi m1) (s5Lo b1) (s5Hi b1) (wit5 m1 m2) = true) →
        (Nat.ble 256 w = true →
          let b1 := pen5Tab (Nat.sub w 256)
          checkZi32Span2Packed (s5Lo m3) (s5Hi m3) (s5Lo m1) (s5Hi m1) (s5Lo b1) (s5Hi b1) (wit5 m1 m3) = true) →
        (Nat.ble 256 w = true →
          let b1 := pen5Tab (Nat.sub w 256)
          checkZi32Span2Packed (s5Lo m4) (s5Hi m4) (s5Lo m1) (s5Hi m1) (s5Lo b1) (s5Hi b1) (wit5 m1 m4) = true) →
        (Nat.ble 256 w = false → Nat.ble 192 w = true →
          let pr := pairs5Tab (Nat.sub w 192)
          Nat.land pr 255 = m2 ∨ Nat.shiftRight pr 8 = m2) →
        (Nat.ble 256 w = false → Nat.ble 192 w = true →
          let pr := pairs5Tab (Nat.sub w 192)
          Nat.land pr 255 = m3 ∨ Nat.shiftRight pr 8 = m3) →
        (Nat.ble 256 w = false → Nat.ble 192 w = true →
          let pr := pairs5Tab (Nat.sub w 192)
          Nat.land pr 255 = m4 ∨ Nat.shiftRight pr 8 = m4) →
        (Nat.ble 256 w = false → Nat.ble 192 w = false → w = m2) →
        (Nat.ble 256 w = false → Nat.ble 192 w = false → w = m3) →
        False := by
      intro w q2_256 q3_256 q4_256 q2_192 q3_192 q4_192 q2_lt q3_lt
      cases hw256 : Nat.ble 256 w with
      | false =>
        cases hw192 : Nat.ble 192 w with
        | false =>
          exact h23 ((q2_lt hw256 hw192).symm.trans (q3_lt hw256 hw192))
        | true =>
          rcases q2_192 hw256 hw192 with h2a | h2b <;>
          rcases q3_192 hw256 hw192 with h3a | h3b <;>
          rcases q4_192 hw256 hw192 with h4a | h4b
          · exact h23 (h2a.symm.trans h3a)
          · exact h23 (h2a.symm.trans h3a)
          · exact h24 (h2a.symm.trans h4a)
          · exact h34 (h3b.symm.trans h4b)
          · exact h34 (h3a.symm.trans h4a)
          · exact h24 (h2b.symm.trans h4b)
          · exact h23 (h2b.symm.trans h3b)
          · exact h23 (h2b.symm.trans h3b)
      | true =>
        obtain ⟨d2, c20, c21, hd2, hsp2⟩ := checkZi32Span2Packed_sound (q2_256 hw256)
        obtain ⟨d3, c30, c31, hd3, hsp3⟩ := checkZi32Span2Packed_sound (q3_256 hw256)
        obtain ⟨d4, c40, c41, hd4, hsp4⟩ := checkZi32Span2Packed_sound (q4_256 hw256)
        let b1 := pen5Tab (Nat.sub w 256)
        obtain ⟨n2, n3, n4, hn, hdepU⟩ := three_in_span2_dependent u2 u3 u4 u1 (word5ToZi (s5Lo b1) (s5Hi b1))
          d2 d3 d4 c20 c21 c30 c31 c40 c41 hd2 hd3 hd4 hsp2 hsp3 hsp4
        have hneN : ∀ (n : Zi) (p : Nat), p < 4 → n ≠ 0 → n * iPow ((4 - p) % 4) ≠ 0 :=
          fun n p _ hnz => zi_mul_nz5 hnz (iPow_ne_zero5 _)
        refine rank4_split5_dep_impossible s1 s2 s3 s4 hs1 hs2 hs3 hs4 D A1 A2 A3 A4 B1 B2 B3 B4 hD hA hB
          0 (n2 * iPow ((4 - p2) % 4)) (n3 * iPow ((4 - p3) % 4)) (n4 * iPow ((4 - p4) % 4)) ?_ ?_
        · rcases hn with h | h | h
          · exact Or.inr (Or.inl (hneN _ _ hp2 h))
          · exact Or.inr (Or.inr (Or.inl (hneN _ _ hp3 h)))
          · exact Or.inr (Or.inr (Or.inr (hneN _ _ hp4 h)))
        · intro x
          rw [Zi.zero_mul, Zi.zero_add, hq2 x, hq3 x, hq4 x,
              Zi.mul_assoc n2, ← Zi.mul_assoc (iPow ((4 - p2) % 4)), iPow_inv_cancel hp2, Zi.one_mul,
              Zi.mul_assoc n3, ← Zi.mul_assoc (iPow ((4 - p3) % 4)), iPow_inv_cancel hp3, Zi.one_mul,
              Zi.mul_assoc n4, ← Zi.mul_assoc (iPow ((4 - p4) % 4)), iPow_inv_cancel hp4, Zi.one_mul]
          exact hdepU x
    exact hdisp (owner5 m1 (proj5Key m1 (s5Q30Lo m2) (s5Q30Hi m2)))
      hp2_256 hp3_256 hp4_256 hp2_192 hp3_192 hp4_192 hp2_lt hp3_lt

/-- THEOREM 2: `χ(|T⟩^⊗5) ≥ 5` over ANY `Cyclo8Ring R` (in particular `C`). -/
theorem stabilizerRankT5_ge_5 {R : Type} (C : Cyclo8Ring R)
    (s1 s2 s3 s4 : Fin 32 → Zi)
    (h1 : IsStabilizerState5 s1) (h2 : IsStabilizerState5 s2)
    (h3 : IsStabilizerState5 s3) (h4 : IsStabilizerState5 s4)
    (c1 c2 c3 c4 : R)
    (hspan : ∀ x : Fin 32,
      C.add (C.add (C.add (C.mul c1 (C.ofZi (s1 x))) (C.mul c2 (C.ofZi (s2 x))))
                   (C.mul c3 (C.ofZi (s3 x))))
            (C.mul c4 (C.ofZi (s4 x))) =
      C.add (C.ofZi (E5 x)) (C.mul C.zeta8 (C.ofZi (O5 x)))) : False := by
  -- Step 1: Every computational-basis slice `(q, b)` gives a 4-term decomposition of `|T⟩^⊗4`
  --         over `C`, so NO slice of any `s_j` can vanish (else `χ(|T⟩^⊗4) ≤ 3`, contradicting
  --         `stabilizerRankT4_ge_4`), and by Theorem 1 (`fourTermT4_mem_S4`) EVERY slice lies in `S_4`!
  have hslice_span : ∀ (q : Fin 5) (b : Bool),
      ∃ d1 d2 d3 d4 : R, ∀ x : Fin 16,
        C.add (C.add (C.add (C.mul d1 (C.ofZi (s1 (embed4to5 q b x))))
                            (C.mul d2 (C.ofZi (s2 (embed4to5 q b x)))))
                     (C.mul d3 (C.ofZi (s3 (embed4to5 q b x)))))
              (C.mul d4 (C.ofZi (s4 (embed4to5 q b x)))) =
        C.add (C.ofZi (E4 x)) (C.mul C.zeta8 (C.ofZi (O4 x))) := by
    intro q b
    cases b with
    | false =>
      refine ⟨c1, c2, c3, c4, fun x => ?_⟩
      have hx := hspan (embed4to5 q false x)
      rw [E5_embed4to5_false q x, O5_embed4to5_false q x] at hx
      exact hx
    | true =>
      -- Multiply by `α = (-i) * ζ_8` so `α * (i * O4 + ζ_8 * E4) = E4 + ζ_8 * O4`!
      let α := C.mul (C.ofZi (-Zi.I)) C.zeta8
      refine ⟨C.mul α c1, C.mul α c2, C.mul α c3, C.mul α c4, fun x => ?_⟩
      have hx := congrArg (C.mul α) (hspan (embed4to5 q true x))
      rw [E5_embed4to5_true q x, O5_embed4to5_true q x] at hx
      rw [C.mul_add, C.mul_add, C.mul_add, C.mul_add,
          ← C.mul_assoc α c1, ← C.mul_assoc α c2, ← C.mul_assoc α c3, ← C.mul_assoc α c4] at hx
      rw [hx]
      -- Simplify `α * (i * O4) + α * (ζ_8 * E4) = E4 + ζ_8 * O4`:
      have hmi : (-Zi.I) * Zi.I = (1 : Zi) := by decide
      have hterm1 : C.mul α (C.ofZi (Zi.I * O4 x)) = C.mul C.zeta8 (C.ofZi (O4 x)) := by
        dsimp only [α]
        rw [C.ofZi_mul, C.mul_comm (C.ofZi (-Zi.I)) C.zeta8, C.mul_assoc C.zeta8,
            ← C.mul_assoc (C.ofZi (-Zi.I)) (C.ofZi Zi.I), ← C.ofZi_mul, hmi,
            C.ofZi_one, C.mul_comm C.one, C.mul_one]
      have hterm2 : C.mul α (C.mul C.zeta8 (C.ofZi (E4 x))) = C.ofZi (E4 x) := by
        dsimp only [α]
        rw [C.mul_assoc (C.ofZi (-Zi.I)) C.zeta8, ← C.mul_assoc C.zeta8 C.zeta8,
            C.zeta8_sq, ← C.mul_assoc (C.ofZi (-Zi.I)) (C.ofZi Zi.I), ← C.ofZi_mul, hmi,
            C.ofZi_one, C.mul_comm C.one, C.mul_one]
      rw [hterm1, hterm2, C.add_comm]
  have hzero3 : ∀ (t1 t2 t3 t4 : Fin 16 → Zi) (d1 d2 d3 d4 : R),
      (∀ x, t1 x = 0) →
      (IsStabilizerState4 t2 ∨ ∀ x, t2 x = 0) →
      (IsStabilizerState4 t3 ∨ ∀ x, t3 x = 0) →
      (IsStabilizerState4 t4 ∨ ∀ x, t4 x = 0) →
      (∀ x : Fin 16,
        C.add (C.add (C.add (C.mul d1 (C.ofZi (t1 x))) (C.mul d2 (C.ofZi (t2 x))))
                     (C.mul d3 (C.ofZi (t3 x))))
              (C.mul d4 (C.ofZi (t4 x))) =
        C.add (C.ofZi (E4 x)) (C.mul C.zeta8 (C.ofZi (O4 x)))) → False := by
    intro t1 t2 t3 t4 d1 d2 d3 d4 hz1 ht2 ht3 ht4 hsp
    -- Replace any zero `t_j` with dummy `stab1` and coefficient `0`, then apply `stabilizerRankT4_ge_4`!
    have hfix : ∀ (t : Fin 16 → Zi) (d : R), (IsStabilizerState4 t ∨ ∀ x, t x = 0) →
        ∃ (t' : Fin 16 → Zi) (d' : R), IsStabilizerState4 t' ∧
          ∀ x, C.mul d' (C.ofZi (t' x)) = C.mul d (C.ofZi (t x)) := by
      intro t d ht
      rcases ht with hst | hzt
      · exact ⟨t, d, hst, fun _ => rfl⟩
      · exact ⟨stab1, C.zero, stab1_isStab, fun x => by rw [hzt x, C.ofZi_zero, C.mul_zero, C.zero_mul]⟩
    obtain ⟨t2', d2', hs2', he2⟩ := hfix t2 d2 ht2
    obtain ⟨t3', d3', hs3', he3⟩ := hfix t3 d3 ht3
    obtain ⟨t4', d4', hs4', he4⟩ := hfix t4 d4 ht4
    refine stabilizerRankT4_ge_4 C t2' t3' t4' hs2' hs3' hs4' d2' d3' d4' (fun x => ?_)
    rw [he2 x, he3 x, he4 x]
    have hx := hsp x
    rw [hz1 x, C.ofZi_zero, C.mul_zero, C.zero_add] at hx
    exact hx
  have hall_slices : ∀ (q : Fin 5) (b : Bool),
      IsStabilizerState4 (fun x => s1 (embed4to5 q b x)) ∧
      IsStabilizerState4 (fun x => s2 (embed4to5 q b x)) ∧
      IsStabilizerState4 (fun x => s3 (embed4to5 q b x)) ∧
      IsStabilizerState4 (fun x => s4 (embed4to5 q b x)) ∧
      (∃ k < 124, ∃ p < 4, ∀ x, s1 (embed4to5 q b x) = iPow p * wordToZi (orbRay (36596 + k)) x) ∧
      (∃ k < 124, ∃ p < 4, ∀ x, s2 (embed4to5 q b x) = iPow p * wordToZi (orbRay (36596 + k)) x) ∧
      (∃ k < 124, ∃ p < 4, ∀ x, s3 (embed4to5 q b x) = iPow p * wordToZi (orbRay (36596 + k)) x) ∧
      (∃ k < 124, ∃ p < 4, ∀ x, s4 (embed4to5 q b x) = iPow p * wordToZi (orbRay (36596 + k)) x) := by
    intro q b
    obtain ⟨d1, d2, d3, d4, hsp⟩ := hslice_span q b
    have c1' := slice5_is_stab4_or_zero h1 q b
    have c2' := slice5_is_stab4_or_zero h2 q b
    have c3' := slice5_is_stab4_or_zero h3 q b
    have c4' := slice5_is_stab4_or_zero h4 q b
    have hs1 : IsStabilizerState4 (fun x => s1 (embed4to5 q b x)) := by
      rcases c1' with h | hz; · exact h
      · exact False.elim (hzero3 _ _ _ _ d1 d2 d3 d4 hz c2' c3' c4' hsp)
    have hs2 : IsStabilizerState4 (fun x => s2 (embed4to5 q b x)) := by
      rcases c2' with h | hz; · exact h
      · refine False.elim (hzero3 _ _ _ _ d2 d1 d3 d4 hz (Or.inl hs1) c3' c4' (fun x => ?_))
        rw [C.add_comm (C.mul d2 _) (C.mul d1 _)]; exact hsp x
    have hs3 : IsStabilizerState4 (fun x => s3 (embed4to5 q b x)) := by
      rcases c3' with h | hz; · exact h
      · refine False.elim (hzero3 _ _ _ _ d3 d1 d2 d4 hz (Or.inl hs1) (Or.inl hs2) c4' (fun x => ?_))
        have hr : ∀ a b c : R, C.add (C.add c a) b = C.add (C.add a b) c := fun a b c => by
          rw [C.add_comm c a, C.add_assoc, C.add_comm c b, ← C.add_assoc]
        rw [hr (C.mul d1 _) (C.mul d2 _) (C.mul d3 _)]; exact hsp x
    have hs4 : IsStabilizerState4 (fun x => s4 (embed4to5 q b x)) := by
      rcases c4' with h | hz; · exact h
      · refine False.elim (hzero3 _ _ _ _ d4 d1 d2 d3 hz (Or.inl hs1) (Or.inl hs2) (Or.inl hs3) (fun x => ?_))
        have hr : ∀ a b c d : R, C.add (C.add (C.add d a) b) c = C.add (C.add (C.add a b) c) d := fun a b c d => by
          rw [C.add_comm d a, C.add_assoc a d b, C.add_comm d b, ← C.add_assoc a b d,
              C.add_assoc (C.add a b) d c, C.add_comm d c, ← C.add_assoc (C.add a b) c d]
        rw [hr]; exact hsp x
    obtain ⟨m1, m2, m3, m4⟩ := fourTermT4_mem_S4 C _ _ _ _ hs1 hs2 hs3 hs4 d1 d2 d3 d4 hsp
    exact ⟨hs1, hs2, hs3, hs4, m1, m2, m3, m4⟩
  -- Step 2: Collapse all 4 states into `S5_192`!
  obtain ⟨m1, hm1, p1, hp1, hq1⟩ := stab5_allSlices_in_S5_192 (fun q b => (hall_slices q b).2.2.2.2.1)
  obtain ⟨m2, hm2, p2, hp2, hq2⟩ := stab5_allSlices_in_S5_192 (fun q b => (hall_slices q b).2.2.2.2.2.1)
  obtain ⟨m3, hm3, p3, hp3, hq3⟩ := stab5_allSlices_in_S5_192 (fun q b => (hall_slices q b).2.2.2.2.2.2.1)
  obtain ⟨m4, hm4, p4, hp4, hq4⟩ := stab5_allSlices_in_S5_192 (fun q b => (hall_slices q b).2.2.2.2.2.2.2)
  have hs1_0 := (hall_slices ⟨4, by decide⟩ false).1
  have hs2_0 := (hall_slices ⟨4, by decide⟩ false).2.1
  have hs3_0 := (hall_slices ⟨4, by decide⟩ false).2.2.1
  have hs4_0 := (hall_slices ⟨4, by decide⟩ false).2.2.2.1
  -- Step 3: Extract `Zi` split on `Fin 32` via `ring_to_zi_split4`!
  obtain ⟨D, A1, A2, A3, A4, B1, B2, B3, B4, hD, hA, hB⟩ :=
    ring_to_zi_split4 C s1 s2 s3 s4 E5 O5 c1 c2 c3 c4 hspan
  -- Step 4: Pairwise distinctness of `m1, m2, m3, m4`:
  have hne_pair : ∀ (iA iB pA pB : Nat) (uA uB : Fin 32 → Zi),
      pA < 4 → pB < 4 →
      (∀ y, uA y = iPow pA * word5ToZi (s5Lo iA) (s5Hi iA) y) →
      (∀ y, uB y = iPow pB * word5ToZi (s5Lo iB) (s5Hi iB) y) →
      iA = iB → ∀ y, iPow pB * uA y + (-iPow pA) * uB y = 0 := by
    intro iA iB pA pB uA uB _ _ huA huB he y
    rw [huA y, huB y, he, ← Zi.mul_assoc, ← Zi.mul_assoc,
        Zi.neg_mul, Zi.mul_comm (iPow pA) (iPow pB), Zi.neg_mul, Zi.add_neg_self]
  have hne12 : m1 ≠ m2 := fun h =>
    rank4_split5_dep_impossible s1 s2 s3 s4 hs1_0 hs2_0 hs3_0 hs4_0 D A1 A2 A3 A4 B1 B2 B3 B4 hD hA hB
      (iPow p2) (-iPow p1) 0 0 (Or.inl (iPow_ne_zero5 _))
      (fun y => by rw [Zi.zero_mul, Zi.zero_mul, Zi.add_zero, Zi.add_zero]; exact hne_pair m1 m2 p1 p2 s1 s2 hp1 hp2 hq1 hq2 h y)
  have hne13 : m1 ≠ m3 := fun h =>
    rank4_split5_dep_impossible s1 s2 s3 s4 hs1_0 hs2_0 hs3_0 hs4_0 D A1 A2 A3 A4 B1 B2 B3 B4 hD hA hB
      (iPow p3) 0 (-iPow p1) 0 (Or.inl (iPow_ne_zero5 _))
      (fun y => by rw [Zi.zero_mul, Zi.zero_mul, Zi.add_zero, Zi.add_zero]; exact hne_pair m1 m3 p1 p3 s1 s3 hp1 hp3 hq1 hq3 h y)
  have hne14 : m1 ≠ m4 := fun h =>
    rank4_split5_dep_impossible s1 s2 s3 s4 hs1_0 hs2_0 hs3_0 hs4_0 D A1 A2 A3 A4 B1 B2 B3 B4 hD hA hB
      (iPow p4) 0 0 (-iPow p1) (Or.inl (iPow_ne_zero5 _))
      (fun y => by rw [Zi.zero_mul, Zi.zero_mul, Zi.add_zero, Zi.add_zero]; exact hne_pair m1 m4 p1 p4 s1 s4 hp1 hp4 hq1 hq4 h y)
  have hne23 : m2 ≠ m3 := fun h =>
    rank4_split5_dep_impossible s1 s2 s3 s4 hs1_0 hs2_0 hs3_0 hs4_0 D A1 A2 A3 A4 B1 B2 B3 B4 hD hA hB
      0 (iPow p3) (-iPow p2) 0 (Or.inr (Or.inl (iPow_ne_zero5 _)))
      (fun y => by rw [Zi.zero_mul, Zi.zero_mul, Zi.zero_add, Zi.add_zero]; exact hne_pair m2 m3 p2 p3 s2 s3 hp2 hp3 hq2 hq3 h y)
  have hne24 : m2 ≠ m4 := fun h =>
    rank4_split5_dep_impossible s1 s2 s3 s4 hs1_0 hs2_0 hs3_0 hs4_0 D A1 A2 A3 A4 B1 B2 B3 B4 hD hA hB
      0 (iPow p4) 0 (-iPow p2) (Or.inr (Or.inl (iPow_ne_zero5 _)))
      (fun y => by rw [Zi.zero_mul, Zi.zero_mul, Zi.zero_add, Zi.add_zero]; exact hne_pair m2 m4 p2 p4 s2 s4 hp2 hp4 hq2 hq4 h y)
  have hne34 : m3 ≠ m4 := fun h =>
    rank4_split5_dep_impossible s1 s2 s3 s4 hs1_0 hs2_0 hs3_0 hs4_0 D A1 A2 A3 A4 B1 B2 B3 B4 hD hA hB
      0 0 (iPow p4) (-iPow p3) (Or.inr (Or.inr (Or.inl (iPow_ne_zero5 _))))
      (fun y => by rw [Zi.zero_mul, Zi.zero_mul, Zi.zero_add, Zi.zero_add]; exact hne_pair m3 m4 p3 p4 s3 s4 hp3 hp4 hq3 hq4 h y)
  -- Step 5: Swap the minimum of `{m1, m2, m3, m4}` into slot 1 and apply `s5_192_sorted_impossible`!
  have hsw12 : ∀ a b c d : Zi, b + a + c + d = a + b + c + d := fun a b c d => by rw [Zi.add_comm b a]
  have hsw13 : ∀ a b c d : Zi, c + b + a + d = a + b + c + d := fun a b c d => by
    rw [Zi.add_comm c b, Zi.add_assoc b c a, Zi.add_comm c a, ← Zi.add_assoc b a c, Zi.add_comm b a]
  have hsw14 : ∀ a b c d : Zi, d + b + c + a = a + b + c + d := fun a b c d => by
    rw [Zi.add_assoc (d + b) c a, Zi.add_comm c a, ← Zi.add_assoc (d + b) a c,
        Zi.add_assoc d b a, Zi.add_comm b a, ← Zi.add_assoc d a b, Zi.add_comm d a,
        Zi.add_assoc (a + d) b c, Zi.add_comm b c, ← Zi.add_assoc (a + d) c b,
        Zi.add_assoc a d c, Zi.add_comm d c, ← Zi.add_assoc a c d,
        Zi.add_assoc (a + c) d b, Zi.add_comm d b, ← Zi.add_assoc (a + c) b d,
        Zi.add_assoc a c b, Zi.add_comm c b, ← Zi.add_assoc a b c]
  have hmin : (m1 < m2 ∧ m1 < m3 ∧ m1 < m4) ∨ (m2 < m1 ∧ m2 < m3 ∧ m2 < m4) ∨
              (m3 < m1 ∧ m3 < m2 ∧ m3 < m4) ∨ (m4 < m1 ∧ m4 < m2 ∧ m4 < m3) := by
    rcases Decidable.em (m1 < m2) with h12 | h21
    · rcases Decidable.em (m1 < m3) with h13 | h31
      · rcases Decidable.em (m1 < m4) with h14 | h41
        · exact Or.inl ⟨h12, h13, h14⟩
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
      · rcases Decidable.em (m3 < m4) with h34 | h43
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, h34⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
    · rcases Decidable.em (m2 < m3) with h23 | h32
      · rcases Decidable.em (m2 < m4) with h24 | h42
        · exact Or.inr (Or.inl ⟨by omega, h23, h24⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
      · rcases Decidable.em (m3 < m4) with h34 | h43
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, h34⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
  rcases hmin with ⟨h12, h13, h14⟩ | ⟨h21, h23', h24'⟩ | ⟨h31, h32', h34'⟩ | ⟨h41, h42', h43'⟩
  · exact s5_192_sorted_impossible s1 s2 s3 s4 hs1_0 hs2_0 hs3_0 hs4_0
      m1 m2 m3 m4 hm1 hm2 hm3 hm4 h12 h13 h14 hne23 hne24 hne34
      p1 p2 p3 p4 hp1 hp2 hp3 hp4 hq1 hq2 hq3 hq4 D A1 A2 A3 A4 B1 B2 B3 B4 hD hA hB
  · exact s5_192_sorted_impossible s2 s1 s3 s4 hs2_0 hs1_0 hs3_0 hs4_0
      m2 m1 m3 m4 hm2 hm1 hm3 hm4 h21 h23' h24' hne13 hne14 hne34
      p2 p1 p3 p4 hp2 hp1 hp3 hp4 hq2 hq1 hq3 hq4 D A2 A1 A3 A4 B2 B1 B3 B4 hD
      (fun x => by rw [hsw12]; exact hA x) (fun x => by rw [hsw12]; exact hB x)
  · exact s5_192_sorted_impossible s3 s2 s1 s4 hs3_0 hs2_0 hs1_0 hs4_0
      m3 m2 m1 m4 hm3 hm2 hm1 hm4 h32' h31 h34' hne12.symm hne24 hne14
      p3 p2 p1 p4 hp3 hp2 hp1 hp4 hq3 hq2 hq1 hq4 D A3 A2 A1 A4 B3 B2 B1 B4 hD
      (fun x => by rw [hsw13]; exact hA x) (fun x => by rw [hsw13]; exact hB x)
  · exact s5_192_sorted_impossible s4 s2 s3 s1 hs4_0 hs2_0 hs3_0 hs1_0
      m4 m2 m3 m1 hm4 hm2 hm3 hm1 h42' h43' h41 hne23 hne12.symm hne13.symm
      p4 p2 p3 p1 hp4 hp2 hp3 hp1 hq4 hq2 hq3 hq1 D A4 A2 A3 A1 B4 B2 B3 B1 hD
      (fun x => by rw [hsw14]; exact hA x) (fun x => by rw [hsw14]; exact hB x)

-- ============================================================================
-- 5. EXPLICIT 6-TERM STABILIZER WITNESSES FOR |T⟩^⊗6 AND |T⟩^⊗5 (THEOREMS 3 & 5)
--    AND THEOREM 4 (`stabilizerRankT6_ge_5`)
-- ============================================================================

def cat6_e1 (x : Fin 64) : Zi :=
  if x.val == 0 then 1 else if x.val == 63 then -Zi.I else 0

def cat6_e2 (x : Fin 64) : Zi :=
  if weight6 x % 2 == 0 then 1 else 0

def cat6_e3 (x : Fin 64) : Zi :=
  if weight6 x % 2 == 0 then (if (weight6 x / 2) % 2 == 0 then 1 else -1) else 0

def applyB0_6 (v : Fin 64 → Zi) (x : Fin 64) : Zi :=
  let y : Fin 64 := xor64 x ⟨1, by decide⟩
  if x.val % 2 == 1 then v y else (-Zi.I) * v y

def cat6_f1 : Fin 64 → Zi := applyB0_6 cat6_e1
def cat6_f2 : Fin 64 → Zi := applyB0_6 cat6_e2
def cat6_f3 : Fin 64 → Zi := applyB0_6 cat6_e3

private theorem bit_div_eq_testBit (u j : Nat) :
    (u / 2 ^ j) % 2 = if u.testBit j then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h2 : (u / 2 ^ j) % 2 = 0 ∨ (u / 2 ^ j) % 2 = 1 := by omega
  rcases h2 with h | h <;> rw [h] <;> decide

private theorem bit_xor_add_and (a b j : Nat) :
    ((Nat.xor a b) / 2 ^ j) % 2 + 2 * (((Nat.land a b) / 2 ^ j) % 2) =
    (a / 2 ^ j) % 2 + (b / 2 ^ j) % 2 := by
  rw [bit_div_eq_testBit, bit_div_eq_testBit, bit_div_eq_testBit, bit_div_eq_testBit,
      testBit_xor', testBit_land]
  cases a.testBit j <;> cases b.testBit j <;> decide

private theorem add2_nat (x1 y1 u1 v1 x2 y2 u2 v2 : Nat)
    (h1 : x1 + 2 * y1 = u1 + v1) (h2 : x2 + 2 * y2 = u2 + v2) :
    (x1 + x2) + 2 * (y1 + y2) = (u1 + u2) + (v1 + v2) := by omega

private theorem mod2_of_add2 {w a b l : Nat} (h : w + 2 * l = a + b) :
    w % 2 = (a + b) % 2 := by omega

private theorem div2_mod2_of_add2 {w a b l : Nat} (h : w + 2 * l = a + b)
    (ha : a % 2 = 0) (hb : b % 2 = 0) :
    (w / 2) % 2 = (a / 2 + b / 2 + l) % 2 := by omega

private theorem mod2_add3 (x y z : Nat) : (x + y + z) % 2 = (x % 2 + y % 2 + z % 2) % 2 := by omega
private theorem mod2_add2 (x y : Nat) : (x + y) % 2 = (x % 2 + y % 2) % 2 := by omega

private theorem mod2_combine (a1 a2 b1 b2 p1 p2 q1 q2 : Nat)
    (hA : (a1 + a2) % 2 = (b1 + b2) % 2) (hP : (p1 + p2) % 2 = (q1 + q2) % 2) :
    ((a1 + p1) % 4 + (a2 + p2) % 4) % 2 = ((b1 + q1) % 4 + (b2 + q2) % 4) % 2 := by
  have m : ∀ x y : Nat, (x % 4 + y % 4) % 2 = (x + y) % 2 := by omega
  rw [m, m]
  have e1 : a1 + p1 + (a2 + p2) = (a1 + a2) + (p1 + p2) := by omega
  have e2 : b1 + q1 + (b2 + q2) = (b1 + b2) + (q1 + q2) := by omega
  rw [e1, e2, mod2_add2 (a1 + a2), mod2_add2 (b1 + b2), hA, hP]

private theorem mod4_split4 (a1 a2 a3 a4 p1 p2 p3 p4 : Nat) :
    ((a1 + p1) % 4 + (a2 + p2) % 4 + (a3 + p3) % 4 + (a4 + p4) % 4) % 4 =
    ((a1 + a2 + a3 + a4) % 4 + (p1 + p2 + p3 + p4) % 4) % 4 := by
  have m4 : ∀ x1 x2 x3 x4 : Nat, (x1 % 4 + x2 % 4 + x3 % 4 + x4 % 4) % 4 = (x1 + x2 + x3 + x4) % 4 := by omega
  have m2 : ∀ x y : Nat, (x % 4 + y % 4) % 4 = (x + y) % 4 := by omega
  rw [m4, m2]
  congr 1; omega

private theorem weight6_xor_add (a b : Fin 64) :
    weight6 (xor64 a b) +
      2 * weight6 ⟨Nat.land a.val b.val, Nat.lt_of_le_of_lt Nat.and_le_left a.isLt⟩ =
    weight6 a + weight6 b := by
  dsimp only [weight6, xor64]
  have b0 : Nat.xor a.val b.val % 2 + 2 * (Nat.land a.val b.val % 2) = a.val % 2 + b.val % 2 := by
    have h := bit_xor_add_and a.val b.val 0; simp only [Nat.pow_zero, Nat.div_one] at h; exact h
  have b1 : (Nat.xor a.val b.val / 2) % 2 + 2 * ((Nat.land a.val b.val / 2) % 2) = (a.val / 2) % 2 + (b.val / 2) % 2 :=
    bit_xor_add_and a.val b.val 1
  have b2 : (Nat.xor a.val b.val / 4) % 2 + 2 * ((Nat.land a.val b.val / 4) % 2) = (a.val / 4) % 2 + (b.val / 4) % 2 :=
    bit_xor_add_and a.val b.val 2
  have b3 : (Nat.xor a.val b.val / 8) % 2 + 2 * ((Nat.land a.val b.val / 8) % 2) = (a.val / 8) % 2 + (b.val / 8) % 2 :=
    bit_xor_add_and a.val b.val 3
  have b4 : (Nat.xor a.val b.val / 16) % 2 + 2 * ((Nat.land a.val b.val / 16) % 2) = (a.val / 16) % 2 + (b.val / 16) % 2 :=
    bit_xor_add_and a.val b.val 4
  have b5 : (Nat.xor a.val b.val / 32) % 2 + 2 * ((Nat.land a.val b.val / 32) % 2) = (a.val / 32) % 2 + (b.val / 32) % 2 :=
    bit_xor_add_and a.val b.val 5
  exact add2_nat _ _ _ _ _ _ _ _ (add2_nat _ _ _ _ _ _ _ _ (add2_nat _ _ _ _ _ _ _ _ (add2_nat _ _ _ _ _ _ _ _ (add2_nat _ _ _ _ _ _ _ _ b0 b1) b2) b3) b4) b5

private theorem weight6_xor_parity (a b : Fin 64) :
    weight6 (xor64 a b) % 2 = (weight6 a + weight6 b) % 2 :=
  mod2_of_add2 (weight6_xor_add a b)

private theorem weight6_quad_xor (a b : Fin 64)
    (ha : weight6 a % 2 = 0) (hb : weight6 b % 2 = 0) :
    (weight6 (xor64 a b) / 2) % 2 =
    (weight6 a / 2 + weight6 b / 2 + weight6 ⟨Nat.land a.val b.val, Nat.lt_of_le_of_lt Nat.and_le_left a.isLt⟩) % 2 :=
  div2_mod2_of_add2 (weight6_xor_add a b) ha hb

private theorem land_xor_distrib (a b c : Fin 64) :
    (⟨Nat.land (xor64 a b).val c.val, Nat.lt_of_le_of_lt Nat.and_le_left (xor64 a b).isLt⟩ : Fin 64) =
    xor64 ⟨Nat.land a.val c.val, Nat.lt_of_le_of_lt Nat.and_le_left a.isLt⟩
          ⟨Nat.land b.val c.val, Nat.lt_of_le_of_lt Nat.and_le_left b.isLt⟩ := by
  apply Fin.ext; dsimp only [xor64]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [testBit_land, testBit_xor']
  cases a.val.testBit k <;> cases b.val.testBit k <;> cases c.val.testBit k <;> rfl

theorem cat6_e1_isStab : IsStabilizerState6 cat6_e1 := by
  refine ⟨fun x => x.val == 0 || x.val == 63, ⟨0, by decide⟩,
    fun x => if x.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩,
    by decide, ?_, ?_, ?_, ?_⟩
  · intro a b c ha hb hc
    have hmem : ∀ u : Fin 64, (u.val == 0 || u.val == 63) = true → u = ⟨0, by decide⟩ ∨ u = ⟨63, by decide⟩ := by decide
    rcases hmem a ha with rfl | rfl <;> rcases hmem b hb with rfl | rfl <;> rcases hmem c hc with rfl | rfl <;> decide
  · intro x; revert x; decide
  · intro a b ha hb
    have hmem : ∀ u : Fin 64, (u.val == 0 || u.val == 63) = true → u = ⟨0, by decide⟩ ∨ u = ⟨63, by decide⟩ := by decide
    rcases hmem a ha with rfl | rfl <;> rcases hmem b hb with rfl | rfl <;> decide
  · intro a b c ha hb hc
    have hmem : ∀ u : Fin 64, (u.val == 0 || u.val == 63) = true → u = ⟨0, by decide⟩ ∨ u = ⟨63, by decide⟩ := by decide
    rcases hmem a ha with rfl | rfl <;> rcases hmem b hb with rfl | rfl <;> rcases hmem c hc with rfl | rfl <;> decide

theorem cat6_e2_isStab : IsStabilizerState6 cat6_e2 := by
  refine ⟨fun x => weight6 x % 2 == 0, ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩,
    by decide, ?_, ?_, ?_, ?_⟩
  · intro a b c ha hb hc
    have ha' := Nat.eq_of_beq_eq_true ha; have hb' := Nat.eq_of_beq_eq_true hb; have hc' := Nat.eq_of_beq_eq_true hc
    have h1 := weight6_xor_parity (xor64 a b) c; have h2 := weight6_xor_parity a b
    have h3 : weight6 (xor64 (xor64 a b) c) % 2 = 0 := by omega
    dsimp only; rw [h3]; rfl
  · intro x; rfl
  · intro _ _ _ _; rfl
  · intro _ _ _ _ _ _; rfl

theorem cat6_e3_isStab : IsStabilizerState6 cat6_e3 := by
  let θ : Fin 64 → Fin 4 := fun x => ⟨2 * ((weight6 x / 2) % 2), by omega⟩
  refine ⟨fun x => weight6 x % 2 == 0, ⟨0, by decide⟩, θ, by decide, ?_, ?_, ?_, ?_⟩
  · intro a b c ha hb hc
    have ha' := Nat.eq_of_beq_eq_true ha; have hb' := Nat.eq_of_beq_eq_true hb; have hc' := Nat.eq_of_beq_eq_true hc
    have h1 := weight6_xor_parity (xor64 a b) c; have h2 := weight6_xor_parity a b
    have h3 : weight6 (xor64 (xor64 a b) c) % 2 = 0 := by omega
    dsimp only; rw [h3]; rfl
  · intro x; dsimp only [cat6_e3, θ]
    rcases Bool.eq_false_or_eq_true (weight6 x % 2 == 0) with hpar | hpar
    · simp only [hpar, ↓reduceIte]
      have h2 : (weight6 x / 2) % 2 = 0 ∨ (weight6 x / 2) % 2 = 1 := by omega
      rcases h2 with h | h <;> rw [h] <;> decide
    · simp only [hpar, Bool.false_eq_true, ↓reduceIte]
  · intro a b _ _; dsimp only [θ]; omega
  · intro a b c ha hb hc
    have ha' := Nat.eq_of_beq_eq_true ha; have hb' := Nat.eq_of_beq_eq_true hb; have hc' := Nat.eq_of_beq_eq_true hc
    have h0x : ∀ u : Fin 64, xor64 ⟨0, by decide⟩ u = u := fun u => by
      apply Fin.ext; exact Nat.zero_xor u.val
    rw [h0x a, h0x b]
    have hab_ev : weight6 (xor64 a b) % 2 = 0 := by rw [weight6_xor_parity]; omega
    have q_ab := weight6_quad_xor a b ha' hb'
    have q_ac := weight6_quad_xor a c ha' hc'
    have q_bc := weight6_quad_xor b c hb' hc'
    have q_abc := weight6_quad_xor (xor64 a b) c hab_ev hc'
    have hland : weight6 ⟨Nat.land (xor64 a b).val c.val, Nat.lt_of_le_of_lt Nat.and_le_left (xor64 a b).isLt⟩ % 2 =
        (weight6 ⟨Nat.land a.val c.val, Nat.lt_of_le_of_lt Nat.and_le_left a.isLt⟩ +
         weight6 ⟨Nat.land b.val c.val, Nat.lt_of_le_of_lt Nat.and_le_left b.isLt⟩) % 2 := by
      rw [land_xor_distrib a b c, weight6_xor_parity]
    dsimp only [θ]
    have hθ0 : (weight6 ⟨0, by decide⟩ / 2) % 2 = 0 := by decide
    rw [hθ0, q_abc, q_ab, q_ac, q_bc]
    rw [mod2_add3 (weight6 (xor64 a b) / 2) (weight6 c / 2), q_ab, hland,
        mod2_add3 (weight6 a / 2) (weight6 b / 2),
        mod2_add3 (weight6 a / 2) (weight6 c / 2),
        mod2_add3 (weight6 b / 2) (weight6 c / 2),
        mod2_add2 (weight6 ⟨Nat.land a.val c.val, _⟩) (weight6 ⟨Nat.land b.val c.val, _⟩)]
    have hqfin : ∀ qa qb qc lab lac lbc : Fin 2,
        (2 * (((qa.val + qb.val + lab.val) % 2 + qc.val + (lac.val + lbc.val) % 2) % 2) +
         2 * qa.val + 2 * qb.val + 2 * qc.val) % 4 =
        (2 * ((qa.val + qb.val + lab.val) % 2) + 2 * ((qa.val + qc.val + lac.val) % 2) +
         2 * ((qb.val + qc.val + lbc.val) % 2) + 2 * 0) % 4 := by decide
    exact hqfin ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩
      ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩

private theorem applyB0_6_isStab {v : Fin 64 → Zi} (hv : IsStabilizerState6 v) :
    IsStabilizerState6 (applyB0_6 v) := by
  obtain ⟨A, x0, θ, hx0, haff, hval, hΔ2, hΔ3⟩ := hv
  let e1 : Fin 64 := ⟨1, by decide⟩
  have hinv : ∀ x : Fin 64, xor64 (xor64 x e1) e1 = x := fun x => by
    apply Fin.ext; dsimp only [xor64]; apply Nat.eq_of_testBit_eq; intro k
    simp only [testBit_xor']; cases x.val.testBit k <;> cases e1.val.testBit k <;> rfl
  have hshift : ∀ a b c : Fin 64,
      xor64 (xor64 (xor64 a b) c) e1 = xor64 (xor64 (xor64 a e1) (xor64 b e1)) (xor64 c e1) := fun a b c => by
    apply Fin.ext; dsimp only [xor64]; apply Nat.eq_of_testBit_eq; intro k
    simp only [testBit_xor']
    cases a.val.testBit k <;> cases b.val.testBit k <;> cases c.val.testBit k <;> cases e1.val.testBit k <;> rfl
  let ph (x : Fin 64) : Nat := if x.val % 2 == 1 then 0 else 3
  let θ' (x : Fin 64) : Fin 4 := ⟨((θ (xor64 x e1)).val + ph x) % 4, Nat.mod_lt _ (by decide)⟩
  have hph2 : ∀ u v w : Fin 2,
      ((if (Nat.xor (Nat.xor u.val v.val) w.val) % 2 == 1 then 0 else 3) +
       (if u.val % 2 == 1 then 0 else 3)) % 2 =
      ((if v.val % 2 == 1 then 0 else 3) + (if w.val % 2 == 1 then 0 else 3)) % 2 := by decide
  have hph3 : ∀ u a b c : Fin 2,
      ((if (Nat.xor (Nat.xor a.val b.val) c.val) % 2 == 1 then 0 else 3) +
       (if a.val % 2 == 1 then 0 else 3) + (if b.val % 2 == 1 then 0 else 3) + (if c.val % 2 == 1 then 0 else 3)) % 4 =
      ((if (Nat.xor (Nat.xor u.val a.val) b.val) % 2 == 1 then 0 else 3) +
       (if (Nat.xor (Nat.xor u.val a.val) c.val) % 2 == 1 then 0 else 3) +
       (if (Nat.xor (Nat.xor u.val b.val) c.val) % 2 == 1 then 0 else 3) +
       (if u.val % 2 == 1 then 0 else 3)) % 4 := by decide
  have hmod2_xor : ∀ x y : Fin 64, (xor64 x y).val % 2 = Nat.xor (x.val % 2) (y.val % 2) := fun x y => by
    dsimp only [xor64]
    have h1 : ∀ z, z % 2 = if z.testBit 0 then 1 else 0 := fun z => by
      rw [Nat.testBit_zero]
      have h2 : z % 2 = 0 ∨ z % 2 = 1 := by omega
      rcases h2 with h | h <;> rw [h] <;> decide
    rw [h1, h1, h1, testBit_xor']
    cases x.val.testBit 0 <;> cases y.val.testBit 0 <;> decide
  refine ⟨fun x => A (xor64 x e1), xor64 x0 e1, θ', by dsimp only; rw [hinv]; exact hx0, ?_, ?_, ?_, ?_⟩
  · intro a b c ha hb hc; dsimp only; rw [hshift a b c]; exact haff _ _ _ ha hb hc
  · intro x; dsimp only [applyB0_6, θ', ph]
    rw [hval (xor64 x e1)]
    rcases Bool.eq_false_or_eq_true (A (xor64 x e1)) with hA | hA
    · simp only [hA, ↓reduceIte]
      rcases Bool.eq_false_or_eq_true (x.val % 2 == 1) with hx1 | hx1
      · simp only [hx1, ↓reduceIte, Nat.add_zero]
        dsimp only [iPow]; rw [Nat.mod_mod]
      · simp only [hx1, Bool.false_eq_true, ↓reduceIte]
        have h3 : ∀ k : Fin 4, (-Zi.I) * iPow k.val = iPow ((k.val + 3) % 4) := by decide
        exact h3 (θ (xor64 x e1))
    · simp only [hA, Bool.false_eq_true, ↓reduceIte]
      rcases Bool.eq_false_or_eq_true (x.val % 2 == 1) with hx1 | hx1
      · simp only [hx1, ↓reduceIte]
      · simp only [hx1, Bool.false_eq_true, ↓reduceIte]; exact Zi.mul_zero (-Zi.I)
  · intro a b ha hb
    dsimp only [θ', ph]
    rw [hshift (xor64 x0 e1) a b, hinv x0]
    have hd := hΔ2 (xor64 a e1) (xor64 b e1) ha hb
    have hp := hph2 ⟨(xor64 x0 e1).val % 2, Nat.mod_lt _ (by decide)⟩
                    ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨b.val % 2, Nat.mod_lt _ (by decide)⟩
    have hm : (xor64 (xor64 (xor64 x0 e1) a) b).val % 2 =
        Nat.xor (Nat.xor ((xor64 x0 e1).val % 2) (a.val % 2)) (b.val % 2) := by
      rw [hmod2_xor, hmod2_xor]
    rw [hm]; dsimp only at hp
    have hlt2 : (Nat.xor (Nat.xor ((xor64 x0 e1).val % 2) (a.val % 2)) (b.val % 2)) % 2 =
        Nat.xor (Nat.xor ((xor64 x0 e1).val % 2) (a.val % 2)) (b.val % 2) := by
      have : ∀ u v w : Fin 2, Nat.xor (Nat.xor u.val v.val) w.val % 2 = Nat.xor (Nat.xor u.val v.val) w.val := by decide
      exact this ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩
    rw [hlt2, Nat.mod_mod, Nat.mod_mod, Nat.mod_mod] at hp
    exact mod2_combine _ _ _ _ _ _ _ _ hd hp
  · intro a b c ha hb hc
    dsimp only [θ', ph]
    rw [hshift a b c, hshift (xor64 x0 e1) a b, hshift (xor64 x0 e1) a c, hshift (xor64 x0 e1) b c, hinv x0]
    have hd := hΔ3 (xor64 a e1) (xor64 b e1) (xor64 c e1) ha hb hc
    have hp := hph3 ⟨(xor64 x0 e1).val % 2, Nat.mod_lt _ (by decide)⟩
                    ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨b.val % 2, Nat.mod_lt _ (by decide)⟩
                    ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩
    have hma : ∀ u v w : Fin 64, (xor64 (xor64 u v) w).val % 2 = Nat.xor (Nat.xor (u.val % 2) (v.val % 2)) (w.val % 2) :=
      fun u v w => by rw [hmod2_xor, hmod2_xor]
    have hlt2 : ∀ u v w : Fin 2, Nat.xor (Nat.xor u.val v.val) w.val % 2 = Nat.xor (Nat.xor u.val v.val) w.val := by decide
    rw [hma a b c, hma (xor64 x0 e1) a b, hma (xor64 x0 e1) a c, hma (xor64 x0 e1) b c]
    dsimp only at hp
    rw [hlt2 ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩,
        hlt2 ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩,
        hlt2 ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩,
        hlt2 ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩,
        Nat.mod_mod, Nat.mod_mod, Nat.mod_mod, Nat.mod_mod] at hp
    rw [mod4_split4, mod4_split4, hd, hp]

theorem cat6_f1_isStab : IsStabilizerState6 cat6_f1 := applyB0_6_isStab cat6_e1_isStab
theorem cat6_f2_isStab : IsStabilizerState6 cat6_f2 := applyB0_6_isStab cat6_e2_isStab
theorem cat6_f3_isStab : IsStabilizerState6 cat6_f3 := applyB0_6_isStab cat6_e3_isStab

private theorem cat6_E6_id : ∀ x : Fin 64,
    (⟨4, 0⟩ : Zi) * cat6_e1 x + ⟨-1, 1⟩ * cat6_e2 x + ⟨-1, -1⟩ * cat6_e3 x = ⟨2, 0⟩ * E6 x := by decide

private theorem cat6_O6_id : ∀ x : Fin 64,
    (⟨4, 0⟩ : Zi) * cat6_f1 x + ⟨-1, 1⟩ * cat6_f2 x + ⟨-1, -1⟩ * cat6_f3 x = ⟨2, 0⟩ * O6 x := by decide

/-- THEOREM 5: `χ(|T⟩^⊗6) ≤ 6` over ANY `Cyclo8Ring R` with `2` invertible (in particular `C` and `Q(ζ_8)`). -/
theorem stabilizerRankT6_le_6 {R : Type} (C : Cyclo8Ring R)
    (inv2 : R) (hinv2 : C.mul inv2 (C.ofZi ⟨2, 0⟩) = C.one) :
    ∃ (s1 s2 s3 s4 s5 s6 : Fin 64 → Zi),
      IsStabilizerState6 s1 ∧ IsStabilizerState6 s2 ∧ IsStabilizerState6 s3 ∧
      IsStabilizerState6 s4 ∧ IsStabilizerState6 s5 ∧ IsStabilizerState6 s6 ∧
      ∃ (c1 c2 c3 c4 c5 c6 : R), ∀ x : Fin 64,
        C.add (C.add (C.add (C.add (C.add
          (C.mul c1 (C.ofZi (s1 x))) (C.mul c2 (C.ofZi (s2 x))))
          (C.mul c3 (C.ofZi (s3 x)))) (C.mul c4 (C.ofZi (s4 x))))
          (C.mul c5 (C.ofZi (s5 x)))) (C.mul c6 (C.ofZi (s6 x))) =
        C.add (C.ofZi (E6 x)) (C.mul C.zeta8 (C.ofZi (O6 x))) := by
  let a1 := C.mul inv2 (C.ofZi ⟨4, 0⟩)
  let a2 := C.mul inv2 (C.ofZi ⟨-1, 1⟩)
  let a3 := C.mul inv2 (C.ofZi ⟨-1, -1⟩)
  refine ⟨cat6_e1, cat6_e2, cat6_e3, cat6_f1, cat6_f2, cat6_f3,
          cat6_e1_isStab, cat6_e2_isStab, cat6_e3_isStab,
          cat6_f1_isStab, cat6_f2_isStab, cat6_f3_isStab,
          a1, a2, a3, C.mul C.zeta8 a1, C.mul C.zeta8 a2, C.mul C.zeta8 a3, fun x => ?_⟩
  have hE : C.add (C.add (C.mul a1 (C.ofZi (cat6_e1 x))) (C.mul a2 (C.ofZi (cat6_e2 x))))
                  (C.mul a3 (C.ofZi (cat6_e3 x))) = C.ofZi (E6 x) := by
    dsimp only [a1, a2, a3]
    rw [C.mul_assoc inv2, C.mul_assoc inv2, C.mul_assoc inv2,
        ← C.ofZi_mul, ← C.ofZi_mul, ← C.ofZi_mul,
        ← C.mul_add, ← C.mul_add, ← C.ofZi_add, ← C.ofZi_add,
        cat6_E6_id x, C.ofZi_mul, ← C.mul_assoc, hinv2, C.mul_comm C.one, C.mul_one]
  have hO : C.add (C.add (C.mul (C.mul C.zeta8 a1) (C.ofZi (cat6_f1 x)))
                         (C.mul (C.mul C.zeta8 a2) (C.ofZi (cat6_f2 x))))
                  (C.mul (C.mul C.zeta8 a3) (C.ofZi (cat6_f3 x))) = C.mul C.zeta8 (C.ofZi (O6 x)) := by
    dsimp only [a1, a2, a3]
    rw [C.mul_assoc C.zeta8, C.mul_assoc C.zeta8, C.mul_assoc C.zeta8,
        ← C.mul_add, ← C.mul_add]
    congr 1
    rw [C.mul_assoc inv2, C.mul_assoc inv2, C.mul_assoc inv2,
        ← C.ofZi_mul, ← C.ofZi_mul, ← C.ofZi_mul,
        ← C.mul_add, ← C.mul_add, ← C.ofZi_add, ← C.ofZi_add,
        cat6_O6_id x, C.ofZi_mul, ← C.mul_assoc, hinv2, C.mul_comm C.one, C.mul_one]
  rw [hE, C.add_assoc (C.add (C.ofZi (E6 x)) _), C.add_assoc (C.ofZi (E6 x)),
      ← C.add_assoc (C.mul (C.mul C.zeta8 a1) _), hO]

/-- THEOREM 3: `χ(|T⟩^⊗5) ≤ 6` over ANY `Cyclo8Ring R` with `2` invertible (in particular `C` and `Q(ζ_8)`),
    obtained directly by slicing the 6-qubit witness at qubit 6 = `|0⟩`. -/
theorem stabilizerRankT5_le_6 {R : Type} (C : Cyclo8Ring R)
    (inv2 : R) (hinv2 : C.mul inv2 (C.ofZi ⟨2, 0⟩) = C.one) :
    ∃ (s1 s2 s3 s4 s5 s6 : Fin 32 → Zi),
      IsStabilizerState5 s1 ∧ IsStabilizerState5 s2 ∧ IsStabilizerState5 s3 ∧
      IsStabilizerState5 s4 ∧ IsStabilizerState5 s5 ∧ IsStabilizerState5 s6 ∧
      ∃ (c1 c2 c3 c4 c5 c6 : R), ∀ x : Fin 32,
        C.add (C.add (C.add (C.add (C.add
          (C.mul c1 (C.ofZi (s1 x))) (C.mul c2 (C.ofZi (s2 x))))
          (C.mul c3 (C.ofZi (s3 x)))) (C.mul c4 (C.ofZi (s4 x))))
          (C.mul c5 (C.ofZi (s5 x)))) (C.mul c6 (C.ofZi (s6 x))) =
        C.add (C.ofZi (E5 x)) (C.mul C.zeta8 (C.ofZi (O5 x))) := by
  have hnz : ∀ (v : Fin 64 → Zi), IsStabilizerState6 v → (∃ x : Fin 32, v (embed5to6_0 x) ≠ 0) →
      IsStabilizerState5 (fun x => v (embed5to6_0 x)) := by
    intro v hv ⟨x, hx⟩
    rcases slice6_0_is_stab5_or_zero hv with h | hz
    · exact h
    · exact False.elim (hx (hz x))
  have hs1 : IsStabilizerState5 (fun x => cat6_e1 (embed5to6_0 x)) := hnz _ cat6_e1_isStab ⟨⟨0, by decide⟩, by decide⟩
  have hs2 : IsStabilizerState5 (fun x => cat6_e2 (embed5to6_0 x)) := hnz _ cat6_e2_isStab ⟨⟨0, by decide⟩, by decide⟩
  have hs3 : IsStabilizerState5 (fun x => cat6_e3 (embed5to6_0 x)) := hnz _ cat6_e3_isStab ⟨⟨0, by decide⟩, by decide⟩
  have hs4 : IsStabilizerState5 (fun x => cat6_f1 (embed5to6_0 x)) := hnz _ cat6_f1_isStab ⟨⟨1, by decide⟩, by decide⟩
  have hs5 : IsStabilizerState5 (fun x => cat6_f2 (embed5to6_0 x)) := hnz _ cat6_f2_isStab ⟨⟨1, by decide⟩, by decide⟩
  have hs6 : IsStabilizerState5 (fun x => cat6_f3 (embed5to6_0 x)) := hnz _ cat6_f3_isStab ⟨⟨1, by decide⟩, by decide⟩
  let a1 := C.mul inv2 (C.ofZi ⟨4, 0⟩)
  let a2 := C.mul inv2 (C.ofZi ⟨-1, 1⟩)
  let a3 := C.mul inv2 (C.ofZi ⟨-1, -1⟩)
  refine ⟨fun x => cat6_e1 (embed5to6_0 x), fun x => cat6_e2 (embed5to6_0 x),
          fun x => cat6_e3 (embed5to6_0 x), fun x => cat6_f1 (embed5to6_0 x),
          fun x => cat6_f2 (embed5to6_0 x), fun x => cat6_f3 (embed5to6_0 x),
          hs1, hs2, hs3, hs4, hs5, hs6,
          a1, a2, a3, C.mul C.zeta8 a1, C.mul C.zeta8 a2, C.mul C.zeta8 a3, fun x => ?_⟩
  have hE : C.add (C.add (C.mul a1 (C.ofZi (cat6_e1 (embed5to6_0 x))))
                         (C.mul a2 (C.ofZi (cat6_e2 (embed5to6_0 x)))))
                  (C.mul a3 (C.ofZi (cat6_e3 (embed5to6_0 x)))) = C.ofZi (E5 x) := by
    dsimp only [a1, a2, a3]
    rw [C.mul_assoc inv2, C.mul_assoc inv2, C.mul_assoc inv2,
        ← C.ofZi_mul, ← C.ofZi_mul, ← C.ofZi_mul,
        ← C.mul_add, ← C.mul_add, ← C.ofZi_add, ← C.ofZi_add,
        cat6_E6_id (embed5to6_0 x), E6_embed5to6_0 x,
        C.ofZi_mul, ← C.mul_assoc, hinv2, C.mul_comm C.one, C.mul_one]
  have hO : C.add (C.add (C.mul (C.mul C.zeta8 a1) (C.ofZi (cat6_f1 (embed5to6_0 x))))
                         (C.mul (C.mul C.zeta8 a2) (C.ofZi (cat6_f2 (embed5to6_0 x)))))
                  (C.mul (C.mul C.zeta8 a3) (C.ofZi (cat6_f3 (embed5to6_0 x)))) =
            C.mul C.zeta8 (C.ofZi (O5 x)) := by
    dsimp only [a1, a2, a3]
    rw [C.mul_assoc C.zeta8, C.mul_assoc C.zeta8, C.mul_assoc C.zeta8,
        ← C.mul_add, ← C.mul_add]
    congr 1
    rw [C.mul_assoc inv2, C.mul_assoc inv2, C.mul_assoc inv2,
        ← C.ofZi_mul, ← C.ofZi_mul, ← C.ofZi_mul,
        ← C.mul_add, ← C.mul_add, ← C.ofZi_add, ← C.ofZi_add,
        cat6_O6_id (embed5to6_0 x), O6_embed5to6_0 x,
        C.ofZi_mul, ← C.mul_assoc, hinv2, C.mul_comm C.one, C.mul_one]
  dsimp only
  rw [hE, C.add_assoc (C.add (C.ofZi (E5 x)) _), C.add_assoc (C.ofZi (E5 x)),
      ← C.add_assoc (C.mul (C.mul C.zeta8 a1) _), hO]

/-- THEOREM 4: `χ(|T⟩^⊗6) ≥ 5` over ANY `Cyclo8Ring R` (in particular `C`),
    as a direct `<0|_6` slice corollary of Theorem 2 (`stabilizerRankT5_ge_5`). -/
theorem stabilizerRankT6_ge_5 {R : Type} (C : Cyclo8Ring R)
    (s1 s2 s3 s4 : Fin 64 → Zi)
    (h1 : IsStabilizerState6 s1) (h2 : IsStabilizerState6 s2)
    (h3 : IsStabilizerState6 s3) (h4 : IsStabilizerState6 s4)
    (c1 c2 c3 c4 : R)
    (hspan : ∀ x : Fin 64,
      C.add (C.add (C.add (C.mul c1 (C.ofZi (s1 x))) (C.mul c2 (C.ofZi (s2 x))))
                   (C.mul c3 (C.ofZi (s3 x))))
            (C.mul c4 (C.ofZi (s4 x))) =
      C.add (C.ofZi (E6 x)) (C.mul C.zeta8 (C.ofZi (O6 x)))) : False := by
  have hdum : IsStabilizerState5 (fun x => cat6_e1 (embed5to6_0 x)) := by
    rcases slice6_0_is_stab5_or_zero cat6_e1_isStab with h | hz
    · exact h
    · exact False.elim ((by decide : cat6_e1 (embed5to6_0 ⟨0, by decide⟩) ≠ 0) (hz ⟨0, by decide⟩))
  have hfix : ∀ (s : Fin 64 → Zi) (c : R), IsStabilizerState6 s →
      ∃ (t : Fin 32 → Zi) (d : R), IsStabilizerState5 t ∧
        ∀ x : Fin 32, C.mul d (C.ofZi (t x)) = C.mul c (C.ofZi (s (embed5to6_0 x))) := by
    intro s c hs
    rcases slice6_0_is_stab5_or_zero hs with hst | hz
    · exact ⟨fun x => s (embed5to6_0 x), c, hst, fun _ => rfl⟩
    · exact ⟨fun x => cat6_e1 (embed5to6_0 x), C.zero, hdum, fun x => by
        rw [hz x, C.ofZi_zero, C.mul_zero, C.zero_mul]⟩
  obtain ⟨t1, d1, ht1, he1⟩ := hfix s1 c1 h1
  obtain ⟨t2, d2, ht2, he2⟩ := hfix s2 c2 h2
  obtain ⟨t3, d3, ht3, he3⟩ := hfix s3 c3 h3
  obtain ⟨t4, d4, ht4, he4⟩ := hfix s4 c4 h4
  refine stabilizerRankT5_ge_5 C t1 t2 t3 t4 ht1 ht2 ht3 ht4 d1 d2 d3 d4 (fun x => ?_)
  rw [he1 x, he2 x, he3 x, he4 x]
  have hx := hspan (embed5to6_0 x)
  rw [E6_embed5to6_0 x, O6_embed5to6_0 x] at hx
  exact hx

end Wirkung.StabilizerRankT5.Lift5
