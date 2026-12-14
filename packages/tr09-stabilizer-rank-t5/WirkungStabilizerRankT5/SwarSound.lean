/-
  Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
  Pure Lean 4.36.0 Core (`import Init` only, zero Mathlib, zero Classical.choice):
    - Exact bit-level SWAR soundness (`mod5Fast`, `scaleRawFast`, `toQ14Fast`, `projKey`, `checkAddTbl`, `applyGenFast`)
    - All 6 `G_4_tilde` generators & inverses preserving `IsStabilizerState4` and `HasRank4ZiSplit4`
-/
import WirkungStabilizerRankT5.PluckerAlgebra

set_option maxHeartbeats 1200000
set_option maxRecDepth 200000

namespace Wirkung.StabilizerRankT5.Peel

open Wirkung.StabilizerRankT5
open Wirkung.StabilizerRankT5.Rays

-- ============================================================================
-- 1. CORE NIBBLE & BITWISE ARITHMETIC LEMMAS
-- ============================================================================

def ValidF5Word (w : Nat) : Prop :=
  w < 2 ^ 64 ∧ ∀ x < 16, nibFast w x < 5

theorem land_15_eq_mod16 (x : Nat) : x &&& 15 = x % 16 := by
  apply Nat.eq_of_testBit_eq; intro k
  change (x &&& 15).testBit k = (x % 2 ^ 4).testBit k
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow]
  rcases Decidable.em (k < 4) with hk | hk
  · have h15 : ∀ j : Fin 4, (15 : Nat).testBit j.val = true := by decide
    rw [h15 ⟨k, hk⟩, decide_eq_true hk, Bool.and_true, Bool.true_and]
  · have hge : 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 4 ≤ k by omega)
    rw [Nat.testBit_lt_two_pow (show 15 < 2 ^ k by omega), decide_eq_false hk, Bool.and_false, Bool.false_and]

theorem land_3_eq_mod4 (x : Nat) : x &&& 3 = x % 4 := by
  apply Nat.eq_of_testBit_eq; intro k
  change (x &&& 3).testBit k = (x % 2 ^ 2).testBit k
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow]
  rcases Decidable.em (k < 2) with hk | hk
  · have h3 : ∀ j : Fin 2, (3 : Nat).testBit j.val = true := by decide
    rw [h3 ⟨k, hk⟩, decide_eq_true hk, Bool.and_true, Bool.true_and]
  · have hge : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 2 ≤ k by omega)
    rw [Nat.testBit_lt_two_pow (show 3 < 2 ^ k by omega), decide_eq_false hk, Bool.and_false, Bool.false_and]

theorem nibFast_eq (w x : Nat) : nibFast w x = (w / 16 ^ x) % 16 := by
  dsimp only [nibFast]
  change (w >>> (4 * x)) &&& 15 = (w / 16 ^ x) % 16
  rw [Nat.shiftRight_eq_div_pow, land_15_eq_mod16]
  have hp : 2 ^ (4 * x) = 16 ^ x := by
    induction x with | zero => rfl | succ k ih => rw [Nat.mul_succ, Nat.pow_add, ih, Nat.pow_succ]; rfl
  rw [hp]

theorem nibFast_testBit (w x i : Nat) :
    (nibFast w x).testBit i = (decide (i < 4) && w.testBit (4 * x + i)) := by
  dsimp only [nibFast]
  change (((w >>> (4 * x)) &&& 15).testBit i) = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_comm]
  congr 1
  rcases Decidable.em (i < 4) with hi | hi
  · rw [decide_eq_true hi]
    revert hi; match i with | 0|1|2|3 => intro _; decide | _ + 4 => intro h; omega
  · rw [decide_eq_false hi]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 15 < 2 ^ 4 by decide)
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))

theorem nibFast_land (a b x : Nat) : nibFast (Nat.land a b) x = Nat.land (nibFast a x) (nibFast b x) := by
  apply Nat.eq_of_testBit_eq; intro i
  change (nibFast (a &&& b) x).testBit i = (nibFast a x &&& nibFast b x).testBit i
  rw [nibFast_testBit, Nat.testBit_and, Nat.testBit_and, nibFast_testBit, nibFast_testBit]
  cases decide (i < 4) <;> simp

theorem nibFast_lor (a b x : Nat) : nibFast (Nat.lor a b) x = Nat.lor (nibFast a x) (nibFast b x) := by
  apply Nat.eq_of_testBit_eq; intro i
  change (nibFast (a ||| b) x).testBit i = (nibFast a x ||| nibFast b x).testBit i
  rw [nibFast_testBit, Nat.testBit_or, Nat.testBit_or, nibFast_testBit, nibFast_testBit]
  cases decide (i < 4) <;> simp

theorem nibFast_xor (a b x : Nat) : nibFast (Nat.xor a b) x = Nat.xor (nibFast a x) (nibFast b x) := by
  apply Nat.eq_of_testBit_eq; intro i
  change (nibFast (a ^^^ b) x).testBit i = (nibFast a x ^^^ nibFast b x).testBit i
  rw [nibFast_testBit, Nat.testBit_xor, Nat.testBit_xor, nibFast_testBit, nibFast_testBit]
  cases decide (i < 4) <;> simp

private theorem land_zero_r (n : Nat) : Nat.land n 0 = 0 := Nat.and_zero n
private theorem lor_zero_l (n : Nat) : Nat.lor 0 n = n := Nat.zero_or n
private theorem lor_zero_r (n : Nat) : Nat.lor n 0 = n := Nat.or_zero n

theorem nibFast_ge16 {w : Nat} (hw : w < 2 ^ 64) {x : Nat} (hx : 16 ≤ x) : nibFast w x = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [nibFast_testBit, Nat.zero_testBit]
  have hlt : w < 2 ^ (4 * x + i) :=
    Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow hlt, Bool.and_false]

theorem pack16_eq_of_nib_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : ∀ x < 16, nibFast a x = nibFast b x) : a = b := by
  apply Nat.eq_of_testBit_eq; intro i
  rcases Decidable.em (i < 64) with hi | hi
  · have hq : i / 4 < 16 := by omega
    have hr : i % 4 < 4 := by omega
    have hn := congrArg (fun z => z.testBit (i % 4)) (h (i / 4) hq)
    rw [nibFast_testBit, nibFast_testBit, decide_eq_true hr, Bool.true_and, Bool.true_and] at hn
    have hidx : 4 * (i / 4) + i % 4 = i := by omega
    rwa [hidx] at hn
  · have h1 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
    have h2 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
    rw [h1, h2]

theorem nibFast_add_nocarry {a b : Nat}
    (h : ∀ x, nibFast a x + nibFast b x < 16) :
    ∀ x, nibFast (a + b) x = nibFast a x + nibFast b x := by
  suffices aux : ∀ x a b, (∀ y, (a / 16 ^ y) % 16 + (b / 16 ^ y) % 16 < 16) →
      ((a + b) / 16 ^ x) % 16 = (a / 16 ^ x) % 16 + (b / 16 ^ x) % 16 by
    intro x; rw [nibFast_eq, nibFast_eq, nibFast_eq]
    exact aux x a b (fun y => by rw [← nibFast_eq, ← nibFast_eq]; exact h y)
  intro x; induction x with
  | zero => intro a b hall; have h0 := hall 0; simp only [Nat.pow_zero, Nat.div_one] at h0 ⊢; omega
  | succ k ih =>
    intro a b hall
    have h0 := hall 0; simp only [Nat.pow_zero, Nat.div_one] at h0
    have hdiv : (a + b) / 16 = a / 16 + b / 16 := by omega
    have hpow : ∀ m z, z / 16 ^ (m + 1) = (z / 16) / 16 ^ m := fun m z => by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
    rw [hpow k, hpow k, hpow k, hdiv]
    refine ih (a / 16) (b / 16) (fun y => ?_)
    have hy := hall (y + 1); rwa [hpow y a, hpow y b] at hy

private theorem nib_le_imp_le : ∀ m u v, u < 16 ^ m → v < 16 ^ m →
    (∀ y, (v / 16 ^ y) % 16 ≤ (u / 16 ^ y) % 16) → v ≤ u := by
  intro m; induction m with
  | zero => intro u v hu hv _; simp at hu hv; omega
  | succ n ih =>
    intro u v hu hv hdig
    have hd0 := hdig 0; simp only [Nat.pow_zero, Nat.div_one] at hd0
    have hp : 16 ^ (n + 1) = 16 ^ n * 16 := rfl
    have hu' : u / 16 < 16 ^ n := by omega
    have hv' : v / 16 < 16 ^ n := by omega
    have hrec := ih (u / 16) (v / 16) hu' hv' (fun y => by
      have hy := hdig (y + 1)
      have hr : ∀ z, z / 16 ^ (y + 1) = (z / 16) / 16 ^ y := fun z => by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
      rwa [hr u, hr v] at hy)
    omega

theorem nibFast_sub_noborrow {a b : Nat}
    (h : ∀ x, nibFast b x ≤ nibFast a x) :
    ∀ x, nibFast (a - b) x = nibFast a x - nibFast b x := by
  suffices aux : ∀ x a b, (∀ y, (b / 16 ^ y) % 16 ≤ (a / 16 ^ y) % 16) →
      ((a - b) / 16 ^ x) % 16 = (a / 16 ^ x) % 16 - (b / 16 ^ x) % 16 by
    intro x; rw [nibFast_eq, nibFast_eq, nibFast_eq]
    exact aux x a b (fun y => by rw [← nibFast_eq, ← nibFast_eq]; exact h y)
  intro x; induction x with
  | zero =>
    intro a b hall
    have h0 := hall 0; simp only [Nat.pow_zero, Nat.div_one] at h0 ⊢
    have hlt : ∀ z, z < 16 ^ (z + 1) := fun z => by
      induction z with | zero => decide | succ n ih => have : 16 ^ (n + 2) = 16 ^ (n + 1) * 16 := rfl; omega
    have hp : ∀ i j, i ≤ j → 16 ^ i ≤ 16 ^ j := fun i j hij => by
      induction hij with | refl => exact Nat.le_refl _ | @step m _ ih => have : 16 ^ (m + 1) = 16 ^ m * 16 := rfl; omega
    let m := max (a + 1) (b + 1)
    have hle : b ≤ a := nib_le_imp_le m a b
      (Nat.lt_of_lt_of_le (hlt a) (hp _ _ (Nat.le_max_left _ _)))
      (Nat.lt_of_lt_of_le (hlt b) (hp _ _ (Nat.le_max_right _ _))) hall
    omega
  | succ k ih =>
    intro a b hall
    have h0 := hall 0; simp only [Nat.pow_zero, Nat.div_one] at h0
    have hdiv : (a - b) / 16 = a / 16 - b / 16 := by omega
    have hpow : ∀ m z, z / 16 ^ (m + 1) = (z / 16) / 16 ^ m := fun m z => by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
    rw [hpow k, hpow k, hpow k, hdiv]
    refine ih (a / 16) (b / 16) (fun y => ?_)
    have hy := hall (y + 1); rwa [hpow y a, hpow y b] at hy

theorem nibFast_mul_small {a c : Nat} (h : ∀ x, c * nibFast a x < 16) :
    ∀ x, nibFast (c * a) x = c * nibFast a x := by
  suffices aux : ∀ x a, (∀ y, c * ((a / 16 ^ y) % 16) < 16) →
      ((c * a) / 16 ^ x) % 16 = c * ((a / 16 ^ x) % 16) by
    intro x; rw [nibFast_eq, nibFast_eq]
    exact aux x a (fun y => by rw [← nibFast_eq]; exact h y)
  intro x; induction x with
  | zero =>
    intro a hall; have h0 := hall 0; simp only [Nat.pow_zero, Nat.div_one] at h0 ⊢
    have heq : c * a = c * (a % 16) + 16 * (c * (a / 16)) := by
      have ha : a = a % 16 + 16 * (a / 16) := by omega
      calc c * a = c * (a % 16 + 16 * (a / 16)) := by rw [← ha]
        _ = c * (a % 16) + c * (16 * (a / 16)) := Nat.mul_add _ _ _
        _ = c * (a % 16) + 16 * (c * (a / 16)) := by rw [← Nat.mul_assoc, Nat.mul_comm c 16, Nat.mul_assoc]
    rw [heq]; omega
  | succ k ih =>
    intro a hall; have h0 := hall 0; simp only [Nat.pow_zero, Nat.div_one] at h0
    have heq : c * a = c * (a % 16) + 16 * (c * (a / 16)) := by
      have ha : a = a % 16 + 16 * (a / 16) := by omega
      calc c * a = c * (a % 16 + 16 * (a / 16)) := by rw [← ha]
        _ = c * (a % 16) + c * (16 * (a / 16)) := Nat.mul_add _ _ _
        _ = c * (a % 16) + 16 * (c * (a / 16)) := by rw [← Nat.mul_assoc, Nat.mul_comm c 16, Nat.mul_assoc]
    have hdiv : (c * a) / 16 = c * (a / 16) := by rw [heq]; omega
    have hpow : ∀ m z, z / 16 ^ (m + 1) = (z / 16) / 16 ^ m := fun m z => by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
    rw [hpow k, hpow k, hdiv]
    refine ih (a / 16) (fun y => ?_)
    have hy := hall (y + 1); rwa [hpow y a] at hy

-- ============================================================================
-- 2. SOUNDNESS OF `mod5Fast`, `scaleRawFast`, `toQ14Fast`, `projKey`
-- ============================================================================

theorem nibFast_mod5Fast {w : Nat} (hw : w < 2 ^ 64) (hdig : ∀ x < 16, nibFast w x < 10) :
    (mod5Fast w < 2 ^ 64) ∧ (∀ x < 16, nibFast (mod5Fast w) x = nibFast w x % 5) := by
  have h3_fin : ∀ x : Fin 16, nibFast threeOnes x.val = 3 := by decide
  have h3 : ∀ x, nibFast threeOnes x = if x < 16 then 3 else 0 := fun x => by
    rcases Decidable.em (x < 16) with hx | hx
    · rw [if_pos hx]; exact h3_fin ⟨x, hx⟩
    · rw [if_neg hx]; exact nibFast_ge16 (by decide) (Nat.le_of_not_lt hx)
  have hnc : ∀ x, nibFast w x + nibFast threeOnes x < 16 := fun x => by
    rw [h3 x]; rcases Decidable.em (x < 16) with hx | hx
    · rw [if_pos hx]; have := hdig x hx; omega
    · rw [if_neg hx, nibFast_ge16 hw (Nat.le_of_not_lt hx)]; omega
  have hadd := nibFast_add_nocarry hnc
  let mask := Nat.shiftRight (Nat.land (Nat.add w threeOnes) eightOnes) 3
  have h8_fin : ∀ k : Fin 64, eightOnes.testBit k.val = decide (k.val % 4 = 3) := by decide
  have h8_tb : ∀ k, eightOnes.testBit k = (decide (k < 64) && decide (k % 4 = 3)) := fun k => by
    rcases Decidable.em (k < 64) with hk | hk
    · rw [decide_eq_true hk, Bool.true_and]; exact h8_fin ⟨k, hk⟩
    · rw [decide_eq_false hk, Bool.false_and]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show eightOnes < 2 ^ 64 by decide)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)))
  have hmask : ∀ x, nibFast mask x = if x < 16 then (if 5 ≤ nibFast w x then 1 else 0) else 0 := by
    intro x; apply Nat.eq_of_testBit_eq; intro i
    rw [nibFast_testBit]
    change (decide (i < 4) && ((((w + threeOnes) &&& eightOnes) >>> 3).testBit (4 * x + i))) = _
    rw [Nat.testBit_shiftRight, Nat.testBit_and, h8_tb]
    cases i with
    | zero =>
      simp only [Nat.add_zero, show decide (0 < 4) = true by decide, Bool.true_and,
                 decide_eq_true (show (3 + 4 * x) % 4 = 3 by omega), Bool.and_true]
      rcases Decidable.em (x < 16) with hx | hx
      · simp only [hx, ite_true]
        rw [decide_eq_true (show 3 + 4 * x < 64 by omega), Bool.and_true]
        have htb : (w + threeOnes).testBit (3 + 4 * x) = (nibFast (w + threeOnes) x).testBit 3 := by
          rw [nibFast_testBit, show decide (3 < 4) = true by decide, Bool.true_and, Nat.add_comm 3 (4 * x)]
        rw [htb, hadd x, h3 x]; simp only [hx, ite_true]
        have hd : nibFast w x < 10 := hdig x hx
        have hcheck : ∀ d : Fin 10, (d.val + 3).testBit 3 = (if 5 ≤ d.val then 1 else 0).testBit 0 := by decide
        exact hcheck ⟨nibFast w x, hd⟩
      · simp only [hx, ite_false]
        rw [decide_eq_false (show ¬(3 + 4 * x < 64) by omega), Bool.and_false, Nat.zero_testBit]
    | succ i' =>
      have hrhs : (if x < 16 then (if 5 ≤ nibFast w x then 1 else 0) else 0).testBit (i' + 1) = false := by
        split
        · split
          · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
          · exact Nat.zero_testBit _
        · exact Nat.zero_testBit _
      rw [hrhs]
      rcases Decidable.em (i' < 3) with hi | hi
      · rw [decide_eq_false (show ¬((3 + (4 * x + (i' + 1))) % 4 = 3) by omega), Bool.and_false, Bool.and_false, Bool.and_false]
      · rw [decide_eq_false (show ¬(i' + 1 < 4) by omega), Bool.false_and]
  have h5m := nibFast_mul_small (c := 5) (a := mask) (fun x => by rw [hmask x]; split <;> (try split) <;> omega)
  have hnb : ∀ x, nibFast (5 * mask) x ≤ nibFast w x := fun x => by
    rw [h5m x, hmask x]; rcases Decidable.em (x < 16) with hx | hx
    · rw [if_pos hx]; split <;> omega
    · rw [if_neg hx]; omega
  have hsub := nibFast_sub_noborrow hnb
  refine ⟨by dsimp only [mod5Fast]; change w - 5 * mask < 2 ^ 64; omega, fun x hx => ?_⟩
  dsimp only [mod5Fast]; change nibFast (w - 5 * mask) x = nibFast w x % 5
  rw [hsub x, h5m x, hmask x, if_pos hx]
  have hd := hdig x hx; split <;> omega

private theorem lt64_of_top_lt {u : Nat} (hu : u < 2 ^ 64) (k : Nat) (hk : nibFast u 15 < k) :
    u < k * 16 ^ 15 := by
  have h15 : (16 ^ 15 : Nat) * 16 = 2 ^ 64 := by decide
  rw [nibFast_eq] at hk
  have hlt16 : u / 16 ^ 15 < 16 := by omega
  have hdiv : u / 16 ^ 15 < k := by omega
  have h1 : (u / 16 ^ 15) * 16 ^ 15 + u % 16 ^ 15 = u := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod u (16 ^ 15)
  have h2 : u % 16 ^ 15 < 16 ^ 15 := Nat.mod_lt u (by decide)
  have h3 : (u / 16 ^ 15 + 1) * 16 ^ 15 ≤ k * 16 ^ 15 := Nat.mul_le_mul_right _ hdiv
  rw [Nat.add_mul, Nat.one_mul] at h3
  omega

private theorem scaleRawFast_eq_0 {p w : Nat} (h : Nat.land p 3 = 0) :
    scaleRawFast p w = w := by unfold scaleRawFast; rw [h]; split <;> first | rfl | contradiction

private theorem scaleRawFast_eq_1 {p w : Nat} (h : Nat.land p 3 = 1) :
    scaleRawFast p w = mod5Fast (Nat.mul 2 w) := by unfold scaleRawFast; rw [h]; split <;> first | rfl | contradiction

private theorem scaleRawFast_eq_2 {p w : Nat} (h : Nat.land p 3 = 2) :
    scaleRawFast p w = mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 w))) := by unfold scaleRawFast; rw [h]; split <;> first | rfl | contradiction

private theorem scaleRawFast_eq_3 {p w : Nat} (h : Nat.land p 3 = 3) :
    scaleRawFast p w = mod5Fast (Nat.add w (mod5Fast (Nat.mul 2 w))) := by unfold scaleRawFast; rw [h]; split <;> first | rfl | contradiction

private theorem scaleRawFast_1 (u : Nat) : scaleRawFast 1 u = mod5Fast (Nat.mul 2 u) :=
  scaleRawFast_eq_1 (by decide)

private theorem scaleRawFast_2 (u : Nat) : scaleRawFast 2 u = mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 u))) :=
  scaleRawFast_eq_2 (by decide)

private theorem scaleRawFast_3 (u : Nat) : scaleRawFast 3 u = mod5Fast (Nat.add u (mod5Fast (Nat.mul 2 u))) :=
  scaleRawFast_eq_3 (by decide)

theorem validF5Word_scaleRawFast {w : Nat} (hw : ValidF5Word w) (p : Nat) :
    ValidF5Word (scaleRawFast p w) ∧
    ∀ x : Fin 16, wordToZi (scaleRawFast p w) x = iPow p * wordToZi w x := by
  have h15 : (16 ^ 15 : Nat) * 16 = 2 ^ 64 := by decide
  have hstep2 : ∀ u, ValidF5Word u → ValidF5Word (mod5Fast (Nat.mul 2 u)) ∧
      ∀ x < 16, nibFast (mod5Fast (Nat.mul 2 u)) x = (2 * nibFast u x) % 5 := by
    intro u hu
    have hmul := nibFast_mul_small (c := 2) (a := u) (fun x => by
      rcases Decidable.em (x < 16) with hx | hx
      · have := hu.2 x hx; omega
      · rw [nibFast_ge16 hu.1 (Nat.le_of_not_lt hx)]; omega)
    have hlt5 : u < 5 * 16 ^ 15 := lt64_of_top_lt hu.1 5 (hu.2 15 (by decide))
    have hlt64 : 2 * u < 2 ^ 64 := by omega
    obtain ⟨hm64, hmd⟩ := nibFast_mod5Fast hlt64 (fun x hx => by rw [hmul x]; have := hu.2 x hx; omega)
    refine ⟨⟨hm64, fun x hx => by change nibFast (mod5Fast (2 * u)) x < 5; rw [hmd x hx]; exact Nat.mod_lt _ (by decide)⟩,
            fun x hx => by change nibFast (mod5Fast (2 * u)) x = _; rw [hmd x hx, hmul x]⟩
  have hzi0 : ∀ d : Fin 5, ziOfF5 d.val = iPow 0 * ziOfF5 d.val := by decide
  have hzi1 : ∀ d : Fin 5, ziOfF5 ((2 * d.val) % 5) = iPow 1 * ziOfF5 d.val := by decide
  have hzi2 : ∀ d : Fin 5, ziOfF5 ((2 * ((2 * d.val) % 5)) % 5) = iPow 2 * ziOfF5 d.val := by decide
  have hzi3 : ∀ d : Fin 5, ziOfF5 ((d.val + (2 * d.val) % 5) % 5) = iPow 3 * ziOfF5 d.val := by decide
  have hpmod : Nat.land p 3 = p % 4 := land_3_eq_mod4 p
  have hiPow_mod : iPow p = iPow (p % 4) := by dsimp only [iPow]; rw [Nat.mod_mod]
  rw [hiPow_mod]
  have hq4 : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
  rcases hq4 with hq | hq | hq | hq
  · rw [scaleRawFast_eq_0 (by rw [hpmod, hq]), hq]
    exact ⟨hw, fun x => hzi0 ⟨nibFast w x.val, hw.2 x.val x.isLt⟩⟩
  · rw [scaleRawFast_eq_1 (by rw [hpmod, hq]), hq]
    obtain ⟨hv1, hn1⟩ := hstep2 w hw
    exact ⟨hv1, fun x => by dsimp only [wordToZi]; rw [hn1 x.val x.isLt]; exact hzi1 ⟨nibFast w x.val, hw.2 x.val x.isLt⟩⟩
  · rw [scaleRawFast_eq_2 (by rw [hpmod, hq]), hq]
    obtain ⟨hv1, hn1⟩ := hstep2 w hw
    obtain ⟨hv2, hn2⟩ := hstep2 (mod5Fast (Nat.mul 2 w)) hv1
    exact ⟨hv2, fun x => by dsimp only [wordToZi]; rw [hn2 x.val x.isLt, hn1 x.val x.isLt]; exact hzi2 ⟨nibFast w x.val, hw.2 x.val x.isLt⟩⟩
  · rw [scaleRawFast_eq_3 (by rw [hpmod, hq]), hq]
    obtain ⟨hv1, hn1⟩ := hstep2 w hw
    have hnc : ∀ x, nibFast w x + nibFast (mod5Fast (Nat.mul 2 w)) x < 16 := fun x => by
      rcases Decidable.em (x < 16) with hx | hx
      · have := hw.2 x hx; have := hv1.2 x hx; omega
      · rw [nibFast_ge16 hw.1 (Nat.le_of_not_lt hx), nibFast_ge16 hv1.1 (Nat.le_of_not_lt hx)]; omega
    have hadd := nibFast_add_nocarry hnc
    have h1 := lt64_of_top_lt hw.1 5 (hw.2 15 (by decide))
    have h2 := lt64_of_top_lt hv1.1 5 (hv1.2 15 (by decide))
    have hlt64 : w + mod5Fast (Nat.mul 2 w) < 2 ^ 64 := by omega
    obtain ⟨hm64, hmd⟩ := nibFast_mod5Fast hlt64 (fun x hx => by rw [hadd x]; have := hw.2 x hx; have := hv1.2 x hx; omega)
    refine ⟨⟨hm64, fun x hx => by change nibFast (mod5Fast (w + mod5Fast (Nat.mul 2 w))) x < 5; rw [hmd x hx]; exact Nat.mod_lt _ (by decide)⟩, fun x => ?_⟩
    dsimp only [wordToZi]
    change ziOfF5 (nibFast (mod5Fast (w + mod5Fast (Nat.mul 2 w))) x.val) = _
    rw [hmd x.val x.isLt, hadd x.val, hn1 x.val x.isLt]
    exact hzi3 ⟨nibFast w x.val, hw.2 x.val x.isLt⟩

def q4Zi (v : Fin 16 → Zi) (x : Fin 16) : Zi :=
  quotVecZi evenZi oddZi (fun y => invDiag y * v y) x

private theorem land_f_lt16 (d : Nat) (hd : d < 16) : Nat.land d 15 = d := by
  change d &&& 15 = d; rw [land_15_eq_mod16]; exact Nat.mod_eq_of_lt hd

theorem toQ14Fast_nib {w : Nat} (hw : ValidF5Word w) :
    ValidF5Word (toQ14Fast w) ∧
    ∀ x : Fin 16, nibFast (toQ14Fast w) x.val = (Zi.phi (q4Zi (wordToZi w) x)).val := by
  let m1 : Nat := 0x0000000F000F0FFF
  let m3 : Nat := 0x0FFFFFF0FFF0F000
  let m4 : Nat := 0xF000000000000000
  have hmask : ∀ x : Fin 16,
      nibFast m1 x.val = (if weight x.val / 2 = 0 then 15 else 0) ∧
      nibFast m3 x.val = (if weight x.val / 2 = 1 then 15 else 0) ∧
      nibFast m4 x.val = (if weight x.val / 2 = 2 then 15 else 0) := by decide
  have hlt_m : ∀ u m, u < 2 ^ 64 → Nat.land u m < 2 ^ 64 := fun u m hu =>
    Nat.lt_of_le_of_lt Nat.and_le_left hu
  have hw1_v : ValidF5Word (Nat.land w m1) := ⟨hlt_m w m1 hw.1, fun x hx => by
    rw [nibFast_land, (hmask ⟨x, hx⟩).1]; split
    · rw [land_f_lt16 _ (by have := hw.2 x hx; omega)]; exact hw.2 x hx
    · rw [land_zero_r]; omega⟩
  have hw3_v : ValidF5Word (Nat.land w m3) := ⟨hlt_m w m3 hw.1, fun x hx => by
    rw [nibFast_land, (hmask ⟨x, hx⟩).2.1]; split
    · rw [land_f_lt16 _ (by have := hw.2 x hx; omega)]; exact hw.2 x hx
    · rw [land_zero_r]; omega⟩
  have hw4_v : ValidF5Word (Nat.land w m4) := ⟨hlt_m w m4 hw.1, fun x hx => by
    rw [nibFast_land, (hmask ⟨x, hx⟩).2.2]; split
    · rw [land_f_lt16 _ (by have := hw.2 x hx; omega)]; exact hw.2 x hx
    · rw [land_zero_r]; omega⟩
  let r3 := mod5Fast (Nat.add (Nat.land w m3) (mod5Fast (Nat.mul 2 (Nat.land w m3))))
  let r4 := mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 (Nat.land w m4))))
  obtain ⟨hr3_v, hr3_z⟩ := validF5Word_scaleRawFast hw3_v 3
  obtain ⟨hr4_v, hr4_z⟩ := validF5Word_scaleRawFast hw4_v 2
  rw [scaleRawFast_3] at hr3_v hr3_z
  rw [scaleRawFast_2] at hr4_v hr4_z
  have hzi_inj : ∀ r d : Fin 5, ziOfF5 r.val = iPow 3 * ziOfF5 d.val → r.val = (3 * d.val) % 5 := by decide
  have hzi_inj4 : ∀ r d : Fin 5, ziOfF5 r.val = iPow 2 * ziOfF5 d.val → r.val = (4 * d.val) % 5 := by decide
  have hr3_nib : ∀ x : Fin 16, nibFast r3 x.val = if weight x.val / 2 = 1 then (3 * nibFast w x.val) % 5 else 0 := by
    intro x
    have h : nibFast r3 x.val = (3 * nibFast (Nat.land w m3) x.val) % 5 :=
      hzi_inj ⟨nibFast r3 x.val, hr3_v.2 x.val x.isLt⟩ ⟨nibFast (Nat.land w m3) x.val, hw3_v.2 x.val x.isLt⟩ (hr3_z x)
    rw [h, nibFast_land, (hmask x).2.1]; split
    · rw [land_f_lt16 _ (by have := hw.2 x.val x.isLt; omega)]
    · rw [land_zero_r]
  have hr4_nib : ∀ x : Fin 16, nibFast r4 x.val = if weight x.val / 2 = 2 then (4 * nibFast w x.val) % 5 else 0 := by
    intro x
    have h : nibFast r4 x.val = (4 * nibFast (Nat.land w m4) x.val) % 5 :=
      hzi_inj4 ⟨nibFast r4 x.val, hr4_v.2 x.val x.isLt⟩ ⟨nibFast (Nat.land w m4) x.val, hw4_v.2 x.val x.isLt⟩ (hr4_z x)
    rw [h, nibFast_land, (hmask x).2.2]; split
    · rw [land_f_lt16 _ (by have := hw.2 x.val x.isLt; omega)]
    · rw [land_zero_r]
  let rot := Nat.add (Nat.land w m1) (Nat.add r3 r4)
  have hnc34 : ∀ x, nibFast r3 x + nibFast r4 x < 16 := fun x => by
    rcases Decidable.em (x < 16) with hx | hx
    · rw [hr3_nib ⟨x, hx⟩, hr4_nib ⟨x, hx⟩]; split <;> split <;> omega
    · rw [nibFast_ge16 hr3_v.1 (Nat.le_of_not_lt hx), nibFast_ge16 hr4_v.1 (Nat.le_of_not_lt hx)]; omega
  have hadd34 := nibFast_add_nocarry hnc34
  have hnc1 : ∀ x, nibFast (Nat.land w m1) x + nibFast (r3 + r4) x < 16 := fun x => by
    rw [hadd34 x]; rcases Decidable.em (x < 16) with hx | hx
    · have := hw1_v.2 x hx; rw [hr3_nib ⟨x, hx⟩, hr4_nib ⟨x, hx⟩]; split <;> split <;> omega
    · rw [nibFast_ge16 hw1_v.1 (Nat.le_of_not_lt hx), nibFast_ge16 hr3_v.1 (Nat.le_of_not_lt hx), nibFast_ge16 hr4_v.1 (Nat.le_of_not_lt hx)]; omega
  have hadd_rot := nibFast_add_nocarry hnc1
  have hinv_fin : ∀ x : Fin 16, invDiag x = match weight x.val / 2 with | 0 => ⟨1, 0⟩ | 1 => ⟨0, -1⟩ | _ => ⟨-1, 0⟩ := by decide
  have hwt_lt : ∀ x : Fin 16, weight x.val / 2 < 3 := by decide
  have hrot_check : ∀ (h : Fin 3) (d : Fin 5),
      (if h.val = 0 then d.val else 0) + ((if h.val = 1 then (3 * d.val) % 5 else 0) + (if h.val = 2 then (4 * d.val) % 5 else 0)) =
      (Zi.phi ((match h.val with | 0 => ⟨1, 0⟩ | 1 => ⟨0, -1⟩ | _ => ⟨-1, 0⟩) * ziOfF5 d.val)).val := by decide
  have hrot_nib : ∀ x : Fin 16, nibFast rot x.val = (Zi.phi (invDiag x * wordToZi w x)).val := by
    intro x; change nibFast (Nat.land w m1 + (r3 + r4)) x.val = _
    rw [hadd_rot x.val, hadd34 x.val, nibFast_land, (hmask x).1, hr3_nib x, hr4_nib x]
    have h1 : Nat.land (nibFast w x.val) (if weight x.val / 2 = 0 then 15 else 0) = if weight x.val / 2 = 0 then nibFast w x.val else 0 := by
      split
      · exact land_f_lt16 _ (by have := hw.2 x.val x.isLt; omega)
      · exact land_zero_r _
    rw [h1]; dsimp only [wordToZi]; rw [hinv_fin x]
    exact hrot_check ⟨weight x.val / 2, hwt_lt x⟩ ⟨nibFast w x.val, hw.2 x.val x.isLt⟩
  have hrot_ge16 : ∀ x ≥ 16, nibFast rot x = 0 := fun x hx => by
    change nibFast (Nat.land w m1 + (r3 + r4)) x = 0
    rw [hadd_rot x, hadd34 x, nibFast_ge16 hw1_v.1 hx, nibFast_ge16 hr3_v.1 hx, nibFast_ge16 hr4_v.1 hx]
  have h15 : (16 ^ 15 : Nat) * 16 = 2 ^ 64 := by decide
  have hrot_lt : rot < 5 * 16 ^ 15 := by
    have hm1_lt : Nat.land w m1 < 16 ^ 15 := Nat.lt_of_le_of_lt Nat.and_le_right (show m1 < 16 ^ 15 by decide)
    have hr3_lt : r3 < 16 ^ 15 := lt64_of_top_lt hr3_v.1 1 (by rw [hr3_nib ⟨15, by decide⟩]; simp only [show weight 15 / 2 ≠ 1 by decide, ite_false]; omega)
    have hr4_lt : r4 < 5 * 16 ^ 15 := lt64_of_top_lt hr4_v.1 5 (hr4_v.2 15 (by decide))
    have hrot_lt64 : rot < 2 ^ 64 := by dsimp only [rot]; change Nat.land w m1 + (r3 + r4) < 2 ^ 64; omega
    exact lt64_of_top_lt hrot_lt64 5 (by rw [hrot_nib ⟨15, by decide⟩]; exact (Zi.phi _).isLt)
  have hs_eq : ∀ d : Fin 5, (match d.val with | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 2 | _ => 1) = (5 - d.val) % 5 := by decide
  have hmain : ∀ (s0 s1 : Nat),
      s0 = (5 - (Zi.phi (invDiag 0 * wordToZi w 0)).val) % 5 →
      s1 = (5 - (Zi.phi (invDiag 1 * wordToZi w 1)).val) % 5 →
      ValidF5Word (mod5Fast (Nat.add rot (Nat.add (Nat.mul s0 evenMask1) (Nat.mul s1 oddMask1)))) ∧
      ∀ x : Fin 16, nibFast (mod5Fast (Nat.add rot (Nat.add (Nat.mul s0 evenMask1) (Nat.mul s1 oddMask1)))) x.val =
        (Zi.phi (q4Zi (wordToZi w) x)).val := by
    intro s0 s1 hs0_eq hs1_eq
    have hs0_lt : s0 < 5 := by rw [hs0_eq]; exact Nat.mod_lt _ (by decide)
    have hs1_lt : s1 < 5 := by rw [hs1_eq]; exact Nat.mod_lt _ (by decide)
    have hev_fin : ∀ x : Fin 16, nibFast evenMask1 x.val = if weight x.val % 2 = 0 then 1 else 0 := by decide
    have hod_fin : ∀ x : Fin 16, nibFast oddMask1 x.val = if weight x.val % 2 = 1 then 1 else 0 := by decide
    have hev_nib : ∀ x, nibFast evenMask1 x = if x < 16 then (if weight x % 2 = 0 then 1 else 0) else 0 := fun x => by
      rcases Decidable.em (x < 16) with hx | hx
      · simp only [hx, ite_true]; exact hev_fin ⟨x, hx⟩
      · simp only [hx, ite_false]; exact nibFast_ge16 (by decide) (Nat.le_of_not_lt hx)
    have hod_nib : ∀ x, nibFast oddMask1 x = if x < 16 then (if weight x % 2 = 1 then 1 else 0) else 0 := fun x => by
      rcases Decidable.em (x < 16) with hx | hx
      · simp only [hx, ite_true]; exact hod_fin ⟨x, hx⟩
      · simp only [hx, ite_false]; exact nibFast_ge16 (by decide) (Nat.le_of_not_lt hx)
    have hms0 := nibFast_mul_small (c := s0) (a := evenMask1) (fun x => by rw [hev_nib x]; split <;> (try split) <;> omega)
    have hms1 := nibFast_mul_small (c := s1) (a := oddMask1) (fun x => by rw [hod_nib x]; split <;> (try split) <;> omega)
    have hnc_eo : ∀ x, nibFast (s0 * evenMask1) x + nibFast (s1 * oddMask1) x < 16 := fun x => by
      rw [hms0 x, hms1 x, hev_nib x, hod_nib x]
      rcases Decidable.em (x < 16) with hx | hx
      · simp only [hx, ite_true]; split <;> split <;> omega
      · simp only [hx, ite_false]; omega
    have hadd_eo := nibFast_add_nocarry hnc_eo
    have hnc_all : ∀ x, nibFast rot x + nibFast (s0 * evenMask1 + s1 * oddMask1) x < 16 := fun x => by
      rw [hadd_eo x, hms0 x, hms1 x, hev_nib x, hod_nib x]
      rcases Decidable.em (x < 16) with hx | hx
      · simp only [hx, ite_true]; have hr5 : nibFast rot x < 5 := by rw [hrot_nib ⟨x, hx⟩]; exact (Zi.phi _).isLt
        rcases Decidable.em (weight x % 2 = 0) with hp | hp
        · simp only [hp, ite_true, show (0 : Nat) ≠ 1 by decide, ite_false, Nat.mul_zero, Nat.mul_one]; omega
        · have hp1 : weight x % 2 = 1 := by omega
          simp only [hp1, ite_true, show (1 : Nat) ≠ 0 by decide, ite_false, Nat.mul_zero, Nat.mul_one]; omega
      · simp only [hx, ite_false, hrot_ge16 x (Nat.le_of_not_lt hx)]; omega
    have hadd_all := nibFast_add_nocarry hnc_all
    have hlt64_all : rot + (s0 * evenMask1 + s1 * oddMask1) < 2 ^ 64 := by
      have hev_lt : 4 * evenMask1 < 5 * 16 ^ 15 := by decide
      have hod_lt : 4 * oddMask1 < 4 * 16 ^ 15 := by decide
      have hs0e : s0 * evenMask1 ≤ 4 * evenMask1 := Nat.mul_le_mul_right evenMask1 (by omega)
      have hs1o : s1 * oddMask1 ≤ 4 * oddMask1 := Nat.mul_le_mul_right oddMask1 (by omega)
      omega
    obtain ⟨hm64, hmd⟩ := nibFast_mod5Fast hlt64_all (fun x hx => by
      rw [hadd_all x, hadd_eo x, hms0 x, hms1 x, hev_nib x, hod_nib x]
      simp only [hx, ite_true]
      have hr5 : nibFast rot x < 5 := by rw [hrot_nib ⟨x, hx⟩]; exact (Zi.phi _).isLt
      rcases Decidable.em (weight x % 2 = 0) with hp | hp
      · simp only [hp, ite_true, show (0 : Nat) ≠ 1 by decide, ite_false, Nat.mul_zero, Nat.mul_one]; omega
      · have hp1 : weight x % 2 = 1 := by omega
        simp only [hp1, ite_true, show (1 : Nat) ≠ 0 by decide, ite_false, Nat.mul_zero, Nat.mul_one]; omega)
    refine ⟨⟨hm64, fun x hx => by change nibFast (mod5Fast (rot + (s0 * evenMask1 + s1 * oddMask1))) x < 5; rw [hmd x hx]; exact Nat.mod_lt _ (by decide)⟩, ?_⟩
    intro x
    change nibFast (mod5Fast (rot + (s0 * evenMask1 + s1 * oddMask1))) x.val = (Zi.phi (q4Zi (wordToZi w) x)).val
    rw [hmd x.val x.isLt, hadd_all x.val, hadd_eo x.val, hms0 x.val, hms1 x.val, hev_nib x.val, hod_nib x.val]
    simp only [x.isLt, ite_true]
    dsimp only [q4Zi, quotVecZi]
    rw [Zi.phi_sub, Zi.phi_sub, Zi.phi_mul _ (evenZi x), Zi.phi_mul _ (oddZi x)]
    have hev_phi : ∀ y : Fin 16, Zi.phi (evenZi y) = if weight y.val % 2 = 0 then 1 else 0 := by decide
    have hod_phi : ∀ y : Fin 16, Zi.phi (oddZi y) = if weight y.val % 2 = 1 then 1 else 0 := by decide
    rw [hev_phi x, hod_phi x, hrot_nib x, hs0_eq, hs1_eq]
    have hf5_ev : ∀ a b c : Fin 5, (a.val + (5 - b.val) % 5) % 5 = (a - b * 1 - c * 0).val := by decide
    have hf5_od : ∀ a b c : Fin 5, (a.val + (5 - c.val) % 5) % 5 = (a - b * 0 - c * 1).val := by decide
    have hpar : weight x.val % 2 = 0 ∨ weight x.val % 2 = 1 := by omega
    rcases hpar with hp | hp
    · simp only [hp, ite_true, show (0 : Nat) ≠ 1 by decide, ite_false, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      exact hf5_ev _ _ _
    · simp only [hp, ite_true, show (1 : Nat) ≠ 0 by decide, ite_false, Nat.mul_one, Nat.mul_zero, Nat.zero_add]
      exact hf5_od _ _ _
  unfold toQ14Fast
  refine hmain _ _ ?_ ?_
  · have h0 : Nat.land rot 15 = (Zi.phi (invDiag 0 * wordToZi w 0)).val := by
      change nibFast rot 0 = _; exact hrot_nib ⟨0, by decide⟩
    have h5 : (Zi.phi (invDiag 0 * wordToZi w 0)).val < 5 := (Zi.phi _).isLt
    generalize Nat.land (Nat.add (Nat.land w 0x0000000F000F0FFF)
      (Nat.add (mod5Fast (Nat.add (Nat.land w 0x0FFFFFF0FFF0F000) (mod5Fast (Nat.mul 2 (Nat.land w 0x0FFFFFF0FFF0F000)))))
               (mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 (Nat.land w 0xF000000000000000))))))) 15 = d0 at h0 ⊢
    rcases (by omega : d0 = 0 ∨ d0 = 1 ∨ d0 = 2 ∨ d0 = 3 ∨ d0 = 4) with rfl | rfl | rfl | rfl | rfl <;>
      (split <;> first | omega | contradiction)
  · have h1 : Nat.land (Nat.shiftRight rot 4) 15 = (Zi.phi (invDiag 1 * wordToZi w 1)).val := by
      change nibFast rot 1 = _; exact hrot_nib ⟨1, by decide⟩
    have h5 : (Zi.phi (invDiag 1 * wordToZi w 1)).val < 5 := (Zi.phi _).isLt
    generalize Nat.land (Nat.shiftRight (Nat.add (Nat.land w 0x0000000F000F0FFF)
      (Nat.add (mod5Fast (Nat.add (Nat.land w 0x0FFFFFF0FFF0F000) (mod5Fast (Nat.mul 2 (Nat.land w 0x0FFFFFF0FFF0F000)))))
               (mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 (Nat.land w 0xF000000000000000))))))) 4) 15 = d1 at h1 ⊢
    rcases (by omega : d1 = 0 ∨ d1 = 1 ∨ d1 = 2 ∨ d1 = 3 ∨ d1 = 4) with rfl | rfl | rfl | rfl | rfl <;>
      (split <;> first | omega | contradiction)

theorem checkAddTbl_sound {qRep piv a1 a2 a3 a4 : Nat}
    (hq : ValidF5Word qRep) (h : checkAddTbl qRep piv a1 a2 a3 a4 = true) :
    nibFast qRep piv ≠ 0 ∧ piv < 16 ∧
    ∀ c < 5, ∀ x < 16,
      nibFast (match c with | 0 => 0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4) x =
        (5 - (((nibFast qRep x * (invFin5 ⟨nibFast qRep piv, by
          rcases Decidable.em (piv < 16) with hp | hp
          · exact hq.2 piv hp
          · rw [nibFast_ge16 hq.1 (Nat.le_of_not_lt hp)]; omega⟩).val) % 5) * c) % 5) % 5 := by
  dsimp only [checkAddTbl] at h
  cases hv : Nat.beq (nibFast qRep piv) 0 with
  | true => simp [hv] at h
  | false =>
    simp only [hv, Bool.false_eq_true, ite_false] at h
    have hvnz : nibFast qRep piv ≠ 0 := fun hz => by rw [hz] at hv; cases hv
    have hp16 : piv < 16 := by
      rcases Decidable.em (piv < 16) with hp | hp
      · exact hp
      · exact False.elim (hvnz (nibFast_ge16 hq.1 (Nat.le_of_not_lt hp)))
    have hv5 : nibFast qRep piv < 5 := hq.2 piv hp16
    have hiv : (match nibFast qRep piv with | 1 => 1 | 2 => 3 | 3 => 2 | _ => 4) =
        (invFin5 ⟨nibFast qRep piv, hv5⟩).val := by
      have hch : ∀ v : Fin 5, v.val ≠ 0 → (match v.val with | 1 => 1 | 2 => 3 | 3 => 2 | _ => 4) = (invFin5 v).val := by decide
      exact hch ⟨nibFast qRep piv, hv5⟩ hvnz
    have hgo : ∀ n, checkAddTbl.go qRep a1 a2 a3 a4
        (match nibFast qRep piv with | 1 => 1 | 2 => 3 | 3 => 2 | _ => 4) n = true →
        ∀ x < n,
          let vn := (nibFast qRep x * (invFin5 ⟨nibFast qRep piv, hv5⟩).val) % 5
          nibFast a1 x = (5 - vn) % 5 ∧ nibFast a2 x = (10 - 2 * vn) % 5 ∧
          nibFast a3 x = (15 - 3 * vn) % 5 ∧ nibFast a4 x = (20 - 4 * vn) % 5 := by
      intro n; induction n with
      | zero => intro _ x hx; exact False.elim (Nat.not_lt_zero x hx)
      | succ k ih =>
        intro hh x hx
        dsimp only [checkAddTbl.go] at hh
        obtain ⟨h1, hrest⟩ := Bool.and_eq_true_iff.mp hh
        obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.mp h1
        obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h123
        obtain ⟨hb1, hb2⟩ := Bool.and_eq_true_iff.mp h12
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
        | inl hlt => exact ih hrest x hlt
        | inr heq =>
          subst heq
          exact ⟨by have := Nat.eq_of_beq_eq_true hb1; rwa [hiv] at this,
                 by have := Nat.eq_of_beq_eq_true hb2; rwa [hiv] at this,
                 by have := Nat.eq_of_beq_eq_true h3;  rwa [hiv] at this,
                 by have := Nat.eq_of_beq_eq_true h4;  rwa [hiv] at this⟩
    have hall := hgo 16 h
    refine ⟨hvnz, hp16, fun c hc x hx => ?_⟩
    obtain ⟨ea1, ea2, ea3, ea4⟩ := hall x hx
    have hvn5 : (nibFast qRep x * (invFin5 ⟨nibFast qRep piv, hv5⟩).val) % 5 < 5 := Nat.mod_lt _ (by decide)
    generalize (nibFast qRep x * (invFin5 ⟨nibFast qRep piv, hv5⟩).val) % 5 = vn at hvn5 ea1 ea2 ea3 ea4 ⊢
    have hc5 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases hc5 with rfl | rfl | rfl | rfl | rfl
    · change nibFast 0 x = (5 - (vn * 0) % 5) % 5; rw [nibFast_eq]; simp
    · change nibFast a1 x = (5 - (vn * 1) % 5) % 5; rw [ea1]; omega
    · change nibFast a2 x = (5 - (vn * 2) % 5) % 5; rw [ea2]; omega
    · change nibFast a3 x = (5 - (vn * 3) % 5) % 5; rw [ea3]; omega
    · change nibFast a4 x = (5 - (vn * 4) % 5) % 5; rw [ea4]; omega

private theorem minNat_eq_min (a b : Nat) : minNat a b = min a b := by
  dsimp only [minNat]
  rcases Decidable.em (a ≤ b) with hle | hle
  · rw [Nat.ble_eq.mpr hle, Nat.min_eq_left hle]
  · have hf : Nat.ble a b = false := by
      cases hb : Nat.ble a b
      · rfl
      · exact False.elim (hle (Nat.ble_eq.mp hb))
    rw [hf, Nat.min_eq_right (by omega)]

private theorem minNat_comm (a b : Nat) : minNat a b = minNat b a := by
  rw [minNat_eq_min, minNat_eq_min, Nat.min_comm]

private theorem min4_rot (a b c d : Nat) :
    minNat (minNat a b) (minNat c d) = minNat (minNat b c) (minNat d a) := by
  simp only [minNat_eq_min, Nat.min_comm, Nat.min_left_comm]

theorem projKey_sound {qRep piv a1 a2 a3 a4 : Nat}
    (hqRep : ValidF5Word qRep)
    (ha1 : a1 < 2 ^ 64) (ha2 : a2 < 2 ^ 64) (ha3 : a3 < 2 ^ 64) (ha4 : a4 < 2 ^ 64)
    (htbl : checkAddTbl qRep piv a1 a2 a3 a4 = true) :
    let hp16 : piv < 16 := (checkAddTbl_sound hqRep htbl).2.1
    let qbarOf := fun (q : Nat) (x : Fin 16) =>
      let rp : Fin 5 := ⟨nibFast qRep piv, hqRep.2 piv hp16⟩
      let qx : Fin 5 := ⟨nibFast q x.val % 5, Nat.mod_lt _ (by decide)⟩
      let qp : Fin 5 := ⟨nibFast q piv % 5, Nat.mod_lt _ (by decide)⟩
      let rx : Fin 5 := ⟨nibFast qRep x.val, hqRep.2 x.val x.isLt⟩
      qx - qp * invFin5 rp * rx
    (∀ q, ValidF5Word q → (∀ x : Fin 16, qbarOf q x = 0) →
      projKey q a1 a2 a3 a4 (4 * piv) = 0) ∧
    (∀ q1 q2, ValidF5Word q1 → ValidF5Word q2 → ∀ α : Fin 5, α ≠ 0 →
      (∀ x : Fin 16, qbarOf q2 x = α * qbarOf q1 x) →
      projKey q1 a1 a2 a3 a4 (4 * piv) = projKey q2 a1 a2 a3 a4 (4 * piv)) := by
  obtain ⟨_, hp16, hadd_nib⟩ := checkAddTbl_sound hqRep htbl
  have ha_lt5 : ∀ c < 5, ∀ x < 16, nibFast (match c with | 0 => 0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4) x < 5 :=
    fun c hc x hx => by rw [hadd_nib c hc x hx]; exact Nat.mod_lt _ (by decide)
  have ha_lt64 : ∀ c < 5, (match c with | 0 => 0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4) < 2 ^ 64 := by
    intro c hc
    have hc5 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases hc5 with rfl | rfl | rfl | rfl | rfl
    · split <;> first | decide | contradiction
    · split <;> first | exact ha1 | contradiction
    · split <;> first | exact ha2 | contradiction
    · split <;> first | exact ha3 | contradiction
    · split <;> first | exact ha4 | contradiction
  have hfin_sub : ∀ (qx qp rx rp : Fin 5),
      (qx.val + (5 - ((rx.val * (invFin5 rp).val) % 5 * qp.val) % 5) % 5) % 5 =
      (qx - qp * invFin5 rp * rx).val := by
    intro qx qp rx rp
    have h1 : ∀ a b : Fin 5, (a.val + (5 - b.val) % 5) % 5 = (a - b).val := by decide
    have hcomm : ∀ a b c : Fin 5, a * b * c = c * b * a := by decide
    have h2 : (qp * invFin5 rp * rx).val = ((rx.val * (invFin5 rp).val) % 5 * qp.val) % 5 := by
      rw [hcomm qp (invFin5 rp) rx]; rfl
    rw [← h2, h1]
  have hd1_spec : ∀ q (hq : ValidF5Word q) (add : Nat),
      add = (match nibFast q piv with | 0 => 0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4) →
      let d1 := mod5Fast (Nat.add q add)
      ValidF5Word d1 ∧ ∀ x : Fin 16, nibFast d1 x.val =
        ((⟨nibFast q x.val, hq.2 x.val x.isLt⟩ : Fin 5) -
         ⟨nibFast q piv, hq.2 piv hp16⟩ *
         invFin5 ⟨nibFast qRep piv, hqRep.2 piv hp16⟩ *
         ⟨nibFast qRep x.val, hqRep.2 x.val x.isLt⟩).val := by
    intro q hq add hadd_eq
    subst hadd_eq
    let c := nibFast q piv
    have hc5 : c < 5 := hq.2 piv hp16
    let add := match c with | 0 => 0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4
    have hnc : ∀ x, nibFast q x + nibFast add x < 16 := fun x => by
      dsimp only [add]
      rcases Decidable.em (x < 16) with hx | hx
      · have := hq.2 x hx; have := ha_lt5 c hc5 x hx; omega
      · rw [nibFast_ge16 hq.1 (Nat.le_of_not_lt hx), nibFast_ge16 (ha_lt64 c hc5) (Nat.le_of_not_lt hx)]; omega
    have hadd := nibFast_add_nocarry hnc
    have h15 : (16 ^ 15 : Nat) * 16 = 2 ^ 64 := by decide
    have h1 := lt64_of_top_lt hq.1 5 (hq.2 15 (by decide))
    have h2 := lt64_of_top_lt (ha_lt64 c hc5) 5 (ha_lt5 c hc5 15 (by decide))
    have hlt64 : q + add < 2 ^ 64 := by dsimp only [add]; omega
    obtain ⟨hm64, hmd⟩ := nibFast_mod5Fast hlt64 (fun x hx => by
      rw [hadd x]; dsimp only [add]; have := hq.2 x hx; have := ha_lt5 c hc5 x hx; omega)
    refine ⟨⟨hm64, fun x hx => by change nibFast (mod5Fast (q + add)) x < 5; rw [hmd x hx]; exact Nat.mod_lt _ (by decide)⟩, fun x => ?_⟩
    change nibFast (mod5Fast (q + add)) x.val = _
    rw [hmd x.val x.isLt, hadd x.val, hadd_nib c hc5 x.val x.isLt]
    exact hfin_sub ⟨nibFast q x.val, hq.2 x.val x.isLt⟩ ⟨c, hc5⟩ ⟨nibFast qRep x.val, hqRep.2 x.val x.isLt⟩ ⟨nibFast qRep piv, hqRep.2 piv hp16⟩
  have hmul2 : ∀ u, ValidF5Word u → ValidF5Word (mod5Fast (Nat.mul 2 u)) ∧
      ∀ x < 16, nibFast (mod5Fast (Nat.mul 2 u)) x = (2 * nibFast u x) % 5 := by
    intro u hu
    obtain ⟨hv, hz⟩ := validF5Word_scaleRawFast hu 1
    rw [scaleRawFast_1] at hv hz
    have hzi2 : ∀ r d : Fin 5, ziOfF5 r.val = iPow 1 * ziOfF5 d.val → r.val = (2 * d.val) % 5 := by decide
    exact ⟨hv, fun x hx => hzi2 ⟨_, hv.2 x hx⟩ ⟨_, hu.2 x hx⟩ (hz ⟨x, hx⟩)⟩
  have hmatch_eq : ∀ n : Nat,
      (match n with | 0 => 0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4) =
      (match n with | 0 => 0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4) := fun _ => rfl
  constructor
  · intro q hq hzero
    have hzero_gen : ∀ (add : Nat),
        add = (match nibFast q piv with | 0 => 0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4) →
        let d1 := mod5Fast (Nat.add q add)
        let e := mod5Fast (Nat.mul 2 d1)
        let f := mod5Fast (Nat.mul 2 e)
        let g := mod5Fast (Nat.mul 2 f)
        minNat (minNat d1 e) (minNat f g) = 0 := by
      intro add hadd_eq
      obtain ⟨hd1v, hd1n⟩ := hd1_spec q hq add hadd_eq
      have hd1_zero : mod5Fast (Nat.add q add) = 0 := by
        apply pack16_eq_of_nib_eq hd1v.1 (by decide)
        intro x hx
        rw [hd1n ⟨x, hx⟩, show nibFast 0 x = 0 by rw [nibFast_eq]; simp]
        have hzx := hzero ⟨x, hx⟩; dsimp only at hzx
        have h1 : (⟨nibFast q x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨nibFast q x, hq.2 x hx⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (hq.2 x hx))
        have h2 : (⟨nibFast q piv % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨nibFast q piv, hq.2 piv hp16⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (hq.2 piv hp16))
        rw [h1, h2] at hzx; exact congrArg Fin.val hzx
      dsimp only; rw [hd1_zero]; decide
    unfold projKey
    refine hzero_gen _ ?_
    have hc : Nat.land (Nat.shiftRight q (4 * piv)) 15 = nibFast q piv := rfl
    have hc5 : nibFast q piv < 5 := hq.2 piv hp16
    generalize Nat.land (Nat.shiftRight q (4 * piv)) 15 = d at hc ⊢
    rw [← hc]
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl | rfl | rfl <;>
      (split <;> first | (split <;> first | rfl | contradiction) | contradiction)
  · intro q1 q2 hq1 hq2 α hα hprop
    have hprop_gen : ∀ (add1 add2 : Nat),
        add1 = (match nibFast q1 piv with | 0 => 0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4) →
        add2 = (match nibFast q2 piv with | 0 => 0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4) →
        let d1 := mod5Fast (Nat.add q1 add1)
        let e1 := mod5Fast (Nat.mul 2 d1); let f1 := mod5Fast (Nat.mul 2 e1); let g1 := mod5Fast (Nat.mul 2 f1)
        let d2 := mod5Fast (Nat.add q2 add2)
        let e2 := mod5Fast (Nat.mul 2 d2); let f2 := mod5Fast (Nat.mul 2 e2); let g2 := mod5Fast (Nat.mul 2 f2)
        minNat (minNat d1 e1) (minNat f1 g1) = minNat (minNat d2 e2) (minNat f2 g2) := by
      intro add1 add2 ha1_eq ha2_eq
      obtain ⟨hd1v, hd1n⟩ := hd1_spec q1 hq1 add1 ha1_eq
      obtain ⟨he1v, he1n⟩ := hmul2 _ hd1v
      obtain ⟨hf1v, hf1n⟩ := hmul2 _ he1v
      obtain ⟨hg1v, hg1n⟩ := hmul2 _ hf1v
      obtain ⟨hd2v, hd2n⟩ := hd1_spec q2 hq2 add2 ha2_eq
      obtain ⟨he2v, he2n⟩ := hmul2 _ hd2v
      obtain ⟨hf2v, hf2n⟩ := hmul2 _ he2v
      obtain ⟨hg2v, hg2n⟩ := hmul2 _ hf2v
      let d1 := mod5Fast (Nat.add q1 add1)
      let e1 := mod5Fast (Nat.mul 2 d1); let f1 := mod5Fast (Nat.mul 2 e1); let g1 := mod5Fast (Nat.mul 2 f1)
      let d2 := mod5Fast (Nat.add q2 add2)
      let e2 := mod5Fast (Nat.mul 2 d2); let f2 := mod5Fast (Nat.mul 2 e2); let g2 := mod5Fast (Nat.mul 2 f2)
      have hcyc : mod5Fast (Nat.mul 2 g1) = d1 := by
        obtain ⟨hc_v, hc_n⟩ := hmul2 g1 hg1v
        apply pack16_eq_of_nib_eq hc_v.1 hd1v.1; intro x hx
        rw [hc_n x hx, hg1n x hx, hf1n x hx, he1n x hx]; have := hd1v.2 x hx; omega
      have hrel : ∀ x : Fin 16, nibFast d2 x.val = (α.val * nibFast d1 x.val) % 5 := fun x => by
        have hx := hprop x; dsimp only at hx
        have h1a : (⟨nibFast q1 x.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨nibFast q1 x.val, hq1.2 x.val x.isLt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (hq1.2 x.val x.isLt))
        have h1b : (⟨nibFast q1 piv % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨nibFast q1 piv, hq1.2 piv hp16⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (hq1.2 piv hp16))
        have h2a : (⟨nibFast q2 x.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨nibFast q2 x.val, hq2.2 x.val x.isLt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (hq2.2 x.val x.isLt))
        have h2b : (⟨nibFast q2 piv % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨nibFast q2 piv, hq2.2 piv hp16⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (hq2.2 piv hp16))
        rw [h1a, h1b, h2a, h2b] at hx
        rw [hd2n x, hd1n x, hx]; rfl
      change minNat (minNat d1 e1) (minNat f1 g1) = minNat (minNat d2 e2) (minNat f2 g2)
      rcases α with ⟨av, hav⟩
      have hav5 : av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3 ∨ av = 4 := by omega
      rcases hav5 with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hα rfl)
      · have hd_eq : d2 = d1 := pack16_eq_of_nib_eq hd2v.1 hd1v.1 (fun x hx => by
          have hrx := hrel ⟨x, hx⟩; dsimp only at hrx; rw [hrx]
          have hlt : nibFast d1 x < 5 := hd1v.2 x hx; omega)
        have he_eq : e2 = e1 := by dsimp only [e2, e1]; rw [hd_eq]
        have hf_eq : f2 = f1 := by dsimp only [f2, f1]; rw [he_eq]
        have hg_eq : g2 = g1 := by dsimp only [g2, g1]; rw [hf_eq]
        rw [hd_eq, he_eq, hf_eq, hg_eq]
      · have hd_eq : d2 = e1 := pack16_eq_of_nib_eq hd2v.1 he1v.1 (fun x hx => by
          have hrx := hrel ⟨x, hx⟩; dsimp only at hrx; rw [hrx, he1n x hx])
        have he_eq : e2 = f1 := by dsimp only [e2, f1]; rw [hd_eq]
        have hf_eq : f2 = g1 := by dsimp only [f2, g1]; rw [he_eq]
        have hg_eq : g2 = d1 := by dsimp only [g2]; rw [hf_eq, hcyc]
        rw [hd_eq, he_eq, hf_eq, hg_eq, min4_rot]
      · have hd_eq : d2 = g1 := pack16_eq_of_nib_eq hd2v.1 hg1v.1 (fun x hx => by
          have hrx := hrel ⟨x, hx⟩; dsimp only at hrx; rw [hrx, hg1n x hx, hf1n x hx, he1n x hx]
          have h3 : ∀ t : Nat, t < 5 → (3 * t) % 5 = (2 * ((2 * ((2 * t) % 5)) % 5)) % 5 := fun t ht => by omega
          exact h3 _ (hd1v.2 x hx))
        have he_eq : e2 = d1 := by dsimp only [e2]; rw [hd_eq, hcyc]
        have hf_eq : f2 = e1 := by dsimp only [f2, e1]; rw [he_eq]
        have hg_eq : g2 = f1 := by dsimp only [g2, f1]; rw [hf_eq]
        rw [hd_eq, he_eq, hf_eq, hg_eq, min4_rot, min4_rot, min4_rot]
      · have hd_eq : d2 = f1 := pack16_eq_of_nib_eq hd2v.1 hf1v.1 (fun x hx => by
          have hrx := hrel ⟨x, hx⟩; dsimp only at hrx; rw [hrx, hf1n x hx, he1n x hx]
          have h4 : ∀ t : Nat, t < 5 → (4 * t) % 5 = (2 * ((2 * t) % 5)) % 5 := fun t ht => by omega
          exact h4 _ (hd1v.2 x hx))
        have he_eq : e2 = g1 := by dsimp only [e2, g1]; rw [hd_eq]
        have hf_eq : f2 = d1 := by dsimp only [f2]; rw [he_eq, hcyc]
        have hg_eq : g2 = e1 := by dsimp only [g2, e1]; rw [hf_eq]
        rw [hd_eq, he_eq, hf_eq, hg_eq, minNat_comm (minNat d1 e1) (minNat f1 g1)]
    unfold projKey
    refine hprop_gen _ _ ?_ ?_
    · have hc : Nat.land (Nat.shiftRight q1 (4 * piv)) 15 = nibFast q1 piv := rfl
      have hc5 : nibFast q1 piv < 5 := hq1.2 piv hp16
      generalize Nat.land (Nat.shiftRight q1 (4 * piv)) 15 = d at hc ⊢
      rw [← hc]
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl | rfl | rfl <;>
        (split <;> first | (split <;> first | rfl | contradiction) | contradiction)
    · have hc : Nat.land (Nat.shiftRight q2 (4 * piv)) 15 = nibFast q2 piv := rfl
      have hc5 : nibFast q2 piv < 5 := hq2.2 piv hp16
      generalize Nat.land (Nat.shiftRight q2 (4 * piv)) 15 = d at hc ⊢
      rw [← hc]
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl | rfl | rfl <;>
        (split <;> first | (split <;> first | rfl | contradiction) | contradiction)

-- ============================================================================
-- 3. THE 6 GENERATORS OF `G_4_tilde` (ORDER 1,536) & THEIR INVERSES
-- ============================================================================

def HasRank4ZiSplit4 (s1 s2 s3 s4 : Fin 16 → Zi) : Prop :=
  ∃ D A1 A2 A3 A4 B1 B2 B3 B4 : Zi, D ≠ 0 ∧
    (∀ x : Fin 16, A1 * s1 x + A2 * s2 x + A3 * s3 x + A4 * s4 x = D * E4 x) ∧
    (∀ x : Fin 16, B1 * s1 x + B2 * s2 x + B3 * s3 x + B4 * s4 x = D * O4 x)

private def permSwap01 (x : Fin 16) : Fin 16 :=
  ⟨(x.val &&& 12) ||| ((x.val &&& 1) <<< 1) ||| ((x.val &&& 2) >>> 1),
    (show ∀ y : Fin 16, (y.val &&& 12) ||| ((y.val &&& 1) <<< 1) ||| ((y.val &&& 2) >>> 1) < 16 by decide) x⟩
private def permRotR (x : Fin 16) : Fin 16 :=
  ⟨(x.val >>> 1) ||| ((x.val &&& 1) <<< 3),
    (show ∀ y : Fin 16, (y.val >>> 1) ||| ((y.val &&& 1) <<< 3) < 16 by decide) x⟩
private def permRotL (x : Fin 16) : Fin 16 :=
  ⟨((x.val &&& 7) <<< 1) ||| (x.val >>> 3),
    (show ∀ y : Fin 16, ((y.val &&& 7) <<< 1) ||| (y.val >>> 3) < 16 by decide) x⟩
private def permFlip0 (x : Fin 16) : Fin 16 :=
  ⟨x.val ^^^ 1, (show ∀ y : Fin 16, y.val ^^^ 1 < 16 by decide) x⟩
private def permFlipAll (x : Fin 16) : Fin 16 :=
  ⟨x.val ^^^ 15, (show ∀ y : Fin 16, y.val ^^^ 15 < 16 by decide) x⟩

def ziConj (z : Zi) : Zi := ⟨z.re, -z.im⟩

private theorem ziConj_add (a b : Zi) : ziConj (a + b) = ziConj a + ziConj b := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  change (⟨ar + br, -(ai + bi)⟩ : Zi) = ⟨ar + br, -ai + -bi⟩
  congr 1; exact Int.neg_add
private theorem ziConj_mul (a b : Zi) : ziConj (a * b) = ziConj a * ziConj b := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  change (⟨ar * br - ai * bi, -(ar * bi + ai * br)⟩ : Zi) = ⟨ar * br - (-ai) * (-bi), ar * (-bi) + (-ai) * br⟩
  congr 1
  · rw [Int.neg_mul_neg]
  · rw [Int.neg_add, Int.mul_neg, Int.neg_mul]
private theorem ziConj_ne_zero {a : Zi} (ha : a ≠ 0) : ziConj a ≠ 0 := by
  intro h; cases a with | mk r i =>
  have hr : r = 0 := by injection h
  have hi : -i = 0 := by injection h
  exact ha (by change (⟨r, i⟩ : Zi) = ⟨0, 0⟩; congr 1 <;> omega)

def applyGenZi (g : Nat) (v : Fin 16 → Zi) (x : Fin 16) : Zi :=
  match g with
  | 0 => v (permSwap01 x)
  | 1 => v (permRotR x)
  | 2 => (if x.val &&& 1 == 1 then Zi.I else 1) * v (permFlip0 x)
  | 3 => ziConj (v (permFlipAll x))
  | 4 => (if weight x.val % 2 == 1 then -1 else 1) * v x
  | _ => (if weight x.val % 2 == 1 then Zi.I else 1) * v x

def applyGenInvZi (g : Nat) (v : Fin 16 → Zi) (x : Fin 16) : Zi :=
  match g with
  | 0 => v (permSwap01 x)
  | 1 => v (permRotL x)
  | 2 => (if x.val &&& 1 == 0 then -Zi.I else 1) * v (permFlip0 x)
  | 3 => ziConj (v (permFlipAll x))
  | 4 => (if weight x.val % 2 == 1 then -1 else 1) * v x
  | _ => (if weight x.val % 2 == 1 then -Zi.I else 1) * v x

private theorem applyGenZi_0 (v : Fin 16 → Zi) (x : Fin 16) : applyGenZi 0 v x = v (permSwap01 x) := rfl
private theorem applyGenZi_1 (v : Fin 16 → Zi) (x : Fin 16) : applyGenZi 1 v x = v (permRotR x) := rfl
private theorem applyGenZi_2 (v : Fin 16 → Zi) (x : Fin 16) : applyGenZi 2 v x = (if x.val &&& 1 == 1 then Zi.I else 1) * v (permFlip0 x) := rfl
private theorem applyGenZi_3 (v : Fin 16 → Zi) (x : Fin 16) : applyGenZi 3 v x = ziConj (v (permFlipAll x)) := rfl
private theorem applyGenZi_4 (v : Fin 16 → Zi) (x : Fin 16) : applyGenZi 4 v x = (if weight x.val % 2 == 1 then -1 else 1) * v x := rfl
private theorem applyGenZi_ge5 {g : Nat} (hg : 5 ≤ g) (v : Fin 16 → Zi) (x : Fin 16) : applyGenZi g v x = (if weight x.val % 2 == 1 then Zi.I else 1) * v x := by
  unfold applyGenZi; split <;> first | rfl | omega

private theorem applyGenInvZi_0 (v : Fin 16 → Zi) (x : Fin 16) : applyGenInvZi 0 v x = v (permSwap01 x) := rfl
private theorem applyGenInvZi_1 (v : Fin 16 → Zi) (x : Fin 16) : applyGenInvZi 1 v x = v (permRotL x) := rfl
private theorem applyGenInvZi_2 (v : Fin 16 → Zi) (x : Fin 16) : applyGenInvZi 2 v x = (if x.val &&& 1 == 0 then -Zi.I else 1) * v (permFlip0 x) := rfl
private theorem applyGenInvZi_3 (v : Fin 16 → Zi) (x : Fin 16) : applyGenInvZi 3 v x = ziConj (v (permFlipAll x)) := rfl
private theorem applyGenInvZi_4 (v : Fin 16 → Zi) (x : Fin 16) : applyGenInvZi 4 v x = (if weight x.val % 2 == 1 then -1 else 1) * v x := rfl
private theorem applyGenInvZi_ge5 {g : Nat} (hg : 5 ≤ g) (v : Fin 16 → Zi) (x : Fin 16) : applyGenInvZi g v x = (if weight x.val % 2 == 1 then -Zi.I else 1) * v x := by
  unfold applyGenInvZi; split <;> first | rfl | omega

private theorem applyGenFast_0 (w : Nat) :
    applyGenFast 0 w = Nat.lor (Nat.land w 0xF00FF00FF00FF00F) (Nat.lor (Nat.shiftLeft (Nat.land w 0x00F000F000F000F0) 4) (Nat.shiftRight (Nat.land w 0x0F000F000F000F00) 4)) := by
  suffices ∀ n, n = 0 → applyGenFast n w = _ from this 0 rfl
  intro n hn; unfold applyGenFast; split <;> first | rfl | omega | simp_all
private theorem applyGenFast_1 (w : Nat) :
    applyGenFast 1 w =
      let a := Nat.lor (Nat.land w 0xFFFF00000000FFFF) (Nat.lor (Nat.shiftLeft (Nat.land w 0x00000000FFFF0000) 16) (Nat.shiftRight (Nat.land w 0x0000FFFF00000000) 16))
      let b := Nat.lor (Nat.land a 0xFF0000FFFF0000FF) (Nat.lor (Nat.shiftLeft (Nat.land a 0x0000FF000000FF00) 8) (Nat.shiftRight (Nat.land a 0x00FF000000FF0000) 8))
      Nat.lor (Nat.land b 0xF00FF00FF00FF00F) (Nat.lor (Nat.shiftLeft (Nat.land b 0x00F000F000F000F0) 4) (Nat.shiftRight (Nat.land b 0x0F000F000F000F00) 4)) := by
  suffices ∀ n, n = 1 → applyGenFast n w = _ from this 1 rfl
  intro n hn; unfold applyGenFast; split <;> first | rfl | omega | simp_all
private theorem applyGenFast_2 (w : Nat) :
    applyGenFast 2 w = Nat.lor (Nat.shiftRight (Nat.land w 0xF0F0F0F0F0F0F0F0) 4) (mod5Fast (Nat.mul 2 (Nat.shiftLeft (Nat.land w 0x0F0F0F0F0F0F0F0F) 4))) := by
  suffices ∀ n, n = 2 → applyGenFast n w = _ from this 2 rfl
  intro n hn; unfold applyGenFast; split <;> first | rfl | omega | simp_all
private theorem applyGenFast_3 (w : Nat) :
    applyGenFast 3 w =
      let a := Nat.lor (Nat.shiftLeft (Nat.land w 0x00000000FFFFFFFF) 32) (Nat.shiftRight w 32)
      let b := Nat.lor (Nat.shiftLeft (Nat.land a 0x0000FFFF0000FFFF) 16) (Nat.shiftRight (Nat.land a 0xFFFF0000FFFF0000) 16)
      let c := Nat.lor (Nat.shiftLeft (Nat.land b 0x00FF00FF00FF00FF) 8) (Nat.shiftRight (Nat.land b 0xFF00FF00FF00FF00) 8)
      let r := Nat.lor (Nat.shiftLeft (Nat.land c 0x0F0F0F0F0F0F0F0F) 4) (Nat.shiftRight (Nat.land c 0xF0F0F0F0F0F0F0F0) 4)
      Nat.xor r (Nat.shiftRight (Nat.land r 0x2222222222222222) 1) := by
  suffices ∀ n, n = 3 → applyGenFast n w = _ from this 3 rfl
  intro n hn; unfold applyGenFast; split <;> first | rfl | omega | simp_all
private theorem applyGenFast_4 (w : Nat) :
    applyGenFast 4 w = Nat.add (Nat.land w 0xF00F0FF00FF0F00F) (mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 (Nat.land w 0x0FF0F00FF00F0FF0))))) := by
  suffices ∀ n, n = 4 → applyGenFast n w = _ from this 4 rfl
  intro n hn; unfold applyGenFast; split <;> first | rfl | omega | simp_all
private theorem applyGenFast_ge5 {g : Nat} (hg : 5 ≤ g) (w : Nat) :
    applyGenFast g w = Nat.add (Nat.land w 0xF00F0FF00FF0F00F) (mod5Fast (Nat.mul 2 (Nat.land w 0x0FF0F00FF00F0FF0))) := by
  unfold applyGenFast; split <;> first | rfl | omega

theorem applyGenInvZi_cancel (g : Nat) (v : Fin 16 → Zi) (x : Fin 16) :
    applyGenInvZi g (applyGenZi g v) x = v x := by
  have hg : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ 5 ≤ g := by omega
  rcases hg with rfl | rfl | rfl | rfl | rfl | hg5
  · rw [applyGenInvZi_0, applyGenZi_0, show permSwap01 (permSwap01 x) = x by revert x; decide]
  · rw [applyGenInvZi_1, applyGenZi_1, show permRotR (permRotL x) = x by revert x; decide]
  · rw [applyGenInvZi_2, applyGenZi_2, show permFlip0 (permFlip0 x) = x by revert x; decide, ← Zi.mul_assoc]
    rw [show (if (x.val &&& 1 == 0) = true then -Zi.I else 1) * (if ((permFlip0 x).val &&& 1 == 1) = true then Zi.I else 1) = 1 by revert x; decide, Zi.one_mul]
  · rw [applyGenInvZi_3, applyGenZi_3, show permFlipAll (permFlipAll x) = x by revert x; decide]
    cases hvx : v x with | mk r i =>
    change (⟨r, - -i⟩ : Zi) = ⟨r, i⟩; congr 1; exact Int.neg_neg i
  · rw [applyGenInvZi_4, applyGenZi_4, ← Zi.mul_assoc]
    rw [show (if (weight x.val % 2 == 1) = true then (-1 : Zi) else 1) * (if (weight x.val % 2 == 1) = true then (-1 : Zi) else 1) = 1 by revert x; decide, Zi.one_mul]
  · rw [applyGenInvZi_ge5 hg5, applyGenZi_ge5 hg5, ← Zi.mul_assoc]
    rw [show (if (weight x.val % 2 == 1) = true then -Zi.I else 1) * (if (weight x.val % 2 == 1) = true then Zi.I else 1) = 1 by revert x; decide, Zi.one_mul]

/-- Fast bit-level butterfly permutation soundness (proves `g = 0, 1, 3` in 3 lines each!). -/
private theorem butterfly_nib (u keep up dn : Nat) (s : Nat) (f : Fin 16 → Fin 16)
    (hs : s ≤ 16) (hu : u < 2 ^ 64) (hup : up < 2 ^ (64 - 4 * s))
    (hspec : ∀ (x : Fin 16) (r : Fin 4),
      let j := 4 * x.val + r.val
      (keep.testBit j = true ∧ (decide (j ≥ 4 * s) && up.testBit (j - 4 * s)) = false ∧ dn.testBit (4 * s + j) = false ∧ (f x).val = x.val) ∨
      (keep.testBit j = false ∧ decide (j ≥ 4 * s) = true ∧ up.testBit (j - 4 * s) = true ∧ dn.testBit (4 * s + j) = false ∧ 4 * (f x).val + r.val = j - 4 * s) ∨
      (keep.testBit j = false ∧ (decide (j ≥ 4 * s) && up.testBit (j - 4 * s)) = false ∧ dn.testBit (4 * s + j) = true ∧ 4 * (f x).val + r.val = 4 * s + j)) :
    let res := Nat.lor (Nat.land u keep) (Nat.lor (Nat.shiftLeft (Nat.land u up) (4 * s)) (Nat.shiftRight (Nat.land u dn) (4 * s)))
    res < 2 ^ 64 ∧ ∀ x : Fin 16, nibFast res x.val = nibFast u (f x).val := by
  have hlt1 : Nat.land u keep < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left hu
  have hlt2 : Nat.shiftLeft (Nat.land u up) (4 * s) < 2 ^ 64 := by
    change (u &&& up) <<< (4 * s) < 2 ^ 64; rw [Nat.shiftLeft_eq]
    have h1 : u &&& up < 2 ^ (64 - 4 * s) := Nat.lt_of_le_of_lt Nat.and_le_right hup
    have h2 : 2 ^ (64 - 4 * s) * 2 ^ (4 * s) ≤ 2 ^ 64 := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))) h2
  have hlt3 : Nat.shiftRight (Nat.land u dn) (4 * s) < 2 ^ 64 := by
    change (u &&& dn) >>> (4 * s) < 2 ^ 64; rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_le_of_lt Nat.and_le_left hu)
  refine ⟨Nat.or_lt_two_pow hlt1 (Nat.or_lt_two_pow hlt2 hlt3), fun x => ?_⟩
  apply Nat.eq_of_testBit_eq; intro i
  rw [nibFast_testBit, nibFast_testBit]
  rcases Decidable.em (i < 4) with hi | hi
  · rw [decide_eq_true hi, Bool.true_and, Bool.true_and]
    change (((u &&& keep) ||| (((u &&& up) <<< (4 * s)) ||| ((u &&& dn) >>> (4 * s)))).testBit (4 * x.val + i)) = _
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and,
        Nat.testBit_shiftRight, Nat.testBit_and]
    rcases hspec x ⟨i, hi⟩ with ⟨hk, hup0, hdn0, hfx⟩ | ⟨hk, hge, hup1, hdn0, hfx⟩ | ⟨hk, hup0, hdn1, hfx⟩
    · have hup' : (decide (4 * x.val + i ≥ 4 * s) && (u.testBit (4 * x.val + i - 4 * s) && up.testBit (4 * x.val + i - 4 * s))) = false := by
        cases h1 : decide (4 * x.val + i ≥ 4 * s) <;> simp_all
      rw [hk, hdn0, hup', hfx]; simp
    · rw [hk, hge, hup1, hdn0, hfx]; simp
    · have hup' : (decide (4 * x.val + i ≥ 4 * s) && (u.testBit (4 * x.val + i - 4 * s) && up.testBit (4 * x.val + i - 4 * s))) = false := by
        cases h1 : decide (4 * x.val + i ≥ 4 * s) <;> simp_all
      rw [hk, hup', hdn1, hfx]; simp
  · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]

theorem applyGenFast_sound (g : Nat) {w : Nat} (hw : ValidF5Word w) :
    ValidF5Word (applyGenFast g w) ∧
    ∀ x : Fin 16, wordToZi (applyGenFast g w) x = applyGenZi g (wordToZi w) x := by
  have hlt_land : ∀ u m, u < 2 ^ 64 → Nat.land u m < 2 ^ 64 := fun u m hu => Nat.lt_of_le_of_lt Nat.and_le_left hu
  have hg : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ 5 ≤ g := by omega
  rcases hg with rfl | rfl | rfl | rfl | rfl | hg5
  · rw [applyGenFast_0]
    obtain ⟨h64, hn⟩ := butterfly_nib w 0xF00FF00FF00FF00F 0x00F000F000F000F0 0x0F000F000F000F00 1 permSwap01 (by decide) hw.1 (by decide) (by decide)
    exact ⟨⟨h64, fun x hx => by rw [hn ⟨x, hx⟩]; exact hw.2 _ (permSwap01 ⟨x, hx⟩).isLt⟩, fun x => by rw [applyGenZi_0]; dsimp only [wordToZi]; rw [hn x]⟩
  · rw [applyGenFast_1]
    let f23 : Fin 16 → Fin 16 := fun x => ⟨(x.val &&& 3) ||| ((x.val &&& 4) <<< 1) ||| ((x.val &&& 8) >>> 1),
      (show ∀ y : Fin 16, (y.val &&& 3) ||| ((y.val &&& 4) <<< 1) ||| ((y.val &&& 8) >>> 1) < 16 by decide) x⟩
    let f12 : Fin 16 → Fin 16 := fun x => ⟨(x.val &&& 9) ||| ((x.val &&& 2) <<< 1) ||| ((x.val &&& 4) >>> 1),
      (show ∀ y : Fin 16, (y.val &&& 9) ||| ((y.val &&& 2) <<< 1) ||| ((y.val &&& 4) >>> 1) < 16 by decide) x⟩
    obtain ⟨ha64, han⟩ := butterfly_nib w 0xFFFF00000000FFFF 0x00000000FFFF0000 0x0000FFFF00000000 4 f23 (by decide) hw.1 (by decide) (by decide)
    let a := Nat.lor (Nat.land w 0xFFFF00000000FFFF) (Nat.lor (Nat.shiftLeft (Nat.land w 0x00000000FFFF0000) 16) (Nat.shiftRight (Nat.land w 0x0000FFFF00000000) 16))
    obtain ⟨hb64, hbn⟩ := butterfly_nib a 0xFF0000FFFF0000FF 0x0000FF000000FF00 0x00FF000000FF0000 2 f12 (by decide) ha64 (by decide) (by decide)
    let b := Nat.lor (Nat.land a 0xFF0000FFFF0000FF) (Nat.lor (Nat.shiftLeft (Nat.land a 0x0000FF000000FF00) 8) (Nat.shiftRight (Nat.land a 0x00FF000000FF0000) 8))
    obtain ⟨hc64, hcn⟩ := butterfly_nib b 0xF00FF00FF00FF00F 0x00F000F000F000F0 0x0F000F000F000F00 1 permSwap01 (by decide) hb64 (by decide) (by decide)
    have hcomp : ∀ x : Fin 16, f23 (f12 (permSwap01 x)) = permRotR x := by decide
    have hn : ∀ x : Fin 16, nibFast (Nat.lor (Nat.land b 0xF00FF00FF00FF00F) (Nat.lor (Nat.shiftLeft (Nat.land b 0x00F000F000F000F0) 4) (Nat.shiftRight (Nat.land b 0x0F000F000F000F00) 4))) x.val = nibFast w (permRotR x).val := fun x => by
      rw [hcn x, hbn _, han _, hcomp x]
    exact ⟨⟨hc64, fun x hx => by rw [hn ⟨x, hx⟩]; exact hw.2 _ (permRotR ⟨x, hx⟩).isLt⟩, fun x => by rw [applyGenZi_1]; dsimp only [wordToZi]; rw [hn x]⟩
  · rw [applyGenFast_2]
    let ev := Nat.shiftRight (Nat.land w 0xF0F0F0F0F0F0F0F0) 4
    let od := Nat.shiftLeft (Nat.land w 0x0F0F0F0F0F0F0F0F) 4
    have hev_nib : ∀ x : Fin 16, nibFast ev x.val = if x.val &&& 1 == 0 then nibFast w (permFlip0 x).val else 0 := by
      intro x; apply Nat.eq_of_testBit_eq; intro i; rw [nibFast_testBit]
      rcases Decidable.em (i < 4) with hi | hi
      · rw [decide_eq_true hi, Bool.true_and]
        change (((w &&& 0xF0F0F0F0F0F0F0F0) >>> 4).testBit (4 * x.val + i)) = _
        rw [Nat.testBit_shiftRight, Nat.testBit_and]
        have hch : ∀ (x : Fin 16) (r : Fin 4),
            (0xF0F0F0F0F0F0F0F0 : Nat).testBit (4 + (4 * x.val + r.val)) = (x.val &&& 1 == 0) ∧
            ((x.val &&& 1 == 0) = true → 4 + (4 * x.val + r.val) = 4 * (permFlip0 x).val + r.val) := by decide
        obtain ⟨hm, hidx⟩ := hch x ⟨i, hi⟩
        rw [hm]; cases hp : (x.val &&& 1 == 0) with
        | false => rw [Bool.and_false, if_neg (by decide), Nat.zero_testBit]
        | true => rw [Bool.and_true, if_pos rfl, nibFast_testBit, decide_eq_true hi, Bool.true_and, hidx hp]
      · rw [decide_eq_false hi, Bool.false_and]
        split
        · rw [nibFast_testBit, decide_eq_false hi, Bool.false_and]
        · exact (Nat.zero_testBit i).symm
    have hod_nib : ∀ x : Fin 16, nibFast od x.val = if x.val &&& 1 == 1 then nibFast w (permFlip0 x).val else 0 := by
      intro x; apply Nat.eq_of_testBit_eq; intro i; rw [nibFast_testBit]
      rcases Decidable.em (i < 4) with hi | hi
      · rw [decide_eq_true hi, Bool.true_and]
        change (((w &&& 0x0F0F0F0F0F0F0F0F) <<< 4).testBit (4 * x.val + i)) = _
        rw [Nat.testBit_shiftLeft, Nat.testBit_and]
        have hch : ∀ (x : Fin 16) (r : Fin 4),
            (decide (4 * x.val + r.val ≥ 4) && (0x0F0F0F0F0F0F0F0F : Nat).testBit (4 * x.val + r.val - 4)) = (x.val &&& 1 == 1) ∧
            ((x.val &&& 1 == 1) = true → 4 * x.val + r.val ≥ 4 ∧ 4 * x.val + r.val - 4 = 4 * (permFlip0 x).val + r.val) := by decide
        obtain ⟨hm, hidx⟩ := hch x ⟨i, hi⟩
        cases hp : (x.val &&& 1 == 1) with
        | false =>
          rw [if_neg (by decide), Nat.zero_testBit]
          cases hge : decide (4 * x.val + i ≥ 4) with
          | false => rw [Bool.false_and]
          | true =>
            rw [hge, Bool.true_and, hp] at hm
            rw [hm, Bool.and_false, Bool.true_and]
        | true =>
          obtain ⟨hge, heq⟩ := hidx hp
          rw [if_pos rfl, nibFast_testBit, decide_eq_true hi, Bool.true_and, decide_eq_true hge, Bool.true_and]
          rw [decide_eq_true hge, Bool.true_and, hp] at hm
          rw [hm, Bool.and_true, heq]
      · rw [decide_eq_false hi, Bool.false_and]
        split
        · rw [nibFast_testBit, decide_eq_false hi, Bool.false_and]
        · exact (Nat.zero_testBit i).symm
    have hev64 : ev < 2 ^ 64 := by
      change (w &&& 0xF0F0F0F0F0F0F0F0) >>> 4 < 2 ^ 64; rw [Nat.shiftRight_eq_div_pow]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hlt_land _ _ hw.1)
    have hod64 : od < 2 ^ 64 := by
      change (w &&& 0x0F0F0F0F0F0F0F0F) <<< 4 < 2 ^ 64; rw [Nat.shiftLeft_eq]
      have h1 : w &&& 0x0F0F0F0F0F0F0F0F < 2 ^ 60 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (by decide)) (by decide)
    have hev_v : ValidF5Word ev := ⟨hev64, fun x hx => by rw [hev_nib ⟨x, hx⟩]; split; exact hw.2 _ (permFlip0 ⟨x, hx⟩).isLt; omega⟩
    have hod_v : ValidF5Word od := ⟨hod64, fun x hx => by rw [hod_nib ⟨x, hx⟩]; split; exact hw.2 _ (permFlip0 ⟨x, hx⟩).isLt; omega⟩
    obtain ⟨hod2_v, hod2_z⟩ := validF5Word_scaleRawFast hod_v 1
    rw [scaleRawFast_1] at hod2_v hod2_z
    have hzi0 : ∀ r : Fin 5, ziOfF5 r.val = iPow 1 * ziOfF5 0 → r.val = 0 := by decide
    have hod2_ev0 : ∀ x : Fin 16, (x.val &&& 1 == 0) = true → nibFast (mod5Fast (Nat.mul 2 od)) x.val = 0 := fun x hx => by
      have hzx := hod2_z x; dsimp only [wordToZi] at hzx; rw [hod_nib x] at hzx
      have hne : (x.val &&& 1 == 1) = false := by
        have hch : ∀ y : Fin 16, (y.val &&& 1 == 0) = true → (y.val &&& 1 == 1) = false := by decide
        exact hch x hx
      rw [hne] at hzx; exact hzi0 ⟨_, hod2_v.2 x.val x.isLt⟩ hzx
    refine ⟨⟨Nat.or_lt_two_pow hev_v.1 hod2_v.1, fun x hx => ?_⟩, fun x => ?_⟩
    · rw [nibFast_lor]
      cases hp : (x &&& 1 == 0) with
      | true => rw [hod2_ev0 ⟨x, hx⟩ hp, lor_zero_r]; exact hev_v.2 x hx
      | false =>
        have hev0 : nibFast ev x = 0 := by rw [hev_nib ⟨x, hx⟩, hp]; rfl
        rw [hev0, lor_zero_l]; exact hod2_v.2 x hx
    · rw [applyGenZi_2]; dsimp only [wordToZi]; rw [nibFast_lor]
      have hpar : ∀ y : Fin 16, (y.val &&& 1 == 1) = true ∨ (y.val &&& 1 == 0) = true := by decide
      have hdisj : ∀ y : Fin 16, (y.val &&& 1 == 1) = true → (y.val &&& 1 == 0) = false := by decide
      have hdisj2 : ∀ y : Fin 16, (y.val &&& 1 == 0) = true → (y.val &&& 1 == 1) = false := by decide
      rcases hpar x with hp1 | hp0
      · rw [hev_nib x, hdisj x hp1, if_neg (by decide), lor_zero_l, if_pos hp1]
        have hzx := hod2_z x; dsimp only [wordToZi] at hzx; rw [hod_nib x, if_pos hp1] at hzx; exact hzx
      · rw [hod2_ev0 x hp0, lor_zero_r, hev_nib x, if_pos hp0, hdisj2 x hp0, if_neg (by decide), Zi.one_mul]
  · rw [applyGenFast_3]
    have hw_hi : Nat.shiftRight w 32 = Nat.shiftRight (Nat.land w 0xFFFFFFFF00000000) 32 := by
      apply Nat.eq_of_testBit_eq; intro i
      change (w >>> 32).testBit i = ((w &&& 0xFFFFFFFF00000000) >>> 32).testBit i
      rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and]
      rcases Decidable.em (i < 32) with hi | hi
      · have hm : ∀ j : Fin 32, (0xFFFFFFFF00000000 : Nat).testBit (32 + j.val) = true := by decide
        rw [hm ⟨i, hi⟩, Bool.and_true]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw.1 (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ 32 + i))), Bool.false_and]
    let f8 : Fin 16 → Fin 16 := fun x => ⟨x.val ^^^ 8, (show ∀ y : Fin 16, y.val ^^^ 8 < 16 by decide) x⟩
    let f4 : Fin 16 → Fin 16 := fun x => ⟨x.val ^^^ 4, (show ∀ y : Fin 16, y.val ^^^ 4 < 16 by decide) x⟩
    let f2 : Fin 16 → Fin 16 := fun x => ⟨x.val ^^^ 2, (show ∀ y : Fin 16, y.val ^^^ 2 < 16 by decide) x⟩
    obtain ⟨ha64, han⟩ := butterfly_nib w 0 0x00000000FFFFFFFF 0xFFFFFFFF00000000 8 f8 (by decide) hw.1 (by decide) (by decide)
    let a := Nat.lor (Nat.shiftLeft (Nat.land w 0x00000000FFFFFFFF) 32) (Nat.shiftRight (Nat.land w 0xFFFFFFFF00000000) 32)
    have ha_eq : Nat.lor (Nat.land w 0) a = a := by rw [land_zero_r, lor_zero_l]
    rw [ha_eq] at ha64 han
    obtain ⟨hb64, hbn⟩ := butterfly_nib a 0 0x0000FFFF0000FFFF 0xFFFF0000FFFF0000 4 f4 (by decide) ha64 (by decide) (by decide)
    let b := Nat.lor (Nat.shiftLeft (Nat.land a 0x0000FFFF0000FFFF) 16) (Nat.shiftRight (Nat.land a 0xFFFF0000FFFF0000) 16)
    have hb_eq : Nat.lor (Nat.land a 0) b = b := by rw [land_zero_r, lor_zero_l]
    rw [hb_eq] at hb64 hbn
    obtain ⟨hc64, hcn⟩ := butterfly_nib b 0 0x00FF00FF00FF00FF 0xFF00FF00FF00FF00 2 f2 (by decide) hb64 (by decide) (by decide)
    let c := Nat.lor (Nat.shiftLeft (Nat.land b 0x00FF00FF00FF00FF) 8) (Nat.shiftRight (Nat.land b 0xFF00FF00FF00FF00) 8)
    have hc_eq : Nat.lor (Nat.land b 0) c = c := by rw [land_zero_r, lor_zero_l]
    rw [hc_eq] at hc64 hcn
    obtain ⟨hr64, hrn⟩ := butterfly_nib c 0 0x0F0F0F0F0F0F0F0F 0xF0F0F0F0F0F0F0F0 1 permFlip0 (by decide) hc64 (by decide) (by decide)
    let r := Nat.lor (Nat.shiftLeft (Nat.land c 0x0F0F0F0F0F0F0F0F) 4) (Nat.shiftRight (Nat.land c 0xF0F0F0F0F0F0F0F0) 4)
    have hr_eq0 : Nat.lor (Nat.land c 0) r = r := by rw [land_zero_r, lor_zero_l]
    rw [hr_eq0] at hr64 hrn
    have hcomp : ∀ x : Fin 16, f8 (f4 (f2 (permFlip0 x))) = permFlipAll x := by decide
    have hr_eq : ∀ x : Fin 16, nibFast r x.val = nibFast w (permFlipAll x).val := fun x => by
      rw [hrn x, hcn _, hbn _, han _, hcomp x]
    have hconj_nib : ∀ x : Fin 16,
        nibFast (Nat.xor r (Nat.shiftRight (Nat.land r 0x2222222222222222) 1)) x.val =
        Nat.xor (nibFast r x.val) (Nat.shiftRight (Nat.land (nibFast r x.val) 2) 1) := by
      intro x; rw [nibFast_xor]; congr 1
      apply Nat.eq_of_testBit_eq; intro i
      rw [nibFast_testBit]
      change (decide (i < 4) && (((r &&& 0x2222222222222222) >>> 1).testBit (4 * x.val + i))) =
             (((nibFast r x.val &&& 2) >>> 1).testBit i)
      rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_and, nibFast_testBit]
      have h2_tb : ∀ (x : Fin 16) (i : Fin 4),
          (0x2222222222222222 : Nat).testBit (1 + (4 * x.val + i.val)) = decide (i.val = 0) := by decide
      rcases Decidable.em (i < 4) with hi | hi
      · rw [decide_eq_true hi, Bool.true_and, h2_tb x ⟨i, hi⟩]
        cases i with
        | zero =>
          simp only [Nat.add_zero, show decide (1 < 4) = true by decide,
                     show (2 : Nat).testBit 1 = true by decide, Bool.and_true, Bool.true_and]
          rw [show decide True = true by decide, Bool.and_true, Nat.add_comm 1 (4 * x.val)]
        | succ i' =>
          simp only [decide_eq_false (Nat.succ_ne_zero i'), Bool.and_false]
          have h2f : (2 : Nat).testBit (1 + (i' + 1)) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 2 < 2 ^ 2 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [h2f, Bool.and_false]
      · rw [decide_eq_false hi, Bool.false_and]
        have h2f : (2 : Nat).testBit (1 + i) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 2 < 2 ^ 2 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [h2f, Bool.and_false]
    have hsh64 : Nat.shiftRight (Nat.land r 0x2222222222222222) 1 < 2 ^ 64 := by
      change (r &&& 0x2222222222222222) >>> 1 < 2 ^ 64; rw [Nat.shiftRight_eq_div_pow]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hlt_land _ _ hr64)
    have hres64 : Nat.xor r (Nat.shiftRight (Nat.land r 0x2222222222222222) 1) < 2 ^ 64 :=
      Nat.xor_lt_two_pow hr64 hsh64
    have hconj_lt : ∀ d : Fin 5, Nat.xor d.val (Nat.shiftRight (Nat.land d.val 2) 1) < 5 := by decide
    have hconj_zi : ∀ d : Fin 5, ziOfF5 (Nat.xor d.val (Nat.shiftRight (Nat.land d.val 2) 1)) = ziConj (ziOfF5 d.val) := by decide
    rw [hw_hi]
    refine ⟨⟨hres64, fun x hx => ?_⟩, fun x => ?_⟩
    · change nibFast (Nat.xor r (Nat.shiftRight (Nat.land r 0x2222222222222222) 1)) x < 5
      rw [hconj_nib ⟨x, hx⟩, hr_eq ⟨x, hx⟩]; exact hconj_lt ⟨_, hw.2 _ (permFlipAll ⟨x, hx⟩).isLt⟩
    · rw [applyGenZi_3]; dsimp only [wordToZi]
      change ziOfF5 (nibFast (Nat.xor r (Nat.shiftRight (Nat.land r 0x2222222222222222) 1)) x.val) = _
      rw [hconj_nib x, hr_eq x]; exact hconj_zi ⟨_, hw.2 _ (permFlipAll x).isLt⟩
  · rw [applyGenFast_4]
    let ev := Nat.land w 0xF00F0FF00FF0F00F
    let od := Nat.land w 0x0FF0F00FF00F0FF0
    have hev_m : ∀ x : Fin 16, nibFast 0xF00F0FF00FF0F00F x.val = if weight x.val % 2 = 0 then 15 else 0 := by decide
    have hod_m : ∀ x : Fin 16, nibFast 0x0FF0F00FF00F0FF0 x.val = if weight x.val % 2 = 1 then 15 else 0 := by decide
    have hev_v : ValidF5Word ev := ⟨hlt_land _ _ hw.1, fun x hx => by
      dsimp only [ev]; rw [nibFast_land, hev_m ⟨x, hx⟩]; split
      · rw [land_f_lt16 _ (by have := hw.2 x hx; omega)]; exact hw.2 x hx
      · rw [land_zero_r]; omega⟩
    have hod_v : ValidF5Word od := ⟨hlt_land _ _ hw.1, fun x hx => by
      dsimp only [od]; rw [nibFast_land, hod_m ⟨x, hx⟩]; split
      · rw [land_f_lt16 _ (by have := hw.2 x hx; omega)]; exact hw.2 x hx
      · rw [land_zero_r]; omega⟩
    obtain ⟨hod4_v, hod4_z⟩ := validF5Word_scaleRawFast hod_v 2
    rw [scaleRawFast_2] at hod4_v hod4_z
    have hzi0 : ∀ r : Fin 5, ziOfF5 r.val = iPow 2 * ziOfF5 0 → r.val = 0 := by decide
    have hod4_ev0 : ∀ x < 16, weight x % 2 = 0 → nibFast (mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 od)))) x = 0 := by
      intro x hx hp; have hzx := hod4_z ⟨x, hx⟩; dsimp only [wordToZi, od] at hzx
      have hne1 : ¬(weight (⟨x, hx⟩ : Fin 16).val % 2 = 1) := by dsimp only; omega
      rw [nibFast_land, hod_m ⟨x, hx⟩, if_neg hne1, land_zero_r] at hzx
      exact hzi0 ⟨_, hod4_v.2 x hx⟩ hzx
    have hnc : ∀ x, nibFast ev x + nibFast (mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 od)))) x < 16 := fun x => by
      rcases Decidable.em (x < 16) with hx | hx
      · rcases Decidable.em (weight x % 2 = 0) with hp | hp
        · rw [hod4_ev0 x hx hp]; have := hev_v.2 x hx; omega
        · have hev0 : nibFast ev x = 0 := by dsimp only [ev]; rw [nibFast_land, hev_m ⟨x, hx⟩, if_neg hp, land_zero_r]
          rw [hev0]; have := hod4_v.2 x hx; omega
      · rw [nibFast_ge16 hev_v.1 (Nat.le_of_not_lt hx), nibFast_ge16 hod4_v.1 (Nat.le_of_not_lt hx)]; omega
    have hadd := nibFast_add_nocarry hnc
    have h15 : (16 ^ 15 : Nat) * 16 = 2 ^ 64 := by decide
    have h1 := lt64_of_top_lt hev_v.1 5 (hev_v.2 15 (by decide))
    have h2 := lt64_of_top_lt hod4_v.1 1 (by rw [hod4_ev0 15 (by decide) (by decide)]; omega)
    have h64 : ev + mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 od))) < 2 ^ 64 := by omega
    refine ⟨⟨h64, fun x hx => ?_⟩, fun x => ?_⟩
    · change nibFast (ev + mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 od)))) x < 5; rw [hadd x]
      rcases Decidable.em (weight x % 2 = 0) with hp | hp
      · rw [hod4_ev0 x hx hp]; have := hev_v.2 x hx; omega
      · have hev0 : nibFast ev x = 0 := by dsimp only [ev]; rw [nibFast_land, hev_m ⟨x, hx⟩, if_neg hp, land_zero_r]
        rw [hev0]; have := hod4_v.2 x hx; omega
    · rw [applyGenZi_4]; dsimp only [wordToZi]
      change ziOfF5 (nibFast (ev + mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 od)))) x.val) = _
      rw [hadd x.val]
      rcases Decidable.em (weight x.val % 2 = 0) with hp | hp
      · rw [hod4_ev0 x.val x.isLt hp, Nat.add_zero, show (weight x.val % 2 == 1) = false by rw [hp]; decide, if_neg (by decide), Zi.one_mul]
        dsimp only [ev]; rw [nibFast_land, hev_m x, if_pos hp, land_f_lt16 _ (by have := hw.2 x.val x.isLt; omega)]
      · have hp1 : weight x.val % 2 = 1 := by omega
        have hev0 : nibFast ev x.val = 0 := by dsimp only [ev]; rw [nibFast_land, hev_m x, if_neg hp, land_zero_r]
        rw [hev0, Nat.zero_add, show (weight x.val % 2 == 1) = true by rw [hp1]; decide, if_pos rfl]
        have hzx := hod4_z x; dsimp only [wordToZi, od] at hzx
        rw [nibFast_land, hod_m x, if_pos hp1, land_f_lt16 _ (by have := hw.2 x.val x.isLt; omega)] at hzx
        exact hzx
  · rw [applyGenFast_ge5 hg5]
    let ev := Nat.land w 0xF00F0FF00FF0F00F
    let od := Nat.land w 0x0FF0F00FF00F0FF0
    have hev_m : ∀ x : Fin 16, nibFast 0xF00F0FF00FF0F00F x.val = if weight x.val % 2 = 0 then 15 else 0 := by decide
    have hod_m : ∀ x : Fin 16, nibFast 0x0FF0F00FF00F0FF0 x.val = if weight x.val % 2 = 1 then 15 else 0 := by decide
    have hev_v : ValidF5Word ev := ⟨hlt_land _ _ hw.1, fun x hx => by
      dsimp only [ev]; rw [nibFast_land, hev_m ⟨x, hx⟩]; split
      · rw [land_f_lt16 _ (by have := hw.2 x hx; omega)]; exact hw.2 x hx
      · rw [land_zero_r]; omega⟩
    have hod_v : ValidF5Word od := ⟨hlt_land _ _ hw.1, fun x hx => by
      dsimp only [od]; rw [nibFast_land, hod_m ⟨x, hx⟩]; split
      · rw [land_f_lt16 _ (by have := hw.2 x hx; omega)]; exact hw.2 x hx
      · rw [land_zero_r]; omega⟩
    obtain ⟨hod2_v, hod2_z⟩ := validF5Word_scaleRawFast hod_v 1
    rw [scaleRawFast_1] at hod2_v hod2_z
    have hzi0 : ∀ r : Fin 5, ziOfF5 r.val = iPow 1 * ziOfF5 0 → r.val = 0 := by decide
    have hod2_ev0 : ∀ x < 16, weight x % 2 = 0 → nibFast (mod5Fast (Nat.mul 2 od)) x = 0 := by
      intro x hx hp; have hzx := hod2_z ⟨x, hx⟩; dsimp only [wordToZi, od] at hzx
      have hne1 : ¬(weight (⟨x, hx⟩ : Fin 16).val % 2 = 1) := by dsimp only; omega
      rw [nibFast_land, hod_m ⟨x, hx⟩, if_neg hne1, land_zero_r] at hzx
      exact hzi0 ⟨_, hod2_v.2 x hx⟩ hzx
    have hnc : ∀ x, nibFast ev x + nibFast (mod5Fast (Nat.mul 2 od)) x < 16 := fun x => by
      rcases Decidable.em (x < 16) with hx | hx
      · rcases Decidable.em (weight x % 2 = 0) with hp | hp
        · rw [hod2_ev0 x hx hp]; have := hev_v.2 x hx; omega
        · have hev0 : nibFast ev x = 0 := by dsimp only [ev]; rw [nibFast_land, hev_m ⟨x, hx⟩, if_neg hp, land_zero_r]
          rw [hev0]; have := hod2_v.2 x hx; omega
      · rw [nibFast_ge16 hev_v.1 (Nat.le_of_not_lt hx), nibFast_ge16 hod2_v.1 (Nat.le_of_not_lt hx)]; omega
    have hadd := nibFast_add_nocarry hnc
    have h15 : (16 ^ 15 : Nat) * 16 = 2 ^ 64 := by decide
    have h1 := lt64_of_top_lt hev_v.1 5 (hev_v.2 15 (by decide))
    have h2 := lt64_of_top_lt hod2_v.1 1 (by rw [hod2_ev0 15 (by decide) (by decide)]; omega)
    have h64 : ev + mod5Fast (Nat.mul 2 od) < 2 ^ 64 := by omega
    refine ⟨⟨h64, fun x hx => ?_⟩, fun x => ?_⟩
    · change nibFast (ev + mod5Fast (Nat.mul 2 od)) x < 5; rw [hadd x]
      rcases Decidable.em (weight x % 2 = 0) with hp | hp
      · rw [hod2_ev0 x hx hp]; have := hev_v.2 x hx; omega
      · have hev0 : nibFast ev x = 0 := by dsimp only [ev]; rw [nibFast_land, hev_m ⟨x, hx⟩, if_neg hp, land_zero_r]
        rw [hev0]; have := hod2_v.2 x hx; omega
    · rw [applyGenZi_ge5 hg5]; dsimp only [wordToZi]
      change ziOfF5 (nibFast (ev + mod5Fast (Nat.mul 2 od)) x.val) = _
      rw [hadd x.val]
      rcases Decidable.em (weight x.val % 2 = 0) with hp | hp
      · rw [hod2_ev0 x.val x.isLt hp, Nat.add_zero, show (weight x.val % 2 == 1) = false by rw [hp]; decide, if_neg (by decide), Zi.one_mul]
        dsimp only [ev]; rw [nibFast_land, hev_m x, if_pos hp, land_f_lt16 _ (by have := hw.2 x.val x.isLt; omega)]
      · have hp1 : weight x.val % 2 = 1 := by omega
        have hev0 : nibFast ev x.val = 0 := by dsimp only [ev]; rw [nibFast_land, hev_m x, if_neg hp, land_zero_r]
        rw [hev0, Nat.zero_add, show (weight x.val % 2 == 1) = true by rw [hp1]; decide, if_pos rfl]
        have hzx := hod2_z x; dsimp only [wordToZi, od] at hzx
        rw [nibFast_land, hod_m x, if_pos hp1, land_f_lt16 _ (by have := hw.2 x.val x.isLt; omega)] at hzx
        exact hzx

private theorem xor16_bit0 (u v : Fin 16) : (xor16 u v).val % 2 = (u.val % 2 + v.val % 2) % 2 := by revert u v; decide
private theorem xor16_wt_mod2 (u v : Fin 16) : weight (xor16 u v).val % 2 = (weight u.val % 2 + weight v.val % 2) % 2 := by revert u v; decide
private theorem permSwap01_xor (a b : Fin 16) : permSwap01 (xor16 a b) = xor16 (permSwap01 a) (permSwap01 b) := by revert a b; decide
private theorem permRotL_xor (a b : Fin 16) : permRotL (xor16 a b) = xor16 (permRotL a) (permRotL b) := by revert a b; decide
private theorem xor16_shift3 (a b c k : Fin 16) :
    xor16 (xor16 (xor16 a b) c) k = xor16 (xor16 (xor16 a k) (xor16 b k)) (xor16 c k) := by
  have h1 : xor16 (xor16 a k) (xor16 b k) = xor16 a b := by
    rw [xor16_assoc a k (xor16 b k), xor16_comm k (xor16 b k), xor16_assoc b k k, xor16_self, xor16_comm b ⟨0, by decide⟩, zero_xor16]
  rw [h1, xor16_assoc (xor16 a b) c k]

private theorem permFlip0_xor3 (a b c : Fin 16) : permFlip0 (xor16 (xor16 a b) c) = xor16 (xor16 (permFlip0 a) (permFlip0 b)) (permFlip0 c) := by
  have h1 : ∀ x : Fin 16, permFlip0 x = xor16 x ⟨1, by decide⟩ := by decide
  rw [h1, h1, h1, h1]; exact xor16_shift3 a b c ⟨1, by decide⟩

private theorem permFlipAll_xor3 (a b c : Fin 16) : permFlipAll (xor16 (xor16 a b) c) = xor16 (xor16 (permFlipAll a) (permFlipAll b)) (permFlipAll c) := by
  have h1 : ∀ x : Fin 16, permFlipAll x = xor16 x ⟨15, by decide⟩ := by decide
  rw [h1, h1, h1, h1]; exact xor16_shift3 a b c ⟨15, by decide⟩

theorem applyGenInvZi_isStab4 (g : Nat) {v : Fin 16 → Zi} (hv : IsStabilizerState4 v) :
    IsStabilizerState4 (applyGenInvZi g v) := by
  obtain ⟨A, x0, θ, hx0, haff, hveq, hΔ2, hΔ3⟩ := hv
  have hperm : ∀ (π πi : Fin 16 → Fin 16),
      (∀ x, π (πi x) = x) → (∀ a b c, π (xor16 (xor16 a b) c) = xor16 (xor16 (π a) (π b)) (π c)) →
      IsStabilizerState4 (fun x => v (π x)) := by
    intro π πi hinv hxor
    refine ⟨fun x => A (π x), πi x0, fun x => θ (π x), ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [hinv]; exact hx0
    · intro a b c ha hb hc; dsimp only at ha hb hc ⊢; rw [hxor]; exact haff _ _ _ ha hb hc
    · intro x; exact hveq (π x)
    · intro a b ha hb; dsimp only at ha hb ⊢; rw [hxor, hinv]; exact hΔ2 _ _ ha hb
    · intro a b c ha hb hc; dsimp only at ha hb hc ⊢; rw [hxor, hxor, hxor, hxor, hinv]; exact hΔ3 _ _ _ ha hb hc
  have hdiag : ∀ (f : Fin 16 → Fin 4),
      (∀ x0 a b : Fin 16, ((f (xor16 (xor16 x0 a) b)).val + (f x0).val) % 2 = ((f a).val + (f b).val) % 2) →
      (∀ x0 a b c : Fin 16,
        ((f (xor16 (xor16 a b) c)).val + (f a).val + (f b).val + (f c).val) % 4 =
        ((f (xor16 (xor16 x0 a) b)).val + (f (xor16 (xor16 x0 a) c)).val +
         (f (xor16 (xor16 x0 b) c)).val + (f x0).val) % 4) →
      IsStabilizerState4 (fun x => iPow (f x).val * v x) := by
    intro f hf2 hf3
    refine ⟨A, x0, fun x => ⟨((f x).val + (θ x).val) % 4, Nat.mod_lt _ (by decide)⟩, hx0, haff, ?_, ?_, ?_⟩
    · intro x; dsimp only; rw [hveq x]; cases A x with
      | false => simp [Zi.mul_zero]
      | true => simp only [ite_true]; rw [← iPow_add]; dsimp only [iPow]; rw [Nat.mod_mod]
    · intro a b ha hb; have := hf2 x0 a b; have := hΔ2 a b ha hb; dsimp only; omega
    · intro a b c ha hb hc; have := hf3 x0 a b c; have := hΔ3 a b c ha hb hc; dsimp only; omega
  have hbit3 : ∀ u v w : Fin 16, (xor16 (xor16 u v) w).val % 2 = (u.val % 2 + v.val % 2 + w.val % 2) % 2 := fun u v w => by
    rw [xor16_bit0, xor16_bit0]; omega
  have hwt3 : ∀ u v w : Fin 16, weight (xor16 (xor16 u v) w).val % 2 = (weight u.val % 2 + weight v.val % 2 + weight w.val % 2) % 2 := fun u v w => by
    rw [xor16_wt_mod2, xor16_wt_mod2]; omega
  have hlin3_mod4 : ∀ (c : Fin 4) (p q r s : Fin 2),
      (c.val * ((p.val + q.val + r.val) % 2) + c.val * p.val + c.val * q.val + c.val * r.val) % 4 =
      (c.val * ((s.val + p.val + q.val) % 2) + c.val * ((s.val + p.val + r.val) % 2) +
       c.val * ((s.val + q.val + r.val) % 2) + c.val * s.val) % 4 := by decide
  have hlin3_1m : ∀ (p q r s : Fin 2),
      (3 * (1 - (p.val + q.val + r.val) % 2) + 3 * (1 - p.val) + 3 * (1 - q.val) + 3 * (1 - r.val)) % 4 =
      (3 * (1 - (s.val + p.val + q.val) % 2) + 3 * (1 - (s.val + p.val + r.val) % 2) +
       3 * (1 - (s.val + q.val + r.val) % 2) + 3 * (1 - s.val)) % 4 := by decide
  have hneg4 : ∀ a b c d : Nat, a < 4 → b < 4 → c < 4 → d < 4 →
      ((4 - a) % 4 + (4 - b) % 4 + (4 - c) % 4 + (4 - d) % 4) % 4 = (16 - (a + b + c + d)) % 4 := by
    intro a b c d ha hb hc hd; omega
  have hg : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ 5 ≤ g := by omega
  rcases hg with rfl | rfl | rfl | rfl | rfl | hg5
  · have hfn : applyGenInvZi 0 v = fun x => v (permSwap01 x) := funext fun x => applyGenInvZi_0 v x
    rw [hfn]; exact hperm permSwap01 permSwap01 (by decide) (fun a b c => by rw [permSwap01_xor, permSwap01_xor])
  · have hfn : applyGenInvZi 1 v = fun x => v (permRotL x) := funext fun x => applyGenInvZi_1 v x
    rw [hfn]; exact hperm permRotL permRotR (by decide) (fun a b c => by rw [permRotL_xor, permRotL_xor])
  · have hsh : IsStabilizerState4 (fun x => v (permFlip0 x)) := hperm permFlip0 permFlip0 (by decide) permFlip0_xor3
    let f : Fin 16 → Fin 4 := fun x => if x.val &&& 1 == 0 then ⟨3, by decide⟩ else ⟨0, by decide⟩
    have hbit : ∀ x : Fin 16, (f x).val = 3 * (1 - x.val % 2) := by decide
    have hf2 : ∀ a b c : Fin 16, ((f (xor16 (xor16 a b) c)).val + (f a).val) % 2 = ((f b).val + (f c).val) % 2 := fun a b c => by
      rw [hbit, hbit, hbit, hbit, hbit3]; omega
    have hf3 : ∀ x0 a b c : Fin 16,
        ((f (xor16 (xor16 a b) c)).val + (f a).val + (f b).val + (f c).val) % 4 =
        ((f (xor16 (xor16 x0 a) b)).val + (f (xor16 (xor16 x0 a) c)).val +
         (f (xor16 (xor16 x0 b) c)).val + (f x0).val) % 4 := fun x0 a b c => by
      rw [hbit, hbit, hbit, hbit, hbit, hbit, hbit, hbit, hbit3, hbit3, hbit3, hbit3]
      exact hlin3_1m ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨b.val % 2, Nat.mod_lt _ (by decide)⟩
                     ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨x0.val % 2, Nat.mod_lt _ (by decide)⟩
    obtain ⟨As, x0s, θs, hs1, hs2, hs3, hs4, hs5⟩ := hsh
    refine ⟨As, x0s, fun x => ⟨((f x).val + (θs x).val) % 4, Nat.mod_lt _ (by decide)⟩, hs1, hs2, ?_, ?_, ?_⟩
    · intro x; rw [applyGenInvZi_2]
      have hif : (if (x.val &&& 1 == 0) = true then -Zi.I else 1) = iPow (f x).val := by
        dsimp only [f]; cases x.val &&& 1 == 0 <;> decide
      have h3x : v (permFlip0 x) = if As x = true then iPow (θs x).val else 0 := hs3 x
      rw [hif, h3x]; cases As x with
      | false => simp [Zi.mul_zero]
      | true => simp only [ite_true]; rw [← iPow_add]; dsimp only [iPow]; rw [Nat.mod_mod]
    · intro a b ha hb; have := hf2 x0s a b; have := hs4 a b ha hb; dsimp only; omega
    · intro a b c ha hb hc; have := hf3 x0s a b c; have := hs5 a b c ha hb hc; dsimp only; omega
  · have hsh : IsStabilizerState4 (fun x => v (permFlipAll x)) := hperm permFlipAll permFlipAll (by decide) permFlipAll_xor3
    obtain ⟨As, x0s, θs, hs1, hs2, hs3, hs4, hs5⟩ := hsh
    refine ⟨As, x0s, fun x => ⟨(4 - (θs x).val) % 4, Nat.mod_lt _ (by decide)⟩, hs1, hs2, ?_, ?_, ?_⟩
    · intro x; rw [applyGenInvZi_3]
      have h3x : v (permFlipAll x) = if As x = true then iPow (θs x).val else 0 := hs3 x
      rw [h3x]; cases As x with
      | false => simp only [Bool.false_eq_true, ite_false]; decide
      | true =>
        simp only [ite_true]
        have hc : ∀ k : Fin 4, ziConj (iPow k.val) = iPow ((4 - k.val) % 4) := by decide
        exact hc (θs x)
    · intro a b ha hb; have := hs4 a b ha hb; dsimp only
      have := (θs (xor16 (xor16 x0s a) b)).isLt; have := (θs x0s).isLt; have := (θs a).isLt; have := (θs b).isLt; omega
    · intro a b c ha hb hc; have h5 := hs5 a b c ha hb hc; dsimp only
      rw [hneg4 _ _ _ _ (θs _).isLt (θs _).isLt (θs _).isLt (θs _).isLt,
          hneg4 _ _ _ _ (θs _).isLt (θs _).isLt (θs _).isLt (θs _).isLt]
      have hL : (θs (xor16 (xor16 a b) c)).val + (θs a).val + (θs b).val + (θs c).val ≤ 16 := by
        have := (θs (xor16 (xor16 a b) c)).isLt; have := (θs a).isLt; have := (θs b).isLt; have := (θs c).isLt; omega
      have hR : (θs (xor16 (xor16 x0s a) b)).val + (θs (xor16 (xor16 x0s a) c)).val +
                (θs (xor16 (xor16 x0s b) c)).val + (θs x0s).val ≤ 16 := by
        have := (θs (xor16 (xor16 x0s a) b)).isLt; have := (θs (xor16 (xor16 x0s a) c)).isLt
        have := (θs (xor16 (xor16 x0s b) c)).isLt; have := (θs x0s).isLt; omega
      omega
  · let f : Fin 16 → Fin 4 := fun x => if weight x.val % 2 == 1 then ⟨2, by decide⟩ else ⟨0, by decide⟩
    have hf : ∀ x : Fin 16, (f x).val = 2 * (weight x.val % 2) := by decide
    have hres := hdiag f
      (fun a b c => by rw [hf, hf, hf, hf, hwt3]; omega)
      (fun x0 a b c => by
        rw [hf, hf, hf, hf, hf, hf, hf, hf, hwt3, hwt3, hwt3, hwt3]
        exact hlin3_mod4 ⟨2, by decide⟩ ⟨weight a.val % 2, Nat.mod_lt _ (by decide)⟩
          ⟨weight b.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨weight c.val % 2, Nat.mod_lt _ (by decide)⟩
          ⟨weight x0.val % 2, Nat.mod_lt _ (by decide)⟩)
    have hcoef : ∀ x : Fin 16, iPow (f x).val = if weight x.val % 2 == 1 then (-1 : Zi) else 1 := by decide
    have heq : (fun x => iPow (f x).val * v x) = applyGenInvZi 4 v := funext fun x => by rw [applyGenInvZi_4, hcoef x]
    rwa [heq] at hres
  · let f : Fin 16 → Fin 4 := fun x => if weight x.val % 2 == 1 then ⟨3, by decide⟩ else ⟨0, by decide⟩
    have hf : ∀ x : Fin 16, (f x).val = 3 * (weight x.val % 2) := by decide
    have hres := hdiag f
      (fun a b c => by rw [hf, hf, hf, hf, hwt3]; omega)
      (fun x0 a b c => by
        rw [hf, hf, hf, hf, hf, hf, hf, hf, hwt3, hwt3, hwt3, hwt3]
        exact hlin3_mod4 ⟨3, by decide⟩ ⟨weight a.val % 2, Nat.mod_lt _ (by decide)⟩
          ⟨weight b.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨weight c.val % 2, Nat.mod_lt _ (by decide)⟩
          ⟨weight x0.val % 2, Nat.mod_lt _ (by decide)⟩)
    have hcoef : ∀ x : Fin 16, iPow (f x).val = if weight x.val % 2 == 1 then -Zi.I else 1 := by decide
    have heq : (fun x => iPow (f x).val * v x) = applyGenInvZi g v := funext fun x => by rw [applyGenInvZi_ge5 hg5, hcoef x]
    rwa [heq] at hres

theorem applyGenInvZi_preserves_split4 (g : Nat) {s1 s2 s3 s4 : Fin 16 → Zi}
    (h : HasRank4ZiSplit4 s1 s2 s3 s4) :
    HasRank4ZiSplit4 (applyGenInvZi g s1) (applyGenInvZi g s2) (applyGenInvZi g s3) (applyGenInvZi g s4) := by
  obtain ⟨D, A1, A2, A3, A4, B1, B2, B3, B4, hD, hA, hB⟩ := h
  have hE_perm : ∀ (π : Fin 16 → Fin 16), (∀ x, E4 (π x) = E4 x) → (∀ x, O4 (π x) = O4 x) →
      HasRank4ZiSplit4 (fun x => s1 (π x)) (fun x => s2 (π x)) (fun x => s3 (π x)) (fun x => s4 (π x)) :=
    fun π hE hO => ⟨D, A1, A2, A3, A4, B1, B2, B3, B4, hD,
      fun x => by rw [← hE x]; exact hA (π x), fun x => by rw [← hO x]; exact hB (π x)⟩
  have mv : ∀ a b c : Zi, a * (b * c) = b * (a * c) := fun a b c => by rw [← Zi.mul_assoc, Zi.mul_comm a b, Zi.mul_assoc]
  have mv4 : ∀ a b c d : Zi, a * (b * (c * d)) = (a * c) * (b * d) := fun a b c d => by
    rw [← Zi.mul_assoc, ← Zi.mul_assoc, Zi.mul_comm (a * b) c, ← Zi.mul_assoc c a b,
        Zi.mul_comm c a, Zi.mul_assoc (a * c) b d]
  have hg : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ 5 ≤ g := by omega
  rcases hg with rfl | rfl | rfl | rfl | rfl | hg5
  · have hf : ∀ v, applyGenInvZi 0 v = fun x => v (permSwap01 x) := fun v => funext fun x => applyGenInvZi_0 v x
    rw [hf, hf, hf, hf]; exact hE_perm permSwap01 (by decide) (by decide)
  · have hf : ∀ v, applyGenInvZi 1 v = fun x => v (permRotL x) := fun v => funext fun x => applyGenInvZi_1 v x
    rw [hf, hf, hf, hf]; exact hE_perm permRotL (by decide) (by decide)
  · have hE2 : ∀ x : Fin 16, (if (x.val &&& 1 == 0) = true then -Zi.I else 1) * E4 (permFlip0 x) = O4 x := by decide
    have hO2 : ∀ x : Fin 16, (if (x.val &&& 1 == 0) = true then -Zi.I else 1) * O4 (permFlip0 x) = (-Zi.I) * E4 x := by decide
    refine ⟨D, Zi.I * B1, Zi.I * B2, Zi.I * B3, Zi.I * B4, A1, A2, A3, A4, hD, ?_, ?_⟩
    · intro x; rw [applyGenInvZi_2, applyGenInvZi_2, applyGenInvZi_2, applyGenInvZi_2]
      have hx := congrArg (fun z => Zi.I * ((if (x.val &&& 1 == 0) = true then -Zi.I else 1) * z)) (hB (permFlip0 x))
      rw [Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add,
          mv4 _ _ B1, mv4 _ _ B2, mv4 _ _ B3, mv4 _ _ B4] at hx
      have hrhs : Zi.I * ((if (x.val &&& 1 == 0) = true then -Zi.I else 1) * (D * O4 (permFlip0 x))) = D * E4 x := by
        rw [mv _ D, hO2 x, mv Zi.I D, ← Zi.mul_assoc Zi.I (-Zi.I), show Zi.I * (-Zi.I) = 1 by decide, Zi.one_mul]
      rwa [hrhs] at hx
    · intro x; rw [applyGenInvZi_2, applyGenInvZi_2, applyGenInvZi_2, applyGenInvZi_2]
      have hx := congrArg (fun z => (if (x.val &&& 1 == 0) = true then -Zi.I else 1) * z) (hA (permFlip0 x))
      rw [Zi.mul_add, Zi.mul_add, Zi.mul_add, mv _ A1, mv _ A2, mv _ A3, mv _ A4, mv _ D, hE2 x] at hx; exact hx
  · have hE3 : ∀ x : Fin 16, ziConj (E4 (permFlipAll x)) = (-1 : Zi) * E4 x := by decide
    have hO3 : ∀ x : Fin 16, ziConj (O4 (permFlipAll x)) = (-Zi.I) * O4 x := by decide
    refine ⟨ziConj D, -ziConj A1, -ziConj A2, -ziConj A3, -ziConj A4,
            Zi.I * ziConj B1, Zi.I * ziConj B2, Zi.I * ziConj B3, Zi.I * ziConj B4,
            ziConj_ne_zero hD, ?_, ?_⟩
    · intro x; rw [applyGenInvZi_3, applyGenInvZi_3, applyGenInvZi_3, applyGenInvZi_3]
      have hx := congrArg (fun z => (-1 : Zi) * ziConj z) (hA (permFlipAll x))
      have hm1 : ∀ z : Zi, (-1 : Zi) * z = -z := fun z => by rw [Zi.neg_mul, Zi.one_mul]
      rw [ziConj_add, ziConj_add, ziConj_add, ziConj_mul, ziConj_mul, ziConj_mul, ziConj_mul, ziConj_mul,
          hE3 x, Zi.mul_add, Zi.mul_add, Zi.mul_add,
          ← Zi.mul_assoc, ← Zi.mul_assoc, ← Zi.mul_assoc, ← Zi.mul_assoc,
          mv (-1) (ziConj D), ← Zi.mul_assoc (-1) (-1),
          hm1, hm1, hm1, hm1, show (-1 : Zi) * (-1 : Zi) = 1 by decide, Zi.one_mul] at hx; exact hx
    · intro x; rw [applyGenInvZi_3, applyGenInvZi_3, applyGenInvZi_3, applyGenInvZi_3]
      have hx := congrArg (fun z => Zi.I * ziConj z) (hB (permFlipAll x))
      rw [ziConj_add, ziConj_add, ziConj_add, ziConj_mul, ziConj_mul, ziConj_mul, ziConj_mul, ziConj_mul,
          hO3 x, Zi.mul_add, Zi.mul_add, Zi.mul_add,
          ← Zi.mul_assoc, ← Zi.mul_assoc, ← Zi.mul_assoc, ← Zi.mul_assoc,
          mv Zi.I (ziConj D), ← Zi.mul_assoc Zi.I (-Zi.I),
          show Zi.I * (-Zi.I) = 1 by decide, Zi.one_mul] at hx; exact hx
  · have hE4 : ∀ x : Fin 16, (if (weight x.val % 2 == 1) = true then (-1 : Zi) else 1) * E4 x = E4 x := by decide
    have hO4 : ∀ x : Fin 16, (if (weight x.val % 2 == 1) = true then (-1 : Zi) else 1) * O4 x = (-1 : Zi) * O4 x := by decide
    refine ⟨D, A1, A2, A3, A4, -B1, -B2, -B3, -B4, hD, ?_, ?_⟩
    · intro x; rw [applyGenInvZi_4, applyGenInvZi_4, applyGenInvZi_4, applyGenInvZi_4]
      have hx := congrArg (fun z => (if (weight x.val % 2 == 1) = true then (-1 : Zi) else 1) * z) (hA x)
      rw [Zi.mul_add, Zi.mul_add, Zi.mul_add, mv _ A1, mv _ A2, mv _ A3, mv _ A4, mv _ D, hE4 x] at hx; exact hx
    · intro x; rw [applyGenInvZi_4, applyGenInvZi_4, applyGenInvZi_4, applyGenInvZi_4]
      have hx := congrArg (fun z => (-1 : Zi) * ((if (weight x.val % 2 == 1) = true then (-1 : Zi) else 1) * z)) (hB x)
      have hm1 : ∀ a b c : Zi, (-1 : Zi) * (a * (b * c)) = (-b) * (a * c) := fun a b c => by
        rw [mv4 (-1) a b c, Zi.neg_mul, Zi.one_mul]
      rw [Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add,
          hm1 _ B1, hm1 _ B2, hm1 _ B3, hm1 _ B4] at hx
      have hrhs : (-1 : Zi) * ((if (weight x.val % 2 == 1) = true then (-1 : Zi) else 1) * (D * O4 x)) = D * O4 x := by
        rw [mv _ D, hO4 x, mv (-1) D, ← Zi.mul_assoc (-1) (-1), show (-1 : Zi) * (-1 : Zi) = 1 by decide, Zi.one_mul]
      rwa [hrhs] at hx
  · have hE5 : ∀ x : Fin 16, (if (weight x.val % 2 == 1) = true then -Zi.I else 1) * E4 x = E4 x := by decide
    have hO5 : ∀ x : Fin 16, (if (weight x.val % 2 == 1) = true then -Zi.I else 1) * O4 x = (-Zi.I) * O4 x := by decide
    refine ⟨D, A1, A2, A3, A4, Zi.I * B1, Zi.I * B2, Zi.I * B3, Zi.I * B4, hD, ?_, ?_⟩
    · intro x; rw [applyGenInvZi_ge5 hg5, applyGenInvZi_ge5 hg5, applyGenInvZi_ge5 hg5, applyGenInvZi_ge5 hg5]
      have hx := congrArg (fun z => (if (weight x.val % 2 == 1) = true then -Zi.I else 1) * z) (hA x)
      rw [Zi.mul_add, Zi.mul_add, Zi.mul_add, mv _ A1, mv _ A2, mv _ A3, mv _ A4, mv _ D, hE5 x] at hx; exact hx
    · intro x; rw [applyGenInvZi_ge5 hg5, applyGenInvZi_ge5 hg5, applyGenInvZi_ge5 hg5, applyGenInvZi_ge5 hg5]
      have hx := congrArg (fun z => Zi.I * ((if (weight x.val % 2 == 1) = true then -Zi.I else 1) * z)) (hB x)
      rw [Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add,
          mv4 _ _ B1, mv4 _ _ B2, mv4 _ _ B3, mv4 _ _ B4] at hx
      have hrhs : Zi.I * ((if (weight x.val % 2 == 1) = true then -Zi.I else 1) * (D * O4 x)) = D * O4 x := by
        rw [mv _ D, hO5 x, mv Zi.I D, ← Zi.mul_assoc Zi.I (-Zi.I), show Zi.I * (-Zi.I) = 1 by decide, Zi.one_mul]
      rwa [hrhs] at hx

end Wirkung.StabilizerRankT5.Peel
