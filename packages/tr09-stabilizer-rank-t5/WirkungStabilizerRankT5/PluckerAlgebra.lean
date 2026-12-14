/-
  Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
  Pure Lean 4.36.0 Core (`import Init` only, zero Mathlib, zero Classical.choice):
    - Generic `N`-dimensional `ring_to_zi_split_gen` & `ring_to_zi_split4` (works for N=16 and N=32!)
    - Generic `N`-dimensional `primeDescent6` & `zi_split4_to_f5_plane` (Plücker minors mod `2 - i`)
    - SWAR nibble soundness (`mod5Fast`, `scaleRawFast`, `toQ14Fast`, `applyGenFast`, `projKey`, `checkAddTbl`)
    - All 6 `G_4_tilde` generators & inverses preserving `IsStabilizerState4` and `HasRank4ZiSplit4`
-/
import WirkungStabilizerRankT5.PeelDefs

set_option maxHeartbeats 1600000
set_option maxRecDepth 200000

namespace Wirkung.StabilizerRankT5.Peel

open Wirkung.StabilizerRankT5
open Wirkung.StabilizerRankT5.Rays

-- ============================================================================
-- 1. GENERIC N-DIMENSIONAL RING-TO-Z[i] SPLITTING (ZERO CHOICE, ZERO FRACTIONS)
-- ============================================================================

def sumR {R : Type} (C : Cyclo8Ring R) : ∀ {k : Nat}, (Fin k → R) → R
  | 0, _ => C.zero
  | _ + 1, f => C.add (sumR C (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) (f ⟨_, Nat.lt_succ_self _⟩)

def sumZi : ∀ {k : Nat}, (Fin k → Zi) → Zi
  | 0, _ => 0
  | _ + 1, f => sumZi (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) + f ⟨_, Nat.lt_succ_self _⟩

private theorem sumR_add {R : Type} (C : Cyclo8Ring R) :
    ∀ {k : Nat} (f g : Fin k → R),
      C.add (sumR C f) (sumR C g) = sumR C (fun j => C.add (f j) (g j))
  | 0, _, _ => C.add_zero C.zero
  | n + 1, f, g => by
    dsimp only [sumR]
    have ih := sumR_add C (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
                          (fun j : Fin n => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    rw [C.add_assoc, ← C.add_assoc (f ⟨n, _⟩), C.add_comm (f ⟨n, _⟩) (sumR C _),
        C.add_assoc (sumR C _), ← C.add_assoc (sumR C _), ih]

private theorem sumR_mul_left {R : Type} (C : Cyclo8Ring R) (a : R) :
    ∀ {k : Nat} (f : Fin k → R),
      C.mul a (sumR C f) = sumR C (fun j => C.mul a (f j))
  | 0, _ => C.mul_zero a
  | n + 1, f => by
    dsimp only [sumR]
    rw [C.mul_add, sumR_mul_left C a (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)]

private theorem sumR_neg {R : Type} (C : Cyclo8Ring R) :
    ∀ {k : Nat} (f : Fin k → R),
      C.neg (sumR C f) = sumR C (fun j => C.neg (f j))
  | 0, _ => by
    have h := C.add_neg C.zero
    rw [C.zero_add] at h
    exact h
  | n + 1, f => by
    dsimp only [sumR]
    have hadd_neg : ∀ x y : R, C.neg (C.add x y) = C.add (C.neg x) (C.neg y) := by
      intro x y
      have h1 : C.add (C.add x y) (C.add (C.neg x) (C.neg y)) = C.zero := by
        rw [C.add_assoc, ← C.add_assoc y, C.add_comm y (C.neg x), C.add_assoc (C.neg x),
            C.add_neg y, C.add_zero, C.add_neg x]
      have h2 := congrArg (C.add (C.neg (C.add x y))) h1
      rw [← C.add_assoc, C.add_comm (C.neg (C.add x y)), C.add_neg, C.zero_add, C.add_zero] at h2
      exact h2.symm
    rw [hadd_neg, sumR_neg C (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)]

private theorem sumZi_sub : ∀ {k : Nat} (f g : Fin k → Zi),
    sumZi f - sumZi g = sumZi (fun j => f j - g j)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    dsimp only [sumZi]
    have ih := sumZi_sub (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
                         (fun j : Fin n => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    rw [Zi.sub_eq_add_neg, Zi.sub_eq_add_neg, ← ih]
    have neg_add : ∀ a b : Zi, -(a + b) = (-a) + (-b) := fun a b => by
      cases a; cases b; change (⟨-(_ + _), -(_ + _)⟩ : Zi) = ⟨-_ + -_, -_ + -_⟩; congr 1 <;> omega
    rw [neg_add, Zi.add_assoc, ← Zi.add_assoc (f ⟨n, _⟩), Zi.add_comm (f ⟨n, _⟩) (-sumZi _),
        Zi.add_assoc (-sumZi _), ← Zi.add_assoc (sumZi _), ← Zi.sub_eq_add_neg]

private theorem sumZi_mul_right (a : Zi) : ∀ {k : Nat} (f : Fin k → Zi),
    sumZi f * a = sumZi (fun j => f j * a)
  | 0, _ => Zi.zero_mul a
  | n + 1, f => by
    dsimp only [sumZi]
    rw [Zi.add_mul, sumZi_mul_right a (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)]

private theorem find_nz_fin {N : Nat} (f : Fin N → Zi) :
    (∃ p : Fin N, f p ≠ 0) ∨ (∀ x : Fin N, f x = 0) := by
  suffices h : ∀ m (hm : m ≤ N),
      (∃ p : Fin N, p.val < m ∧ f p ≠ 0) ∨ (∀ x : Fin N, x.val < m → f x = 0) by
    rcases h N (Nat.le_refl N) with ⟨p, _, hp⟩ | hall
    · exact Or.inl ⟨p, hp⟩
    · exact Or.inr (fun x => hall x x.isLt)
  intro m
  induction m with
  | zero => intro _; exact Or.inr (fun x hx => False.elim (Nat.not_lt_zero x.val hx))
  | succ k ih =>
    intro hk
    let pk : Fin N := ⟨k, hk⟩
    cases decEq (f pk) 0 with
    | isFalse hnz => exact Or.inl ⟨pk, Nat.lt_succ_self k, hnz⟩
    | isTrue hz =>
      rcases ih (Nat.le_of_lt hk) with ⟨p, hlt, hnz⟩ | hall
      · exact Or.inl ⟨p, Nat.lt_succ_of_lt hlt, hnz⟩
      · refine Or.inr (fun x hx => ?_)
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
        | inl hlt => exact hall x hlt
        | inr heq =>
          have hpx : x = pk := Fin.ext heq
          rw [hpx]; exact hz

private theorem ofZi_neg {R : Type} (C : Cyclo8Ring R) (a : Zi) :
    C.ofZi (-a) = C.neg (C.ofZi a) := by
  have h1 : C.add (C.ofZi a) (C.ofZi (-a)) = C.zero := by
    rw [← C.ofZi_add, Zi.add_neg_self, C.ofZi_zero]
  have h2 := congrArg (C.add (C.neg (C.ofZi a))) h1
  rw [← C.add_assoc, C.add_comm (C.neg (C.ofZi a)), C.add_neg, C.zero_add, C.add_zero] at h2
  exact h2

private theorem ofZi_sub {R : Type} (C : Cyclo8Ring R) (a b : Zi) :
    C.ofZi (a - b) = C.add (C.ofZi a) (C.neg (C.ofZi b)) := by
  rw [Zi.sub_eq_add_neg, C.ofZi_add, ofZi_neg]

private theorem mul_neg_R {R : Type} (C : Cyclo8Ring R) (a b : R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) := by
  have h1 : C.add (C.mul a b) (C.mul a (C.neg b)) = C.zero := by
    rw [← C.mul_add, C.add_neg, C.mul_zero]
  have h2 := congrArg (C.add (C.neg (C.mul a b))) h1
  rw [← C.add_assoc, C.add_comm (C.neg (C.mul a b)), C.add_neg, C.zero_add, C.add_zero] at h2
  exact h2

theorem zi_mul_ne_zero' {a b : Zi} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  rcases Zi.mul_eq_zero_iff a b hab with h | h
  · exact ha h
  · exact hb h

theorem ring_to_zi_split_gen {R : Type} (C : Cyclo8Ring R) {N : Nat} :
    ∀ (k : Nat) (s : Fin k → Fin N → Zi) (c : Fin k → R) (E O : Fin N → Zi),
      (∀ x : Fin N, sumR C (fun j => C.mul (c j) (C.ofZi (s j x))) =
        C.add (C.ofZi (E x)) (C.mul C.zeta8 (C.ofZi (O x)))) →
      ∃ (D : Zi) (A B : Fin k → Zi), D ≠ 0 ∧
        (∀ x : Fin N, sumZi (fun j => A j * s j x) = D * E x) ∧
        (∀ x : Fin N, sumZi (fun j => B j * s j x) = D * O x) := by
  intro k
  induction k with
  | zero =>
    intro s c E O hspan
    refine ⟨1, fun j => Fin.elim0 j, fun j => Fin.elim0 j, by decide, ?_, ?_⟩
    · intro x
      have h0 : C.add (C.ofZi (0 : Zi)) (C.mul C.zeta8 (C.ofZi (0 : Zi))) =
          C.add (C.ofZi (E x)) (C.mul C.zeta8 (C.ofZi (O x))) := by
        rw [C.ofZi_zero, C.mul_zero, C.add_zero]; exact hspan x
      have hE := (C.indep_eq h0).1
      dsimp only [sumZi]; rw [Zi.one_mul, ← hE]
    · intro x
      have h0 : C.add (C.ofZi (0 : Zi)) (C.mul C.zeta8 (C.ofZi (0 : Zi))) =
          C.add (C.ofZi (E x)) (C.mul C.zeta8 (C.ofZi (O x))) := by
        rw [C.ofZi_zero, C.mul_zero, C.add_zero]; exact hspan x
      have hO := (C.indep_eq h0).2
      dsimp only [sumZi]; rw [Zi.one_mul, ← hO]
  | succ n ih =>
    intro s c E O hspan
    let sn : Fin N → Zi := s ⟨n, Nat.lt_succ_self n⟩
    let sPre : Fin n → Fin N → Zi := fun j => s ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    let cPre : Fin n → R := fun j => c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    rcases find_nz_fin sn with ⟨p, hdp⟩ | hzero
    · let d : Zi := sn p
      let s' : Fin n → Fin N → Zi := fun j x => d * sPre j x - sn x * sPre j p
      let E' : Fin N → Zi := fun x => d * E x - sn x * E p
      let O' : Fin N → Zi := fun x => d * O x - sn x * O p
      have hspan' : ∀ x : Fin N, sumR C (fun j => C.mul (cPre j) (C.ofZi (s' j x))) =
          C.add (C.ofZi (E' x)) (C.mul C.zeta8 (C.ofZi (O' x))) := by
        intro x
        have hx := congrArg (C.mul (C.ofZi d)) (hspan x)
        have hp := congrArg (fun t => C.neg (C.mul (C.ofZi (sn x)) t)) (hspan p)
        have hcomb : C.add (C.mul (C.ofZi d) (sumR C (fun j => C.mul (c j) (C.ofZi (s j x)))))
                           (C.neg (C.mul (C.ofZi (sn x)) (sumR C (fun j => C.mul (c j) (C.ofZi (s j p)))))) =
                     C.add (C.mul (C.ofZi d) (C.add (C.ofZi (E x)) (C.mul C.zeta8 (C.ofZi (O x)))))
                           (C.neg (C.mul (C.ofZi (sn x)) (C.add (C.ofZi (E p)) (C.mul C.zeta8 (C.ofZi (O p)))))) := by
          rw [hx, hp]
        dsimp only [sumR] at hcomb
        have mv : ∀ (u : Zi) (a : R) (v : Zi),
            C.mul (C.ofZi u) (C.mul a (C.ofZi v)) = C.mul a (C.ofZi (u * v)) := by
          intro u a v; rw [C.ofZi_mul, ← C.mul_assoc, C.mul_comm (C.ofZi u) a, C.mul_assoc]
        have stepEO : ∀ (u v w : Zi),
            C.mul (C.ofZi u) (C.add (C.ofZi v) (C.mul C.zeta8 (C.ofZi w))) =
            C.add (C.ofZi (u * v)) (C.mul C.zeta8 (C.ofZi (u * w))) := by
          intro u v w
          rw [C.mul_add, ← C.ofZi_mul, ← C.mul_assoc, C.mul_comm (C.ofZi u) C.zeta8,
              C.mul_assoc, ← C.ofZi_mul]
        rw [stepEO d (E x) (O x), stepEO (sn x) (E p) (O p)] at hcomb
        have hneg_add : ∀ a b : R, C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
          intro a b
          have h1 : C.add (C.add a b) (C.add (C.neg a) (C.neg b)) = C.zero := by
            rw [C.add_assoc, ← C.add_assoc b, C.add_comm b (C.neg a), C.add_assoc (C.neg a),
                C.add_neg b, C.add_zero, C.add_neg a]
          have h2 := congrArg (C.add (C.neg (C.add a b))) h1
          rw [← C.add_assoc, C.add_comm (C.neg (C.add a b)), C.add_neg, C.zero_add, C.add_zero] at h2
          exact h2.symm
        have swap4 : ∀ w x y z : R,
            C.add (C.add w x) (C.add y z) = C.add (C.add w y) (C.add x z) := by
          intro w x y z
          rw [C.add_assoc, C.add_assoc, ← C.add_assoc x, C.add_comm x y, C.add_assoc y]
        rw [hneg_add, swap4] at hcomb
        have hrhs : C.add (C.add (C.ofZi (d * E x)) (C.neg (C.ofZi (sn x * E p))))
                          (C.add (C.mul C.zeta8 (C.ofZi (d * O x)))
                                 (C.neg (C.mul C.zeta8 (C.ofZi (sn x * O p))))) =
                    C.add (C.ofZi (E' x)) (C.mul C.zeta8 (C.ofZi (O' x))) := by
          rw [← ofZi_sub C, ← mul_neg_R C, ← C.mul_add, ← ofZi_sub C]
        rw [hrhs] at hcomb
        rw [C.mul_add, C.mul_add, hneg_add, swap4] at hcomb
        have hlast : C.add (C.mul (C.ofZi d) (C.mul (c ⟨n, Nat.lt_succ_self n⟩) (C.ofZi (sn x))))
                           (C.neg (C.mul (C.ofZi (sn x)) (C.mul (c ⟨n, Nat.lt_succ_self n⟩) (C.ofZi d)))) =
                     C.zero := by
          rw [mv, mv, Zi.mul_comm (sn x) d, C.add_neg]
        rw [hlast, C.add_zero] at hcomb
        rw [sumR_mul_left, sumR_mul_left, sumR_neg, sumR_add] at hcomb
        have hlhs : sumR C (fun j : Fin n =>
              C.add (C.mul (C.ofZi d) (C.mul (cPre j) (C.ofZi (sPre j x))))
                    (C.neg (C.mul (C.ofZi (sn x)) (C.mul (cPre j) (C.ofZi (sPre j p)))))) =
            sumR C (fun j : Fin n => C.mul (cPre j) (C.ofZi (s' j x))) := by
          congr 1; funext j
          rw [mv, mv, ← mul_neg_R C, ← C.mul_add, ← ofZi_sub C]
        rwa [hlhs] at hcomb
      obtain ⟨D', A', B', hD', hA', hB'⟩ := ih s' cPre E' O' hspan'
      let A : Fin (n + 1) → Zi := fun j =>
        if h : j.val < n then A' ⟨j.val, h⟩ * d
        else D' * E p - sumZi (fun i => A' i * sPre i p)
      let B : Fin (n + 1) → Zi := fun j =>
        if h : j.val < n then B' ⟨j.val, h⟩ * d
        else D' * O p - sumZi (fun i => B' i * sPre i p)
      refine ⟨D' * d, A, B, zi_mul_ne_zero' hD' hdp, ?_, ?_⟩
      · intro x
        dsimp only [sumZi]
        have hpre : (fun j : Fin n => A ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * sPre j x) =
            (fun j : Fin n => A' j * (d * sPre j x)) := by
          funext j; dsimp only [A]; rw [dite_eq_left j.isLt, Zi.mul_assoc]
        have hlast : A ⟨n, Nat.lt_succ_self n⟩ = D' * E p - sumZi (fun i => A' i * sPre i p) := by
          dsimp only [A]; rw [dite_eq_right (Nat.lt_irrefl n)]
        change sumZi (fun j : Fin n => A ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * sPre j x) +
               A ⟨n, Nat.lt_succ_self n⟩ * sn x = (D' * d) * E x
        rw [hpre, hlast, Zi.sub_mul, sumZi_mul_right]
        have hsum_eq : sumZi (fun j : Fin n => A' j * (d * sPre j x)) -
                       sumZi (fun i : Fin n => A' i * sPre i p * sn x) =
                       D' * (d * E x - sn x * E p) := by
          rw [sumZi_sub, ← hA' x]
          congr 1; funext j; dsimp only [s']
          rw [Zi.mul_sub, Zi.mul_assoc (A' j) (sPre j p) (sn x), Zi.mul_comm (sPre j p) (sn x)]
        have hmove : ∀ u v w t : Zi, u - v = t - w → u + (w - v) = t := by
          intro u v w t h
          cases u with | mk ur ui => cases v with | mk vr vi => cases w with | mk wr wi => cases t with | mk tr ti =>
          change (⟨ur - vr, ui - vi⟩ : Zi) = ⟨tr - wr, ti - wi⟩ at h
          injection h with hr hi
          change (⟨ur + (wr - vr), ui + (wi - vi)⟩ : Zi) = ⟨tr, ti⟩; congr 1 <;> omega
        refine hmove _ _ _ _ ?_
        rw [hsum_eq, Zi.mul_sub, Zi.mul_assoc D' d (E x),
            Zi.mul_assoc D' (E p) (sn x), Zi.mul_comm (E p) (sn x), ← Zi.mul_assoc D' (sn x) (E p)]
      · intro x
        dsimp only [sumZi]
        have hpre : (fun j : Fin n => B ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * sPre j x) =
            (fun j : Fin n => B' j * (d * sPre j x)) := by
          funext j; dsimp only [B]; rw [dite_eq_left j.isLt, Zi.mul_assoc]
        have hlast : B ⟨n, Nat.lt_succ_self n⟩ = D' * O p - sumZi (fun i => B' i * sPre i p) := by
          dsimp only [B]; rw [dite_eq_right (Nat.lt_irrefl n)]
        change sumZi (fun j : Fin n => B ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * sPre j x) +
               B ⟨n, Nat.lt_succ_self n⟩ * sn x = (D' * d) * O x
        rw [hpre, hlast, Zi.sub_mul, sumZi_mul_right]
        have hsum_eq : sumZi (fun j : Fin n => B' j * (d * sPre j x)) -
                       sumZi (fun i : Fin n => B' i * sPre i p * sn x) =
                       D' * (d * O x - sn x * O p) := by
          rw [sumZi_sub, ← hB' x]
          congr 1; funext j; dsimp only [s']
          rw [Zi.mul_sub, Zi.mul_assoc (B' j) (sPre j p) (sn x), Zi.mul_comm (sPre j p) (sn x)]
        have hmove : ∀ u v w t : Zi, u - v = t - w → u + (w - v) = t := by
          intro u v w t h
          cases u with | mk ur ui => cases v with | mk vr vi => cases w with | mk wr wi => cases t with | mk tr ti =>
          change (⟨ur - vr, ui - vi⟩ : Zi) = ⟨tr - wr, ti - wi⟩ at h
          injection h with hr hi
          change (⟨ur + (wr - vr), ui + (wi - vi)⟩ : Zi) = ⟨tr, ti⟩; congr 1 <;> omega
        refine hmove _ _ _ _ ?_
        rw [hsum_eq, Zi.mul_sub, Zi.mul_assoc D' d (O x),
            Zi.mul_assoc D' (O p) (sn x), Zi.mul_comm (O p) (sn x), ← Zi.mul_assoc D' (sn x) (O p)]
    · have hspan' : ∀ x : Fin N, sumR C (fun j => C.mul (cPre j) (C.ofZi (sPre j x))) =
          C.add (C.ofZi (E x)) (C.mul C.zeta8 (C.ofZi (O x))) := by
        intro x
        have hx := hspan x
        dsimp only [sumR] at hx
        have h0 : s ⟨n, Nat.lt_succ_self n⟩ x = 0 := hzero x
        rw [h0, C.ofZi_zero, C.mul_zero, C.add_zero] at hx
        exact hx
      obtain ⟨D, A', B', hD, hA', hB'⟩ := ih sPre cPre E O hspan'
      let A : Fin (n + 1) → Zi := fun j => if h : j.val < n then A' ⟨j.val, h⟩ else 0
      let B : Fin (n + 1) → Zi := fun j => if h : j.val < n then B' ⟨j.val, h⟩ else 0
      refine ⟨D, A, B, hD, ?_, ?_⟩
      · intro x
        dsimp only [sumZi]
        have hlast : A ⟨n, Nat.lt_succ_self n⟩ = 0 := by dsimp only [A]; rw [dite_eq_right (Nat.lt_irrefl n)]
        rw [hlast, Zi.zero_mul, Zi.add_zero]
        have hpre : (fun j : Fin n => A ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * sPre j x) =
            (fun j : Fin n => A' j * sPre j x) := by
          funext j; dsimp only [A]; rw [dite_eq_left j.isLt]
        change sumZi (fun j : Fin n => A ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * sPre j x) = D * E x
        rw [hpre]; exact hA' x
      · intro x
        dsimp only [sumZi]
        have hlast : B ⟨n, Nat.lt_succ_self n⟩ = 0 := by dsimp only [B]; rw [dite_eq_right (Nat.lt_irrefl n)]
        rw [hlast, Zi.zero_mul, Zi.add_zero]
        have hpre : (fun j : Fin n => B ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * sPre j x) =
            (fun j : Fin n => B' j * sPre j x) := by
          funext j; dsimp only [B]; rw [dite_eq_left j.isLt]
        change sumZi (fun j : Fin n => B ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * sPre j x) = D * O x
        rw [hpre]; exact hB' x

theorem ring_to_zi_split4 {R : Type} (C : Cyclo8Ring R) {N : Nat}
    (s1 s2 s3 s4 E O : Fin N → Zi) (c1 c2 c3 c4 : R)
    (hspan : ∀ x : Fin N,
      C.add (C.add (C.add (C.mul c1 (C.ofZi (s1 x))) (C.mul c2 (C.ofZi (s2 x))))
                   (C.mul c3 (C.ofZi (s3 x))))
            (C.mul c4 (C.ofZi (s4 x))) =
      C.add (C.ofZi (E x)) (C.mul C.zeta8 (C.ofZi (O x)))) :
    ∃ D A1 A2 A3 A4 B1 B2 B3 B4 : Zi, D ≠ 0 ∧
      (∀ x : Fin N, A1 * s1 x + A2 * s2 x + A3 * s3 x + A4 * s4 x = D * E x) ∧
      (∀ x : Fin N, B1 * s1 x + B2 * s2 x + B3 * s3 x + B4 * s4 x = D * O x) := by
  let s : Fin 4 → Fin N → Zi := fun j => match j.val with | 0 => s1 | 1 => s2 | 2 => s3 | _ => s4
  let c : Fin 4 → R := fun j => match j.val with | 0 => c1 | 1 => c2 | 2 => c3 | _ => c4
  have hsp : ∀ x : Fin N, sumR C (fun j => C.mul (c j) (C.ofZi (s j x))) =
      C.add (C.ofZi (E x)) (C.mul C.zeta8 (C.ofZi (O x))) := by
    intro x; dsimp only [sumR, s, c]; rw [C.zero_add]; exact hspan x
  obtain ⟨D, A, B, hD, hA, hB⟩ := ring_to_zi_split_gen C 4 s c E O hsp
  refine ⟨D, A ⟨0, by decide⟩, A ⟨1, by decide⟩, A ⟨2, by decide⟩, A ⟨3, by decide⟩,
             B ⟨0, by decide⟩, B ⟨1, by decide⟩, B ⟨2, by decide⟩, B ⟨3, by decide⟩, hD, ?_, ?_⟩
  · intro x; have hx := hA x; dsimp only [sumZi, s] at hx; rwa [Zi.zero_add] at hx
  · intro x; have hx := hB x; dsimp only [sumZi, s] at hx; rwa [Zi.zero_add] at hx

-- ============================================================================
-- 2. GENERIC N-DIMENSIONAL PLÜCKER DESCENT MOD (2 - i) -> F_5 PROJECTIVE LINE
-- ============================================================================

private theorem zi_p5_ne_zero : Zi.p5 ≠ 0 := by decide

private theorem norm_divP5_le (z : Zi) (h : Zi.phi z = 0) : Zi.norm (Zi.divP5 z) ≤ Zi.norm z := by
  cases decEq z 0 with
  | isTrue hz => subst hz; decide
  | isFalse hnz => exact Nat.le_of_lt (Zi.norm_divP5_lt z h hnz)

private theorem primeDescent6 {N : Nat} (q1 q2 q3 q4 : Fin N → Zi) :
    ∀ (M : Nat) (m12 m13 m14 m23 m24 m34 : Zi),
      Zi.norm m12 + Zi.norm m13 + Zi.norm m14 + Zi.norm m23 + Zi.norm m24 + Zi.norm m34 ≤ M →
      (m12 ≠ 0 ∨ m13 ≠ 0 ∨ m14 ≠ 0 ∨ m23 ≠ 0 ∨ m24 ≠ 0 ∨ m34 ≠ 0) →
      (∀ x, m14 * q1 x + m24 * q2 x + m34 * q3 x = 0) →
      (∀ x, m13 * q1 x + m23 * q2 x - m34 * q4 x = 0) →
      (∀ x, m12 * q1 x - m23 * q3 x - m24 * q4 x = 0) →
      ∃ n12 n13 n14 n23 n24 n34 : Zi,
        (Zi.phi n12 ≠ 0 ∨ Zi.phi n13 ≠ 0 ∨ Zi.phi n14 ≠ 0 ∨
         Zi.phi n23 ≠ 0 ∨ Zi.phi n24 ≠ 0 ∨ Zi.phi n34 ≠ 0) ∧
        (∀ x, n14 * q1 x + n24 * q2 x + n34 * q3 x = 0) ∧
        (∀ x, n13 * q1 x + n23 * q2 x - n34 * q4 x = 0) ∧
        (∀ x, n12 * q1 x - n23 * q3 x - n24 * q4 x = 0) := by
  intro M
  induction M with
  | zero =>
    intro m12 m13 m14 m23 m24 m34 hle hne _ _ _
    have h0 : ∀ z : Zi, Zi.norm z = 0 → z = 0 := fun z => (Zi.norm_eq_zero_iff z).mp
    rcases hne with h | h | h | h | h | h <;> exact False.elim (h (h0 _ (by omega)))
  | succ K ih =>
    intro m12 m13 m14 m23 m24 m34 hle hne h1 h2 h3
    cases decEq (Zi.phi m12) 0 with
    | isFalse h => exact ⟨m12, m13, m14, m23, m24, m34, Or.inl h, h1, h2, h3⟩
    | isTrue h12 =>
    cases decEq (Zi.phi m13) 0 with
    | isFalse h => exact ⟨m12, m13, m14, m23, m24, m34, Or.inr (Or.inl h), h1, h2, h3⟩
    | isTrue h13 =>
    cases decEq (Zi.phi m14) 0 with
    | isFalse h => exact ⟨m12, m13, m14, m23, m24, m34, Or.inr (Or.inr (Or.inl h)), h1, h2, h3⟩
    | isTrue h14 =>
    cases decEq (Zi.phi m23) 0 with
    | isFalse h => exact ⟨m12, m13, m14, m23, m24, m34, Or.inr (Or.inr (Or.inr (Or.inl h))), h1, h2, h3⟩
    | isTrue h23 =>
    cases decEq (Zi.phi m24) 0 with
    | isFalse h => exact ⟨m12, m13, m14, m23, m24, m34, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))), h1, h2, h3⟩
    | isTrue h24 =>
    cases decEq (Zi.phi m34) 0 with
    | isFalse h => exact ⟨m12, m13, m14, m23, m24, m34, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))), h1, h2, h3⟩
    | isTrue h34 =>
      let d12 := Zi.divP5 m12; let d13 := Zi.divP5 m13; let d14 := Zi.divP5 m14
      let d23 := Zi.divP5 m23; let d24 := Zi.divP5 m24; let d34 := Zi.divP5 m34
      have e12 := Zi.mul_p5_of_phi_zero m12 h12; have e13 := Zi.mul_p5_of_phi_zero m13 h13
      have e14 := Zi.mul_p5_of_phi_zero m14 h14; have e23 := Zi.mul_p5_of_phi_zero m23 h23
      have e24 := Zi.mul_p5_of_phi_zero m24 h24; have e34 := Zi.mul_p5_of_phi_zero m34 h34
      have l12 := norm_divP5_le m12 h12; have l13 := norm_divP5_le m13 h13
      have l14 := norm_divP5_le m14 h14; have l23 := norm_divP5_le m23 h23
      have l24 := norm_divP5_le m24 h24; have l34 := norm_divP5_le m34 h34
      have hlt : Zi.norm d12 + Zi.norm d13 + Zi.norm d14 + Zi.norm d23 + Zi.norm d24 + Zi.norm d34 ≤ K := by
        dsimp only [d12, d13, d14, d23, d24, d34]
        rcases hne with h | h | h | h | h | h
        · have := Zi.norm_divP5_lt m12 h12 h; omega
        · have := Zi.norm_divP5_lt m13 h13 h; omega
        · have := Zi.norm_divP5_lt m14 h14 h; omega
        · have := Zi.norm_divP5_lt m23 h23 h; omega
        · have := Zi.norm_divP5_lt m24 h24 h; omega
        · have := Zi.norm_divP5_lt m34 h34 h; omega
      have hne' : d12 ≠ 0 ∨ d13 ≠ 0 ∨ d14 ≠ 0 ∨ d23 ≠ 0 ∨ d24 ≠ 0 ∨ d34 ≠ 0 := by
        dsimp only [d12, d13, d14, d23, d24, d34]
        rcases hne with h | h | h | h | h | h
        · exact Or.inl (fun hz => h (by rw [← e12, hz, Zi.mul_zero]))
        · exact Or.inr (Or.inl (fun hz => h (by rw [← e13, hz, Zi.mul_zero])))
        · exact Or.inr (Or.inr (Or.inl (fun hz => h (by rw [← e14, hz, Zi.mul_zero]))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (fun hz => h (by rw [← e23, hz, Zi.mul_zero])))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fun hz => h (by rw [← e24, hz, Zi.mul_zero]))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (fun hz => h (by rw [← e34, hz, Zi.mul_zero]))))))
      refine ih d12 d13 d14 d23 d24 d34 hlt hne' ?_ ?_ ?_
      · intro x; apply Zi.mul_left_cancel zi_p5_ne_zero
        rw [Zi.mul_zero, Zi.mul_add, Zi.mul_add, ← Zi.mul_assoc, ← Zi.mul_assoc, ← Zi.mul_assoc,
            e14, e24, e34]; exact h1 x
      · intro x; apply Zi.mul_left_cancel zi_p5_ne_zero
        rw [Zi.mul_zero, Zi.mul_sub, Zi.mul_add, ← Zi.mul_assoc, ← Zi.mul_assoc, ← Zi.mul_assoc,
            e13, e23, e34]; exact h2 x
      · intro x; apply Zi.mul_left_cancel zi_p5_ne_zero
        rw [Zi.mul_zero, Zi.mul_sub, Zi.mul_sub, ← Zi.mul_assoc, ← Zi.mul_assoc, ← Zi.mul_assoc,
            e12, e23, e24]; exact h3 x

private theorem zi_re_add' (a b : Zi) : (a + b).re = a.re + b.re := rfl
private theorem zi_im_add' (a b : Zi) : (a + b).im = a.im + b.im := rfl
private theorem zi_re_sub' (a b : Zi) : (a - b).re = a.re - b.re := rfl
private theorem zi_im_sub' (a b : Zi) : (a - b).im = a.im - b.im := rfl
private theorem zi_re_neg' (a : Zi) : (-a).re = -a.re := rfl
private theorem zi_im_neg' (a : Zi) : (-a).im = -a.im := rfl
private theorem zi_mk_eq' {a b : Zi} (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by
  cases a; cases b; dsimp at hr hi; subst hr; subst hi; rfl

private theorem zi_lin_add4 (x1 x2 x3 x4 y1 y2 y3 y4 : Zi) :
    (x1 + x2 + x3 + x4) - (y1 + y2 + y3 + y4) = (x1 - y1) + (x2 - y2) + (x3 - y3) + (x4 - y4) :=
  zi_mk_eq' (by simp only [zi_re_add', zi_re_sub']; omega) (by simp only [zi_im_add', zi_im_sub']; omega)

private theorem zi_pair_sub (a b p q x : Zi) : b * (a * x) - a * (b * x) = 0 ∧
    q * (p * x) - p * (q * x) = 0 := by
  constructor
  · rw [← Zi.mul_assoc, ← Zi.mul_assoc, Zi.mul_comm b a, Zi.sub_self]
  · rw [← Zi.mul_assoc, ← Zi.mul_assoc, Zi.mul_comm q p, Zi.sub_self]

private theorem zi_minor_term (a b c d x : Zi) :
    d * (a * x) - c * (b * x) = (a * d - b * c) * x := by
  rw [← Zi.mul_assoc, ← Zi.mul_assoc, Zi.mul_comm d a, Zi.mul_comm c b, ← Zi.sub_mul]

private theorem zi_minor_term_neg (a b c d x : Zi) :
    d * (a * x) - c * (b * x) = -((c * b - d * a) * x) := by
  rw [zi_minor_term, ← Zi.neg_mul]
  have h : a * d - b * c = -(c * b - d * a) := by
    rw [Zi.mul_comm c b, Zi.mul_comm d a]
    exact zi_mk_eq' (by simp only [zi_re_sub', zi_re_neg']; omega) (by simp only [zi_im_sub', zi_im_neg']; omega)
  rw [h]

private theorem plucker_all (a1 a2 a3 a4 b1 b2 b3 b4 x1 x2 x3 x4 : Zi)
    (hA : a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4 = 0)
    (hB : b1 * x1 + b2 * x2 + b3 * x3 + b4 * x4 = 0) :
    (a1 * b4 - b1 * a4) * x1 + (a2 * b4 - b2 * a4) * x2 + (a3 * b4 - b3 * a4) * x3 = 0 ∧
    (a1 * b3 - b1 * a3) * x1 + (a2 * b3 - b2 * a3) * x2 - (a3 * b4 - b3 * a4) * x4 = 0 ∧
    (a1 * b2 - b1 * a2) * x1 - (a2 * b3 - b2 * a3) * x3 - (a2 * b4 - b2 * a4) * x4 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hc : b4 * (a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4) -
              a4 * (b1 * x1 + b2 * x2 + b3 * x3 + b4 * x4) = 0 := by
      rw [hA, hB, Zi.mul_zero, Zi.mul_zero, Zi.sub_self]
    rw [Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add, zi_lin_add4,
        zi_minor_term, zi_minor_term, zi_minor_term, (zi_pair_sub a4 b4 a4 b4 x4).1, Zi.add_zero] at hc
    exact hc
  · have hc : b3 * (a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4) -
              a3 * (b1 * x1 + b2 * x2 + b3 * x3 + b4 * x4) = 0 := by
      rw [hA, hB, Zi.mul_zero, Zi.mul_zero, Zi.sub_self]
    rw [Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add, zi_lin_add4,
        zi_minor_term, zi_minor_term, (zi_pair_sub a3 b3 a3 b3 x3).1, Zi.add_zero,
        zi_minor_term_neg, ← Zi.sub_eq_add_neg] at hc
    exact hc
  · have hc : b2 * (a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4) -
              a2 * (b1 * x1 + b2 * x2 + b3 * x3 + b4 * x4) = 0 := by
      rw [hA, hB, Zi.mul_zero, Zi.mul_zero, Zi.sub_self]
    rw [Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add, zi_lin_add4,
        zi_minor_term, (zi_pair_sub a2 b2 a2 b2 x2).1, Zi.add_zero,
        zi_minor_term_neg, zi_minor_term_neg, ← Zi.sub_eq_add_neg, ← Zi.sub_eq_add_neg] at hc
    exact hc

private theorem not_all_minors_zero {N : Nat} (hN : 2 ≤ N)
    (E O s1 s2 s3 s4 : Fin N → Zi)
    (hE0 : E ⟨0, by omega⟩ = 1) (hO0 : O ⟨0, by omega⟩ = 0)
    (hE1 : E ⟨1, by omega⟩ = 0) (hO1 : O ⟨1, by omega⟩ = 1)
    (D A1 A2 A3 A4 B1 B2 B3 B4 : Zi) (hD : D ≠ 0)
    (hA : ∀ x, A1 * s1 x + A2 * s2 x + A3 * s3 x + A4 * s4 x = D * E x)
    (hB : ∀ x, B1 * s1 x + B2 * s2 x + B3 * s3 x + B4 * s4 x = D * O x) :
    (A1 * B2 - B1 * A2 ≠ 0) ∨ (A1 * B3 - B1 * A3 ≠ 0) ∨ (A1 * B4 - B1 * A4 ≠ 0) ∨
    (A2 * B3 - B2 * A3 ≠ 0) ∨ (A2 * B4 - B2 * A4 ≠ 0) ∨ (A3 * B4 - B3 * A4 ≠ 0) := by
  have sub_zero_eq : ∀ u v : Zi, u - v = 0 → u = v := by
    intro u v h
    have hr : (u - v).re = 0 := congrArg Zi.re h
    have hi : (u - v).im = 0 := congrArg Zi.im h
    rw [zi_re_sub'] at hr; rw [zi_im_sub'] at hi
    exact zi_mk_eq' (by omega) (by omega)
  have contra_from_piv : ∀ (Ar Br : Zi), Ar ≠ 0 →
      Ar * B1 = Br * A1 → Ar * B2 = Br * A2 → Ar * B3 = Br * A3 → Ar * B4 = Br * A4 → False := by
    intro Ar Br hAr e1 e2 e3 e4
    have hEO : ∀ x : Fin N, Ar * (D * O x) = Br * (D * E x) := fun x => by
      rw [← hB x, ← hA x, Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add,
          ← Zi.mul_assoc, ← Zi.mul_assoc, ← Zi.mul_assoc, ← Zi.mul_assoc,
          ← Zi.mul_assoc, ← Zi.mul_assoc, ← Zi.mul_assoc, ← Zi.mul_assoc,
          e1, e2, e3, e4]
    have h0 := hEO ⟨0, by omega⟩
    rw [hO0, hE0, Zi.mul_zero, Zi.mul_zero, Zi.mul_one] at h0
    have hBr : Br = 0 := by
      rcases Zi.mul_eq_zero_iff Br D h0.symm with h | h
      · exact h
      · exact False.elim (hD h)
    have h1 := hEO ⟨1, by omega⟩
    rw [hO1, hE1, Zi.mul_one, Zi.mul_zero, Zi.mul_zero] at h1
    rcases Zi.mul_eq_zero_iff Ar D h1 with h | h
    · exact hAr h
    · exact hD h
  cases decEq (A1 * B2 - B1 * A2) 0 with | isFalse h => exact Or.inl h | isTrue h12 =>
  cases decEq (A1 * B3 - B1 * A3) 0 with | isFalse h => exact Or.inr (Or.inl h) | isTrue h13 =>
  cases decEq (A1 * B4 - B1 * A4) 0 with | isFalse h => exact Or.inr (Or.inr (Or.inl h)) | isTrue h14 =>
  cases decEq (A2 * B3 - B2 * A3) 0 with | isFalse h => exact Or.inr (Or.inr (Or.inr (Or.inl h))) | isTrue h23 =>
  cases decEq (A2 * B4 - B2 * A4) 0 with | isFalse h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))) | isTrue h24 =>
  cases decEq (A3 * B4 - B3 * A4) 0 with | isFalse h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))) | isTrue h34 =>
  have e12 := sub_zero_eq _ _ h12; have e13 := sub_zero_eq _ _ h13; have e14 := sub_zero_eq _ _ h14
  have e23 := sub_zero_eq _ _ h23; have e24 := sub_zero_eq _ _ h24; have e34 := sub_zero_eq _ _ h34
  cases decEq A1 0 with
  | isFalse hA1 => exact False.elim (contra_from_piv A1 B1 hA1 (Zi.mul_comm A1 B1) e12 e13 e14)
  | isTrue hA1 =>
  cases decEq A2 0 with
  | isFalse hA2 => exact False.elim (contra_from_piv A2 B2 hA2 (by rw [hA1, Zi.mul_zero, Zi.mul_comm A2 B1]; rw [hA1, Zi.zero_mul] at e12; exact e12.symm) (Zi.mul_comm A2 B2) e23 e24)
  | isTrue hA2 =>
  cases decEq A3 0 with
  | isFalse hA3 => exact False.elim (contra_from_piv A3 B3 hA3 (by rw [hA1, Zi.mul_zero, Zi.mul_comm A3 B1]; rw [hA1, Zi.zero_mul] at e13; exact e13.symm) (by rw [hA2, Zi.mul_zero, Zi.mul_comm A3 B2]; rw [hA2, Zi.zero_mul] at e23; exact e23.symm) (Zi.mul_comm A3 B3) e34)
  | isTrue hA3 =>
  cases decEq A4 0 with
  | isFalse hA4 => exact False.elim (contra_from_piv A4 B4 hA4 (by rw [hA1, Zi.mul_zero, Zi.mul_comm A4 B1]; rw [hA1, Zi.zero_mul] at e14; exact e14.symm) (by rw [hA2, Zi.mul_zero, Zi.mul_comm A4 B2]; rw [hA2, Zi.zero_mul] at e24; exact e24.symm) (by rw [hA3, Zi.mul_zero, Zi.mul_comm A4 B3]; rw [hA3, Zi.zero_mul] at e34; exact e34.symm) (Zi.mul_comm A4 B4))
  | isTrue hA4 =>
    have h0 := hA ⟨0, by omega⟩
    rw [hA1, hA2, hA3, hA4, Zi.zero_mul, Zi.zero_mul, Zi.zero_mul, Zi.zero_mul,
        Zi.add_zero, Zi.add_zero, Zi.add_zero, hE0, Zi.mul_one] at h0
    exact False.elim (hD h0.symm)

def invFin5 (x : Fin 5) : Fin 5 :=
  match x.val with | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | _ => 0

private theorem f5_mul_inv (x : Fin 5) (hx : x ≠ 0) : x * invFin5 x = 1 := by
  revert hx; revert x; decide
private theorem f5_mul_ne_zero (a b : Fin 5) (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  revert ha hb; revert a b; decide
private theorem f5_mul_sub (a b c : Fin 5) : a * (b - c) = a * b - a * c := by revert a b c; decide
private theorem f5_mul_add (a b c : Fin 5) : a * (b + c) = a * b + a * c := by revert a b c; decide
private theorem f5_add_mul (a b c : Fin 5) : (a + b) * c = a * c + b * c := by revert a b c; decide
private theorem f5_mul_assoc (a b c : Fin 5) : (a * b) * c = a * (b * c) := by revert a b c; decide
private theorem f5_mul_comm (a b : Fin 5) : a * b = b * a := by revert a b; decide
private theorem f5_sub_eq (a b c d : Fin 5) : (a - b) + (c - d) = (a + c) - (b + d) := by
  have h1 : ∀ x y : Fin 5, x - y = x + (-y) := by decide
  have h2 : ∀ x y : Fin 5, -(x + y) = (-x) + (-y) := by decide
  have h3 : ∀ x y z : Fin 5, (x + y) + z = x + (y + z) := by decide
  have h4 : ∀ x y : Fin 5, x + y = y + x := by decide
  rw [h1, h1, h1, h2, h3, ← h3 (-b) c (-d), h4 (-b) c, h3 c (-b) (-d), ← h3 a c]
private theorem f5_elim_piv (m1 m2 m3 q1 q2 q3 q1p q2p q3p : Fin 5)
    (hp1 : q1p ≠ 0)
    (hx : m1 * q1 + m2 * q2 + m3 * q3 = 0)
    (hp : m1 * q1p + m2 * q2p + m3 * q3p = 0) :
    m2 * (q2 - q2p * invFin5 q1p * q1) + m3 * (q3 - q3p * invFin5 q1p * q1) = 0 := by
  let k := invFin5 q1p * q1
  have hk : q1p * k = q1 := by
    dsimp only [k]; rw [← f5_mul_assoc, f5_mul_inv q1p hp1]
    generalize q1 = t; revert t; decide
  have h1 : m2 * (q2 - q2p * k) + m3 * (q3 - q3p * k) =
      (m2 * q2 + m3 * q3) - (m2 * q2p + m3 * q3p) * k := by
    rw [f5_mul_sub, f5_mul_sub, f5_sub_eq, f5_add_mul, f5_mul_assoc, f5_mul_assoc]
  have h2 : (m1 * q1p + m2 * q2p + m3 * q3p) * k = 0 := by rw [hp]; generalize k = t; revert t; decide
  rw [f5_add_mul, f5_add_mul, f5_mul_assoc m1 q1p k, hk] at h2
  have h3 : ∀ a b c : Fin 5, a + b = 0 → a + c = 0 → b - c = 0 := by decide
  have hadd_assoc : ∀ a b c : Fin 5, a + b + c = a + (b + c) := by decide
  have hx' : m1 * q1 + (m2 * q2 + m3 * q3) = 0 := by rwa [← hadd_assoc]
  have h2' : m1 * q1 + ((m2 * q2p + m3 * q3p) * k) = 0 := by rw [f5_add_mul, ← hadd_assoc]; exact h2
  rw [f5_mul_assoc q2p (invFin5 q1p) q1, f5_mul_assoc q3p (invFin5 q1p) q1]
  change m2 * (q2 - q2p * k) + m3 * (q3 - q3p * k) = 0
  rw [h1]; exact h3 _ _ _ hx' h2'

private theorem f5_line_of_rel (a b : Fin 5) (ha : a ≠ 0) (u v : Fin N → Fin 5)
    (hrel : ∀ x, a * u x + b * v x = 0)
    (hu : ∃ x, u x ≠ 0) (_hv : ∃ x, v x ≠ 0) :
    ∃ α : Fin 5, α ≠ 0 ∧ ∀ x, u x = α * v x := by
  have hα : ∀ x, u x = (-(b * invFin5 a)) * v x := fun x => by
    have hr := congrArg (fun t => invFin5 a * t) (hrel x)
    have h0 : invFin5 a * (0 : Fin 5) = 0 := by generalize invFin5 a = t; revert t; decide
    have h1 : ∀ z : Fin 5, (1 : Fin 5) * z = z := by decide
    have h2 : ∀ p q : Fin 5, p + q = 0 → p = -q := by decide
    have h3 : ∀ p q : Fin 5, -(p * q) = (-p) * q := by decide
    rw [f5_mul_add, ← f5_mul_assoc, f5_mul_comm (invFin5 a) a, f5_mul_inv a ha, h1,
        ← f5_mul_assoc, f5_mul_comm (invFin5 a) b, h0] at hr
    rw [h2 _ _ hr, h3]
  have hne : -(b * invFin5 a) ≠ 0 := by
    intro hz
    obtain ⟨x, hux⟩ := hu
    have := hα x; rw [hz] at this
    have h0m : ∀ t : Fin 5, (0 : Fin 5) * t = 0 := by decide
    rw [h0m (v x)] at this; exact hux this
  exact ⟨-(b * invFin5 a), hne, hα⟩

/-- GENERIC `N`-DIMENSIONAL 4-TERM PLÜCKER THEOREM OVER `F_5`:
    Given ANY 4-term `Z[i]` split of `(E, O)` (`D ≠ 0`) and a `Z[i]`-linear quotient map `q`
    killing `E` and `O`, if `phi(q s1 piv) ≠ 0`, then modulo `phi(q s1)` either one of
    `qbar s2, qbar s3, qbar s4` is zero OR all three lie on the EXACT SAME 1D line in `F_5^N`! -/
theorem zi_split4_to_f5_plane {N : Nat} (hN : 2 ≤ N)
    (E O s1 s2 s3 s4 : Fin N → Zi)
    (hE0 : E ⟨0, by omega⟩ = 1) (hO0 : O ⟨0, by omega⟩ = 0)
    (hE1 : E ⟨1, by omega⟩ = 0) (hO1 : O ⟨1, by omega⟩ = 1)
    (q : (Fin N → Zi) → (Fin N → Zi))
    (hqA : ∀ A1 A2 A3 A4 D : Zi,
      (∀ x, A1 * s1 x + A2 * s2 x + A3 * s3 x + A4 * s4 x = D * E x) →
      ∀ x, A1 * q s1 x + A2 * q s2 x + A3 * q s3 x + A4 * q s4 x = 0)
    (hqB : ∀ B1 B2 B3 B4 D : Zi,
      (∀ x, B1 * s1 x + B2 * s2 x + B3 * s3 x + B4 * s4 x = D * O x) →
      ∀ x, B1 * q s1 x + B2 * q s2 x + B3 * q s3 x + B4 * q s4 x = 0)
    (D A1 A2 A3 A4 B1 B2 B3 B4 : Zi) (hD : D ≠ 0)
    (hA : ∀ x, A1 * s1 x + A2 * s2 x + A3 * s3 x + A4 * s4 x = D * E x)
    (hB : ∀ x, B1 * s1 x + B2 * s2 x + B3 * s3 x + B4 * s4 x = D * O x)
    (piv : Fin N) (hpiv : Zi.phi (q s1 piv) ≠ 0) :
    let qbar := fun (v : Fin N → Zi) (x : Fin N) =>
      Zi.phi (q v x) - Zi.phi (q v piv) * invFin5 (Zi.phi (q s1 piv)) * Zi.phi (q s1 x)
    (∀ x, qbar s2 x = 0) ∨ (∀ x, qbar s3 x = 0) ∨ (∀ x, qbar s4 x = 0) ∨
    ∃ α β : Fin 5, α ≠ 0 ∧ β ≠ 0 ∧
      (∀ x, qbar s3 x = α * qbar s2 x) ∧ (∀ x, qbar s4 x = β * qbar s2 x) := by
  intro qbar
  have hq1 := hqA A1 A2 A3 A4 D hA
  have hq2 := hqB B1 B2 B3 B4 D hB
  have hnz := not_all_minors_zero hN E O s1 s2 s3 s4 hE0 hO0 hE1 hO1 D A1 A2 A3 A4 B1 B2 B3 B4 hD hA hB
  have hpl : ∀ x,
      (A1 * B4 - B1 * A4) * q s1 x + (A2 * B4 - B2 * A4) * q s2 x + (A3 * B4 - B3 * A4) * q s3 x = 0 ∧
      (A1 * B3 - B1 * A3) * q s1 x + (A2 * B3 - B2 * A3) * q s2 x - (A3 * B4 - B3 * A4) * q s4 x = 0 ∧
      (A1 * B2 - B1 * A2) * q s1 x - (A2 * B3 - B2 * A3) * q s3 x - (A2 * B4 - B2 * A4) * q s4 x = 0 :=
    fun x => plucker_all A1 A2 A3 A4 B1 B2 B3 B4 (q s1 x) (q s2 x) (q s3 x) (q s4 x) (hq1 x) (hq2 x)
  obtain ⟨n12, n13, n14, n23, n24, n34, hphi, r1, r2, r3⟩ :=
    primeDescent6 (q s1) (q s2) (q s3) (q s4) _
      (A1 * B2 - B1 * A2) (A1 * B3 - B1 * A3) (A1 * B4 - B1 * A4)
      (A2 * B3 - B2 * A3) (A2 * B4 - B2 * A4) (A3 * B4 - B3 * A4)
      (Nat.le_refl _) hnz (fun x => (hpl x).1) (fun x => (hpl x).2.1) (fun x => (hpl x).2.2)
  -- Check if any of qbar s2, qbar s3, qbar s4 is identically zero (constructively over finite Fin N!):
  have find_nz5 : ∀ f : Fin N → Fin 5, (∃ x, f x ≠ 0) ∨ (∀ x, f x = 0) := by
    intro f
    suffices h : ∀ m (hm : m ≤ N), (∃ x : Fin N, x.val < m ∧ f x ≠ 0) ∨ (∀ x : Fin N, x.val < m → f x = 0) by
      rcases h N (Nat.le_refl N) with ⟨x, _, hx⟩ | hall
      · exact Or.inl ⟨x, hx⟩
      · exact Or.inr (fun x => hall x x.isLt)
    intro m; induction m with
    | zero => intro _; exact Or.inr (fun x hx => False.elim (Nat.not_lt_zero x.val hx))
    | succ k ih =>
      intro hk; let pk : Fin N := ⟨k, hk⟩
      cases decEq (f pk) 0 with
      | isFalse h => exact Or.inl ⟨pk, Nat.lt_succ_self k, h⟩
      | isTrue hz =>
        rcases ih (Nat.le_of_lt hk) with ⟨x, hlt, hx⟩ | hall
        · exact Or.inl ⟨x, Nat.lt_succ_of_lt hlt, hx⟩
        · refine Or.inr (fun x hx => ?_)
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
          | inl hlt => exact hall x hlt
          | inr heq => have hpx : x = pk := Fin.ext heq; rw [hpx]; exact hz
  rcases find_nz5 (qbar s2) with h2nz | h2z
  · rcases find_nz5 (qbar s3) with h3nz | h3z
    · rcases find_nz5 (qbar s4) with h4nz | h4z
      · right; right; right
        -- Reduce r1, r2, r3 mod p5:
        have f1 : ∀ x, Zi.phi n14 * Zi.phi (q s1 x) + Zi.phi n24 * Zi.phi (q s2 x) + Zi.phi n34 * Zi.phi (q s3 x) = 0 := by
          intro x; have := congrArg Zi.phi (r1 x)
          rwa [Zi.phi_add, Zi.phi_add, Zi.phi_mul, Zi.phi_mul, Zi.phi_mul, Zi.phi_zero] at this
        have f2 : ∀ x, Zi.phi n13 * Zi.phi (q s1 x) + Zi.phi n23 * Zi.phi (q s2 x) + (-Zi.phi n34) * Zi.phi (q s4 x) = 0 := by
          intro x; have := congrArg Zi.phi (r2 x)
          rw [Zi.phi_sub, Zi.phi_add, Zi.phi_mul, Zi.phi_mul, Zi.phi_mul, Zi.phi_zero] at this
          have hnm : ∀ u v : Fin 5, (-u) * v = -(u * v) := by decide
          have hsb : ∀ a b : Fin 5, a - b = a + (-b) := by decide
          rw [hnm, ← hsb]; exact this
        have f3 : ∀ x, Zi.phi n12 * Zi.phi (q s1 x) + (-Zi.phi n23) * Zi.phi (q s3 x) + (-Zi.phi n24) * Zi.phi (q s4 x) = 0 := by
          intro x; have := congrArg Zi.phi (r3 x)
          rw [Zi.phi_sub, Zi.phi_sub, Zi.phi_mul, Zi.phi_mul, Zi.phi_mul, Zi.phi_zero] at this
          have hnm : ∀ u v : Fin 5, (-u) * v = -(u * v) := by decide
          have hsb : ∀ a b : Fin 5, a - b = a + (-b) := by decide
          rw [hnm, hnm, ← hsb, ← hsb]; exact this
        have qb1 : ∀ x, Zi.phi n24 * qbar s2 x + Zi.phi n34 * qbar s3 x = 0 :=
          fun x => f5_elim_piv _ _ _ _ _ _ _ _ _ hpiv (f1 x) (f1 piv)
        have qb2 : ∀ x, Zi.phi n23 * qbar s2 x + (-Zi.phi n34) * qbar s4 x = 0 :=
          fun x => f5_elim_piv _ _ _ _ _ _ _ _ _ hpiv (f2 x) (f2 piv)
        have qb3 : ∀ x, (-Zi.phi n23) * qbar s3 x + (-Zi.phi n24) * qbar s4 x = 0 :=
          fun x => f5_elim_piv _ _ _ _ _ _ _ _ _ hpiv (f3 x) (f3 piv)
        have hneg_ne : ∀ z : Fin 5, z ≠ 0 → -z ≠ 0 := by decide
        have hinv_ne : ∀ z : Fin 5, z ≠ 0 → invFin5 z ≠ 0 := by decide
        have hinv_mul : ∀ a b : Fin 5, a ≠ 0 → b = invFin5 a * (a * b) := by decide
        have hinv_mul2 : ∀ a b c : Fin 5, a ≠ 0 → b * c = b * invFin5 a * (a * c) := by decide
        have hadd_flip : ∀ p q : Fin 5, p + q = 0 → q + p = 0 := by decide
        have hmul_flip : ∀ (a b : Fin 5) (u v : Fin N → Fin 5), (∀ x, a * u x + b * v x = 0) → (∀ x, b * v x + a * u x = 0) :=
          fun a b u v h x => hadd_flip _ _ (h x)
        have htrans : ∀ (α β : Fin 5) (u v w : Fin N → Fin 5), α ≠ 0 → β ≠ 0 →
            (∀ x, u x = α * w x) → (∀ x, v x = β * w x) →
            ∃ γ : Fin 5, γ ≠ 0 ∧ ∀ x, v x = γ * u x := by
          intro α β u v w hα hβ hu hv
          refine ⟨β * invFin5 α, f5_mul_ne_zero β (invFin5 α) hβ (hinv_ne α hα), fun x => ?_⟩
          rw [hu x, hv x]; exact hinv_mul2 α β (w x) hα
        -- Case split on whether n23, n24, or n34 has nonzero phi:
        cases decEq (Zi.phi n23) 0 with
        | isFalse hn23 =>
          obtain ⟨γ2, hγ2, h24⟩ := f5_line_of_rel (Zi.phi n23) (-Zi.phi n34) hn23 (qbar s2) (qbar s4) qb2 h2nz h4nz
          obtain ⟨γ3, hγ3, h34⟩ := f5_line_of_rel (-Zi.phi n23) (-Zi.phi n24) (hneg_ne _ hn23) (qbar s3) (qbar s4) qb3 h3nz h4nz
          obtain ⟨α, hα, h32⟩ := htrans γ2 γ3 (qbar s2) (qbar s3) (qbar s4) hγ2 hγ3 h24 h34
          refine ⟨α, invFin5 γ2, hα, hinv_ne γ2 hγ2, h32, fun x => ?_⟩
          rw [h24 x]; exact hinv_mul γ2 (qbar s4 x) hγ2
        | isTrue hn23 =>
        cases decEq (Zi.phi n24) 0 with
        | isFalse hn24 =>
          obtain ⟨γ2, hγ2, h23⟩ := f5_line_of_rel (Zi.phi n24) (Zi.phi n34) hn24 (qbar s2) (qbar s3) qb1 h2nz h3nz
          obtain ⟨γ4, hγ4, h43⟩ := f5_line_of_rel (-Zi.phi n24) (-Zi.phi n23) (hneg_ne _ hn24) (qbar s4) (qbar s3) (hmul_flip _ _ _ _ qb3) h4nz h3nz
          obtain ⟨β, hβ, h42⟩ := htrans γ2 γ4 (qbar s2) (qbar s4) (qbar s3) hγ2 hγ4 h23 h43
          refine ⟨invFin5 γ2, β, hinv_ne γ2 hγ2, hβ, fun x => ?_, h42⟩
          rw [h23 x]; exact hinv_mul γ2 (qbar s3 x) hγ2
        | isTrue hn24 =>
        cases decEq (Zi.phi n34) 0 with
        | isFalse hn34 =>
          obtain ⟨α, hα, h32⟩ := f5_line_of_rel (Zi.phi n34) (Zi.phi n24) hn34 (qbar s3) (qbar s2) (hmul_flip _ _ _ _ qb1) h3nz h2nz
          obtain ⟨β, hβ, h42⟩ := f5_line_of_rel (-Zi.phi n34) (Zi.phi n23) (hneg_ne _ hn34) (qbar s4) (qbar s2) (hmul_flip _ _ _ _ qb2) h4nz h2nz
          exact ⟨α, β, hα, hβ, h32, h42⟩
        | isTrue hn34 =>
          have hcontra : ∀ c : Fin 5, c ≠ 0 → c * Zi.phi (q s1 piv) = 0 → False := by
            intro c hc h0; exact f5_mul_ne_zero c (Zi.phi (q s1 piv)) hc hpiv h0
          have hz1 : ∀ a b c : Fin 5, a + -0 * b + -0 * c = 0 → a = 0 := by decide
          have hz2 : ∀ a b c : Fin 5, a + 0 * b + -0 * c = 0 → a = 0 := by decide
          have hz3 : ∀ a b c : Fin 5, a + 0 * b + 0 * c = 0 → a = 0 := by decide
          rcases hphi with hn12 | hn13 | hn14 | h | h | h
          · have h0 := f3 piv; rw [hn23, hn24] at h0
            exact False.elim (hcontra _ hn12 (hz1 _ _ _ h0))
          · have h0 := f2 piv; rw [hn23, hn34] at h0
            exact False.elim (hcontra _ hn13 (hz2 _ _ _ h0))
          · have h0 := f1 piv; rw [hn24, hn34] at h0
            exact False.elim (hcontra _ hn14 (hz3 _ _ _ h0))
          · exact False.elim (h hn23)
          · exact False.elim (h hn24)
          · exact False.elim (h hn34)
      · exact Or.inr (Or.inr (Or.inl h4z))
    · exact Or.inr (Or.inl h3z)
  · exact Or.inl h2z

-- ============================================================================
-- 3. SWAR NIBBLE SOUNDNESS (`mod5Fast`, `scaleRawFast`, `toQ14Fast`, `projKey`)

end Wirkung.StabilizerRankT5.Peel
