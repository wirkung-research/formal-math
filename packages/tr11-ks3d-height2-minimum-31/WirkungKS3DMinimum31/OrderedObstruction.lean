-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import Init

namespace Wirkung.KS3DMinimum31.TenRayOrdered
open Std Lean.Grind
variable {R : Type} [CommRing R]
abbrev V (R : Type) := R × R × R
def cross (x y : V R) : V R :=
  (x.2.1*y.2.2-x.2.2*y.2.1,x.2.2*y.1-x.1*y.2.2,x.1*y.2.1-x.2.1*y.1)
def dot (x y : V R) := x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2
def residual (b s v : R) :=
  let x : V R := (1,b,0)
  let y : V R := (0,s,1)
  let z : V R := (1,0,v)
  dot (cross x (cross x y)) (cross z (cross y z))
theorem squares (b s v : R) :
    -(residual b s v) + -(residual b s v) =
    (b+s*v)*(b+s*v) + (s*v)*(s*v) + b*b + s*s + s*s + 1 + 1 := by
  simp only [residual, dot, cross, Ring.sub_eq_add_neg, Semiring.zero_mul, Semiring.mul_zero,
    Semiring.one_mul, Semiring.mul_one, AddCommGroup.neg_zero, AddCommMonoid.zero_add, Semiring.add_zero,
    Semiring.left_distrib, Semiring.right_distrib, Ring.neg_mul, Ring.mul_neg,
    AddCommGroup.neg_add, AddCommGroup.neg_neg, Semiring.mul_assoc]
  have ma := Semiring.mul_assoc (α := R)
  have mc := CommSemiring.mul_comm (α := R)
  have aa := Semiring.add_assoc (α := R)
  have ac := Semiring.add_comm (α := R)
  have ml (x y z : R) : x * (y * z) = y * (x * z) := by rw [← ma, mc x y, ma]
  have al (x y z : R) : x + (y + z) = y + (x + z) := by rw [← aa, ac x y, aa]
  simp only [mc, ml, aa, ac, al]
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
private theorem nonnegativeSquare (x : R) (split : x = 0 ∨ x ≠ 0) : 0 ≤ x*x := by
  rcases split with z | z
  · subst x; rw [Semiring.zero_mul]; exact Std.le_refl _
  rcases (Std.le_total : (0:R) ≤ x ∨ x ≤ 0) with pos | neg
  · have h : 0 < x := Std.lt_iff_le_and_not_ge.mpr ⟨pos, fun h => z (Std.le_antisymm h pos)⟩
    exact Std.le_of_lt (OrderedRing.mul_pos h h)
  · have h : x < 0 := Std.lt_iff_le_and_not_ge.mpr ⟨neg, fun h => z (Std.le_antisymm neg h)⟩
    have hn := OrderedAdd.neg_pos_iff.mpr h
    have sq := Std.le_of_lt (OrderedRing.mul_pos hn hn)
    simpa only [Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg] using sq
omit [LawfulOrderLT R] in
private theorem plus {x y : R} (a : 0 ≤ x) (b : 0 ≤ y) : 0 ≤ x+y := by
  simpa only [Semiring.add_zero] using OrderedAdd.add_le_add a b
/-- Constructive case distinction when the conclusion is False. -/
private theorem consider (p : Prop) (h : (p ∨ ¬p) → False) : False :=
  h (.inr (fun hp => h (.inl hp)))

theorem noNormalizedResidualZero (b s v : R) : residual b s v ≠ 0 := by
  intro zero
  have h := squares b s v
  rw [zero, AddCommGroup.neg_zero, Semiring.add_zero] at h
  apply consider (b+s*v = 0); intro hbsv
  apply consider (s*v = 0); intro hsv
  apply consider (b = 0); intro hb
  apply consider (s = 0); intro hs
  have n := plus (plus (plus (plus (plus (nonnegativeSquare (b+s*v) hbsv)
    (nonnegativeSquare (s*v) hsv)) (nonnegativeSquare b hb)) (nonnegativeSquare s hs))
    (nonnegativeSquare s hs)) (Std.le_of_lt (OrderedRing.zero_lt_one (R:=R)))
  have final := OrderedAdd.add_le_left n 1
  rw [AddCommMonoid.zero_add, ← h] at final
  exact (Std.lt_iff_le_and_not_ge.mp (OrderedRing.zero_lt_one (R:=R))).2 final
end Wirkung.KS3DMinimum31.TenRayOrdered
