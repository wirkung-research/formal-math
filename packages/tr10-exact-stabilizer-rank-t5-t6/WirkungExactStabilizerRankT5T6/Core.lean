/-
  Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
  Pure Lean 4.36.0 Core (import Init only, zero Mathlib, zero Classical.choice):
    - Gaussian integers Z[i], ring homomorphism φ : Z[i] → F_65537 (i ↦ 256),
      and elementary Leibniz-norm no-bad-reduction bound (|re| + |im| ≤ 120 ⇒ φ z = 0 → z = 0).
    - Universal commutative ring R with Cyclo8Ring R (ι : Z[i] → R, ζ_8 ∈ R,
      {1, ζ_8} linearly independent over Z[i]; instantiated in particular by C and Q(ζ_8)).
    - Universal standard definition IsStabilizerState n v on Fin (2^n) → Z[i]
      (nonempty affine subspace A ⊆ F_2^n + quadratic Z_4 phase Δ²θ ≡ 0 mod 2, Δ³θ ≡ 0 mod 4).
    - Magic state |T⟩^⊗n and explicit 6-term upper-bound witnesses for n = 5, 6.
-/
import Init

namespace Wirkung.ExactStabilizerRankT5T6

/-- Exact Gaussian integers `Z[i]`. -/
structure Zi where
  re : Int
  im : Int
deriving DecidableEq

namespace Zi
def zero : Zi := ⟨0, 0⟩
def one : Zi := ⟨1, 0⟩
def I : Zi := ⟨0, 1⟩
def add (a b : Zi) : Zi := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : Zi) : Zi := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : Zi) : Zi := ⟨-a.re, -a.im⟩
def mul (a b : Zi) : Zi := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : Zi) : Zi := ⟨a.re, -a.im⟩

instance : Zero Zi := ⟨zero⟩
instance : One Zi := ⟨one⟩
instance : Add Zi := ⟨add⟩
instance : Sub Zi := ⟨sub⟩
instance : Neg Zi := ⟨neg⟩
instance : Mul Zi := ⟨mul⟩

/-- Unit powers `i^q` for `q : Nat` (`q % 4`). -/
def powI (q : Nat) : Zi :=
  match q % 4 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, -1⟩

/-- L1 magnitude `|re| + |im|` for elementary Leibniz determinant bounds. -/
def l1 (z : Zi) : Nat := z.re.natAbs + z.im.natAbs

/-- Prime modulus `P = 65537 = 256^2 + 1` (Fermat prime `F_4`). -/
abbrev P : Nat := 65537

/-- Ring homomorphism `φ : Z[i] → F_65537` sending `i ↦ 256` (kernel `p = (256 - i)`). -/
def phi (z : Zi) : Nat :=
  ((z.re + 256 * z.im) % (P : Int)).toNat

theorem phi_lt (z : Zi) : phi z < P := by
  unfold phi
  have h1 : 0 ≤ (z.re + 256 * z.im) % (P : Int) := Int.emod_nonneg _ (by decide)
  have h2 : (z.re + 256 * z.im) % (P : Int) < (P : Int) := Int.emod_lt_of_pos _ (by decide)
  omega

theorem phi_eq_iff (a b : Zi) :
    phi a = phi b ↔ (a.re + 256 * a.im) % (P : Int) = (b.re + 256 * b.im) % (P : Int) := by
  unfold phi
  have h1 : 0 ≤ (a.re + 256 * a.im) % (P : Int) := Int.emod_nonneg _ (by decide)
  have h2 : 0 ≤ (b.re + 256 * b.im) % (P : Int) := Int.emod_nonneg _ (by decide)
  constructor <;> intro h <;> omega

theorem add_comm (a b : Zi) : a + b = b + a := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  change (⟨a1 + b1, a2 + b2⟩ : Zi) = ⟨b1 + a1, b2 + a2⟩; congr 1 <;> omega

theorem add_assoc (a b c : Zi) : (a + b) + c = a + (b + c) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  cases c with | mk c1 c2 =>
  change (⟨a1 + b1 + c1, a2 + b2 + c2⟩ : Zi) = ⟨a1 + (b1 + c1), a2 + (b2 + c2)⟩; congr 1 <;> omega

theorem add_zero (a : Zi) : a + 0 = a := by
  cases a with | mk a1 a2 =>
  change (⟨a1 + 0, a2 + 0⟩ : Zi) = ⟨a1, a2⟩; congr 1 <;> omega

theorem zero_add (a : Zi) : 0 + a = a := by
  cases a with | mk a1 a2 =>
  change (⟨0 + a1, 0 + a2⟩ : Zi) = ⟨a1, a2⟩; congr 1 <;> omega

theorem sub_eq_add_neg (a b : Zi) : a - b = a + (-b) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  change (⟨a1 - b1, a2 - b2⟩ : Zi) = ⟨a1 + -b1, a2 + -b2⟩; congr 1 <;> omega

theorem add_neg_cancel (a : Zi) : a + (-a) = 0 := by
  cases a with | mk a1 a2 =>
  change (⟨a1 + -a1, a2 + -a2⟩ : Zi) = ⟨0, 0⟩; congr 1 <;> omega

theorem neg_zero : -(0 : Zi) = 0 := rfl

theorem neg_neg (a : Zi) : -(-a) = a := by
  cases a with | mk a1 a2 =>
  change (⟨-(-a1), -(-a2)⟩ : Zi) = ⟨a1, a2⟩; congr 1 <;> omega

theorem neg_add (a b : Zi) : -(a + b) = (-a) + (-b) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  change (⟨-(a1 + b1), -(a2 + b2)⟩ : Zi) = ⟨-a1 + -b1, -a2 + -b2⟩; congr 1 <;> omega

theorem mul_comm (a b : Zi) : a * b = b * a := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  change (⟨a1 * b1 - a2 * b2, a1 * b2 + a2 * b1⟩ : Zi) = ⟨b1 * a1 - b2 * a2, b1 * a2 + b2 * a1⟩
  congr 1
  · rw [Int.mul_comm a1 b1, Int.mul_comm a2 b2]
  · rw [Int.mul_comm a1 b2, Int.mul_comm a2 b1, Int.add_comm]

theorem mul_one (a : Zi) : a * 1 = a := by
  cases a with | mk a1 a2 =>
  change (⟨a1 * 1 - a2 * 0, a1 * 0 + a2 * 1⟩ : Zi) = ⟨a1, a2⟩
  simp

theorem one_mul (a : Zi) : 1 * a = a := by
  rw [mul_comm, mul_one]

theorem mul_zero (a : Zi) : a * 0 = 0 := by
  cases a with | mk a1 a2 =>
  change (⟨a1 * 0 - a2 * 0, a1 * 0 + a2 * 0⟩ : Zi) = ⟨0, 0⟩
  simp

theorem zero_mul (a : Zi) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem neg_mul (a b : Zi) : (-a) * b = -(a * b) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  change (⟨(-a1) * b1 - (-a2) * b2, (-a1) * b2 + (-a2) * b1⟩ : Zi) =
    ⟨-(a1 * b1 - a2 * b2), -(a1 * b2 + a2 * b1)⟩
  congr 1
  · rw [Int.neg_mul, Int.neg_mul]; omega
  · rw [Int.neg_mul, Int.neg_mul]; omega

theorem mul_neg (a b : Zi) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem left_distrib (a b c : Zi) : a * (b + c) = a * b + a * c := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  cases c with | mk c1 c2 =>
  change (⟨a1 * (b1 + c1) - a2 * (b2 + c2), a1 * (b2 + c2) + a2 * (b1 + c1)⟩ : Zi) =
    ⟨(a1 * b1 - a2 * b2) + (a1 * c1 - a2 * c2), (a1 * b2 + a2 * b1) + (a1 * c2 + a2 * c1)⟩
  congr 1
  · rw [Int.mul_add, Int.mul_add]; omega
  · rw [Int.mul_add, Int.mul_add]; omega

theorem right_distrib (a b c : Zi) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_assoc (a b c : Zi) : (a * b) * c = a * (b * c) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  cases c with | mk c1 c2 =>
  change (⟨(a1 * b1 - a2 * b2) * c1 - (a1 * b2 + a2 * b1) * c2,
           (a1 * b1 - a2 * b2) * c2 + (a1 * b2 + a2 * b1) * c1⟩ : Zi) =
    ⟨a1 * (b1 * c1 - b2 * c2) - a2 * (b1 * c2 + b2 * c1),
     a1 * (b1 * c2 + b2 * c1) + a2 * (b1 * c1 - b2 * c2)⟩
  congr 1
  · rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add,
        Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]; omega
  · rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub,
        Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]; omega

theorem powI_add (p q : Nat) : powI (p + q) = powI p * powI q := by
  unfold powI
  have hp : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
  have hq : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  have hpq : (p + q) % 4 = (p % 4 + q % 4) % 4 := by omega
  rw [hpq]
  rcases hp with h1 | h1 | h1 | h1 <;> rcases hq with h2 | h2 | h2 | h2 <;>
    rw [h1, h2] <;> decide

theorem powI_l1 (q : Nat) : l1 (powI q) = 1 := by
  unfold powI l1
  have h : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases h with h1 | h1 | h1 | h1 <;> rw [h1] <;> decide

theorem l1_add (a b : Zi) : l1 (a + b) ≤ l1 a + l1 b := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  change (a1 + b1).natAbs + (a2 + b2).natAbs ≤ (a1.natAbs + a2.natAbs) + (b1.natAbs + b2.natAbs)
  have h1 := Int.natAbs_add_le a1 b1
  have h2 := Int.natAbs_add_le a2 b2
  omega

theorem l1_neg (a : Zi) : l1 (-a) = l1 a := by
  cases a with | mk a1 a2 =>
  change (-a1).natAbs + (-a2).natAbs = a1.natAbs + a2.natAbs
  rw [Int.natAbs_neg, Int.natAbs_neg]

theorem l1_mul (a b : Zi) : l1 (a * b) ≤ l1 a * l1 b := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  change (a1 * b1 - a2 * b2).natAbs + (a1 * b2 + a2 * b1).natAbs ≤
    (a1.natAbs + a2.natAbs) * (b1.natAbs + b2.natAbs)
  have h1 : (a1 * b1 - a2 * b2).natAbs ≤ (a1 * b1).natAbs + (a2 * b2).natAbs := by
    rw [Int.sub_eq_add_neg]
    have := Int.natAbs_add_le (a1 * b1) (-(a2 * b2))
    rw [Int.natAbs_neg] at this
    exact this
  have h2 : (a1 * b2 + a2 * b1).natAbs ≤ (a1 * b2).natAbs + (a2 * b1).natAbs :=
    Int.natAbs_add_le _ _
  rw [Int.natAbs_mul, Int.natAbs_mul] at h1
  rw [Int.natAbs_mul, Int.natAbs_mul] at h2
  have h3 : (a1.natAbs + a2.natAbs) * (b1.natAbs + b2.natAbs) =
      a1.natAbs * b1.natAbs + a1.natAbs * b2.natAbs +
      a2.natAbs * b1.natAbs + a2.natAbs * b2.natAbs := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  omega

/-- Elementary no-bad-reduction theorem: `|re| + |im| ≤ 120` and `φ z = 0` forces `z = 0`. -/
theorem eq_zero_of_phi_eq_zero (z : Zi) (hl : l1 z ≤ 120) (hp : phi z = 0) : z = 0 := by
  cases z with | mk a b =>
  change a.natAbs + b.natAbs ≤ 120 at hl
  change ((a + 256 * b) % (65537 : Int)).toNat = 0 at hp
  have hbound : ∀ (x : Int), x.natAbs ≤ 120 → -120 ≤ x ∧ x ≤ 120 := by
    intro x hx
    cases x with
    | ofNat m =>
      change m ≤ 120 at hx
      change (-120 : Int) ≤ (m : Int) ∧ (m : Int) ≤ 120
      exact ⟨by omega, by omega⟩
    | negSucc m =>
      change m + 1 ≤ 120 at hx
      rw [Int.negSucc_eq]
      exact ⟨by omega, by omega⟩
  have ha_b := hbound a (by omega)
  have hb_b := hbound b (by omega)
  have hnn := Int.emod_nonneg (a + 256 * b) (by decide : (65537 : Int) ≠ 0)
  have hmod : (a + 256 * b) % (65537 : Int) = 0 := by omega
  have hzero : a + 256 * b = 0 := by omega
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  subst ha; subst hb; rfl

theorem phi_zero : phi 0 = 0 := rfl
theorem phi_one : phi 1 = 1 := rfl
theorem phi_I : phi I = 256 := rfl

theorem phi_add (a b : Zi) : phi (a + b) = (phi a + phi b) % P := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  unfold phi
  change (((a1 + b1) + 256 * (a2 + b2)) % (65537 : Int)).toNat =
    ((((a1 + 256 * a2) % (65537 : Int)).toNat + ((b1 + 256 * b2) % (65537 : Int)).toNat) % 65537)
  have h1 : (a1 + b1) + 256 * (a2 + b2) = (a1 + 256 * a2) + (b1 + 256 * b2) := by omega
  rw [h1]
  have ha := Int.emod_nonneg (a1 + 256 * a2) (by decide : (65537 : Int) ≠ 0)
  have hb := Int.emod_nonneg (b1 + 256 * b2) (by decide : (65537 : Int) ≠ 0)
  have ha2 := Int.emod_lt_of_pos (a1 + 256 * a2) (by decide : (0 : Int) < 65537)
  have hb2 := Int.emod_lt_of_pos (b1 + 256 * b2) (by decide : (0 : Int) < 65537)
  rw [Int.add_emod]
  omega

theorem phi_neg (a : Zi) : phi (-a) = (P - phi a) % P := by
  cases a with | mk a1 a2 =>
  unfold phi
  change (((-a1) + 256 * (-a2)) % (65537 : Int)).toNat =
    (65537 - ((a1 + 256 * a2) % (65537 : Int)).toNat) % 65537
  have h1 : (-a1) + 256 * (-a2) = -(a1 + 256 * a2) := by omega
  rw [h1]
  have ha := Int.emod_nonneg (a1 + 256 * a2) (by decide : (65537 : Int) ≠ 0)
  have ha2 := Int.emod_lt_of_pos (a1 + 256 * a2) (by decide : (0 : Int) < 65537)
  have hneg : (-(a1 + 256 * a2)) % (65537 : Int) =
      (65537 - (a1 + 256 * a2) % (65537 : Int)) % (65537 : Int) := by omega
  rw [hneg]
  omega

theorem phi_mul (a b : Zi) : phi (a * b) = (phi a * phi b) % P := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  unfold phi
  change (((a1 * b1 - a2 * b2) + 256 * (a1 * b2 + a2 * b1)) % (65537 : Int)).toNat =
    ((((a1 + 256 * a2) % (65537 : Int)).toNat * ((b1 + 256 * b2) % (65537 : Int)).toNat) % 65537)
  have h1 : (a1 * b1 - a2 * b2) + 256 * (a1 * b2 + a2 * b1) =
      (a1 + 256 * a2) * (b1 + 256 * b2) - 65537 * (a2 * b2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have : 256 * a2 * (256 * b2) = 65536 * (a2 * b2) := by
      rw [Int.mul_assoc, ← Int.mul_assoc a2 256 b2, Int.mul_comm a2 256,
          Int.mul_assoc, ← Int.mul_assoc 256 256]; rfl
    have : 256 * (a2 * b1) = 256 * a2 * b1 := (Int.mul_assoc 256 a2 b1).symm
    have : 256 * (a1 * b2) = a1 * (256 * b2) := by
      rw [← Int.mul_assoc, Int.mul_comm 256 a1, Int.mul_assoc]
    omega
  rw [h1]
  have hsub : ((a1 + 256 * a2) * (b1 + 256 * b2) - 65537 * (a2 * b2)) % (65537 : Int) =
      ((a1 + 256 * a2) * (b1 + 256 * b2)) % (65537 : Int) := by
    rw [Int.sub_eq_add_neg, show -(65537 * (a2 * b2)) = 65537 * (-(a2 * b2)) by omega,
        Int.add_mul_emod_self_left]
  rw [hsub, Int.mul_emod]
  have ha := Int.emod_nonneg (a1 + 256 * a2) (by decide : (65537 : Int) ≠ 0)
  have hb := Int.emod_nonneg (b1 + 256 * b2) (by decide : (65537 : Int) ≠ 0)
  have hprod : (((a1 + 256 * a2) % 65537) * ((b1 + 256 * b2) % 65537)) % 65537 =
      ((((a1 + 256 * a2) % 65537).toNat * ((b1 + 256 * b2) % 65537).toNat : Nat) % 65537 : Nat) := by
    have hta : ((a1 + 256 * a2) % 65537) = (((a1 + 256 * a2) % 65537).toNat : Int) :=
      (Int.toNat_of_nonneg ha).symm
    have htb : ((b1 + 256 * b2) % 65537) = (((b1 + 256 * b2) % 65537).toNat : Int) :=
      (Int.toNat_of_nonneg hb).symm
    conv => lhs; rw [hta, htb]
    rfl
  rw [hprod]
  rfl

end Zi

/-- Commutative ring `R` containing `Z[ζ_8]` with `{1, ζ_8}` linearly independent over `Z[i]`
    (instantiated in particular by `C` and `Q(ζ_8)`). -/
class Cyclo8Ring (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  ofZi : Zi → R
  ofZi_zero : ofZi 0 = zero
  ofZi_one : ofZi 1 = one
  ofZi_add : ∀ a b, ofZi (a + b) = add (ofZi a) (ofZi b)
  ofZi_mul : ∀ a b, ofZi (a * b) = mul (ofZi a) (ofZi b)
  ζ8 : R
  ζ8_sq : mul ζ8 ζ8 = ofZi Zi.I
  indep : ∀ u v : Zi, add (ofZi u) (mul ζ8 (ofZi v)) = zero → u = 0 ∧ v = 0

namespace Cyclo8Ring
variable {R : Type} [Cyclo8Ring R]

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_zero (a : R) : mul a zero = zero := by
  have h1 : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  have h2 : add (add (mul a zero) (mul a zero)) (neg (mul a zero)) =
      add (add (mul a zero) zero) (neg (mul a zero)) := congrArg (add · (neg (mul a zero))) h1
  rw [add_assoc, add_neg, add_zero, add_neg] at h2
  exact h2

theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : add a b = zero) : b = neg a := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, add_comm (neg a) a, add_neg, zero_add, add_zero] at h1
  exact h1

theorem ofZi_neg (a : Zi) : ofZi (R := R) (-a) = neg (ofZi a) := by
  apply neg_eq_of_add_eq_zero
  rw [← ofZi_add, Zi.add_neg_cancel, ofZi_zero]

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg, mul_zero]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem ofZi_inj {u : Zi} (h : ofZi (R := R) u = zero) : u = 0 := by
  have h1 : add (ofZi (R := R) u) (mul ζ8 (ofZi 0)) = zero := by
    rw [ofZi_zero, mul_zero, add_zero]; exact h
  exact (indep u 0 h1).1

end Cyclo8Ring

/-- Bit-weight of a natural number restricted to the lowest `n` bits. -/
def popcnt (n x : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => (x % 2) + popcnt k (x / 2)

/-- Universal standard definition of an `n`-qubit stabilizer state vector `v : Fin (2^n) → Z[i]`:
    supported on a nonempty affine subspace `A ⊆ F_2^n` with values `i^{θ(x)}` obeying the
    exact second- and third-difference quadratic phase laws `Δ²θ ≡ 0 (mod 2)` and
    `Δ³θ ≡ 0 (mod 4)` on `A`. -/
def IsStabilizerState (n : Nat) (v : Fin (2 ^ n) → Zi) : Prop :=
  ∃ (supp : Fin (2 ^ n) → Bool) (θ : Fin (2 ^ n) → Fin 4),
    (∃ x, supp x = true) ∧
    (∀ a b c : Fin (2 ^ n), supp a = true → supp b = true → supp c = true →
      supp ⟨a.val ^^^ b.val ^^^ c.val, by
        have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
        exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow ha hb) hc⟩ = true) ∧
    (∀ o a b : Fin (2 ^ n), supp o = true → supp a = true → supp b = true →
      let oab : Fin (2 ^ n) := ⟨o.val ^^^ a.val ^^^ b.val,
        Nat.xor_lt_two_pow (Nat.xor_lt_two_pow o.isLt a.isLt) b.isLt⟩
      ((θ oab).val + (θ o).val + 3 * (θ a).val + 3 * (θ b).val) % 2 = 0) ∧
    (∀ o a b c : Fin (2 ^ n), supp o = true → supp a = true → supp b = true → supp c = true →
      let abc : Fin (2 ^ n) := ⟨a.val ^^^ b.val ^^^ c.val,
        Nat.xor_lt_two_pow (Nat.xor_lt_two_pow a.isLt b.isLt) c.isLt⟩
      let oab : Fin (2 ^ n) := ⟨o.val ^^^ a.val ^^^ b.val,
        Nat.xor_lt_two_pow (Nat.xor_lt_two_pow o.isLt a.isLt) b.isLt⟩
      let oac : Fin (2 ^ n) := ⟨o.val ^^^ a.val ^^^ c.val,
        Nat.xor_lt_two_pow (Nat.xor_lt_two_pow o.isLt a.isLt) c.isLt⟩
      let obc : Fin (2 ^ n) := ⟨o.val ^^^ b.val ^^^ c.val,
        Nat.xor_lt_two_pow (Nat.xor_lt_two_pow o.isLt b.isLt) c.isLt⟩
      ((θ abc).val + (θ a).val + (θ b).val + (θ c).val) % 4 =
      ((θ oab).val + (θ oac).val + (θ obc).val + (θ o).val) % 4) ∧
    (∀ x : Fin (2 ^ n), v x = if supp x then Zi.powI (θ x).val else 0)

/-- Even and odd Galois components of `|T⟩^⊗n = E_n + ζ_8 O_n`. -/
def tEven (n : Nat) (x : Fin (2 ^ n)) : Zi :=
  if popcnt n x.val % 2 == 0 then Zi.powI (popcnt n x.val / 2) else 0

def tOdd (n : Nat) (x : Fin (2 ^ n)) : Zi :=
  if popcnt n x.val % 2 == 1 then Zi.powI (popcnt n x.val / 2) else 0

def tState {R : Type} [Cyclo8Ring R] (n : Nat) (x : Fin (2 ^ n)) : R :=
  Cyclo8Ring.add (Cyclo8Ring.ofZi (tEven n x))
    (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (tOdd n x)))

/-- `k`-term stabilizer decomposition predicate over `Cyclo8Ring R`. -/
def HasStabDecomp {R : Type} [Cyclo8Ring R] (n k : Nat) (target : Fin (2 ^ n) → R) : Prop :=
  ∃ (s : Fin k → Fin (2 ^ n) → Zi) (c : Fin k → R),
    (∀ j : Fin k, IsStabilizerState n (s j)) ∧
    (∀ x : Fin (2 ^ n),
      (List.finRange k).foldl
        (fun acc j => Cyclo8Ring.add acc (Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (s j x))))
        Cyclo8Ring.zero = target x)

/-! ### Constructive Zero-`Classical.choice` Arithmetic & Bit Helpers -/

theorem nat_beq_self (n : Nat) : (n == n) = true := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b) with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true hb))

theorem nat_beq_eq_true_iff {a b : Nat} : (a == b) = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ nat_beq_self a⟩

theorem nat_beq_eq_false_iff {a b : Nat} : (a == b) = false ↔ a ≠ b :=
  ⟨fun h heq => (by rw [heq, nat_beq_self] at h; cases h), nat_beq_false_of_ne⟩

theorem nat_bne_eq_true_iff {a b : Nat} : (a != b) = true ↔ a ≠ b := by
  change (!(a == b)) = true ↔ a ≠ b
  rw [Bool.not_eq_true', nat_beq_eq_false_iff]

theorem list_contains_nat_iff {l : List Nat} {x : Nat} : l.contains x = true ↔ x ∈ l := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h
  | cons y ys ih =>
    have hc : (y :: ys).contains x = ((x == y) || ys.contains x) := by
      change (match x == y with | true => true | false => ys.contains x) = ((x == y) || ys.contains x)
      cases (x == y) <;> rfl
    rw [hc, Bool.or_eq_true, nat_beq_eq_true_iff, ih, List.mem_cons]

theorem list2_beq_nat_iff {a b c d : Nat} : ([a, b] == [c, d]) = true ↔ a = c ∧ b = d := by
  change (a == c && (b == d && true)) = true ↔ a = c ∧ b = d
  rw [Bool.and_true, Bool.and_eq_true, nat_beq_eq_true_iff, nat_beq_eq_true_iff]

theorem div_lt_of_lt_mul_c {a b c : Nat} (h : a < b * c) : a / b < c := by
  cases b with
  | zero => simp at h
  | succ b0 =>
    have hdm := Nat.div_add_mod a (b0 + 1)
    cases Decidable.em (a / (b0 + 1) < c) with
    | inl hlt => exact hlt
    | inr hge =>
      have h1 : (b0 + 1) * c ≤ (b0 + 1) * (a / (b0 + 1)) := Nat.mul_le_mul_left (b0 + 1) (Nat.le_of_not_lt hge)
      exact False.elim (by omega)

theorem lt_of_div_eq_zero_c {a b : Nat} (hb : 0 < b) (h : a / b = 0) : a < b := by
  have hdm := Nat.div_add_mod a b
  rw [h, Nat.mul_zero, Nat.zero_add] at hdm
  rw [← hdm]; exact Nat.mod_lt a hb

theorem mod_mul_right_div_self_c (a b c : Nat) : a % (b * c) / b = a / b % c := by
  cases b with
  | zero => simp
  | succ b0 =>
    have hb : 0 < b0 + 1 := Nat.succ_pos b0
    cases c with
    | zero => simp
    | succ c0 =>
      have hc : 0 < c0 + 1 := Nat.succ_pos c0
      have hdm1 := Nat.div_add_mod a (b0 + 1)
      have hdm2 := Nat.div_add_mod (a / (b0 + 1)) (c0 + 1)
      have hrem_lt : a % (b0 + 1) < b0 + 1 := Nat.mod_lt a hb
      have hq_lt : (a / (b0 + 1)) % (c0 + 1) < c0 + 1 := Nat.mod_lt _ hc
      have hrew : a = (b0 + 1) * (c0 + 1) * (a / (b0 + 1) / (c0 + 1)) +
                      ((b0 + 1) * (a / (b0 + 1) % (c0 + 1)) + a % (b0 + 1)) := by
        calc a = (b0 + 1) * (a / (b0 + 1)) + a % (b0 + 1) := hdm1.symm
          _ = (b0 + 1) * ((c0 + 1) * (a / (b0 + 1) / (c0 + 1)) + (a / (b0 + 1)) % (c0 + 1)) + a % (b0 + 1) := by rw [hdm2]
          _ = (b0 + 1) * (c0 + 1) * (a / (b0 + 1) / (c0 + 1)) + ((b0 + 1) * (a / (b0 + 1) % (c0 + 1)) + a % (b0 + 1)) := by
              rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
      have hlt_bc : (b0 + 1) * (a / (b0 + 1) % (c0 + 1)) + a % (b0 + 1) < (b0 + 1) * (c0 + 1) := by
        have h1 : (b0 + 1) * (a / (b0 + 1) % (c0 + 1) + 1) ≤ (b0 + 1) * (c0 + 1) :=
          Nat.mul_le_mul_left (b0 + 1) hq_lt
        rw [Nat.mul_add, Nat.mul_one] at h1; omega
      have hmod : a % ((b0 + 1) * (c0 + 1)) = (b0 + 1) * (a / (b0 + 1) % (c0 + 1)) + a % (b0 + 1) := by
        conv => lhs; rw [hrew]
        rw [Nat.mul_comm ((b0 + 1) * (c0 + 1)), Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_bc]
      rw [hmod, Nat.mul_comm (b0 + 1), Nat.add_comm, Nat.add_mul_div_right _ _ hb,
          Nat.div_eq_of_lt hrem_lt, Nat.zero_add]

theorem mod_mul_c (a b c : Nat) : a % (b * c) = a % b + b * (a / b % c) := by
  have h1 := mod_mul_right_div_self_c a b c
  have hdm := Nat.div_add_mod (a % (b * c)) b
  have hrem : a % (b * c) % b = a % b := Nat.mod_mul_right_mod a b c
  rw [h1, hrem] at hdm; omega

theorem testBit_two_pow_sub_one_c (n k : Nat) : (2 ^ n - 1).testBit k = decide (k < n) := by
  induction n generalizing k with
  | zero => simp
  | succ m ih =>
    have hpow : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      have hp : 2 ^ m ≥ 1 := Nat.two_pow_pos m
      rw [Nat.pow_succ]; omega
    rw [hpow]
    cases k with
    | zero =>
      rw [Nat.testBit_zero]
      have : (2 * (2 ^ m - 1) + 1) % 2 = 1 := by omega
      rw [this]; rfl
    | succ k0 =>
      rw [Nat.testBit_succ]
      have : (2 * (2 ^ m - 1) + 1) / 2 = 2 ^ m - 1 := by omega
      rw [this, ih k0]
      cases Decidable.em (k0 < m) with
      | inl h =>
        have h2 : k0 + 1 < m + 1 := by omega
        simp only [h, h2, decide_true]
      | inr h =>
        have h2 : ¬(k0 + 1 < m + 1) := by omega
        simp only [h, h2, decide_false]

theorem and_two_pow_sub_one_eq_mod_c (a n : Nat) : a &&& (2 ^ n - 1) = a % 2 ^ n := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, testBit_two_pow_sub_one_c, Nat.testBit_mod_two_pow, Bool.and_comm]

end Wirkung.ExactStabilizerRankT5T6
