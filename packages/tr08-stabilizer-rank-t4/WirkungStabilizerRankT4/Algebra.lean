/-
  Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
  Pure Lean 4.36.0 Core (Init only, zero Mathlib, zero Classical.choice):
    - Gaussian integers Z[i], ring homomorphism φ : Z[i] → F_5 (i ↦ 2),
      and elementary (2 - i)-norm descent (primeDescentTriple).
    - Commutative ring R containing Z[ζ_8] with {1, ζ_8} linearly independent
      over Z[i] (Cyclo8Ring R, instantiated in particular by C).
    - Constructive 3×3 / 2×2 / 1×1 Cramer adjugate descent over Z[i] eliminating
      arbitrary coefficients c₁, c₂, c₃ ∈ R into exact Gaussian-integer
      relations A₁ s₁ + A₂ s₂ + A₃ s₃ = D E₄ and B₁ s₁ + B₂ s₂ + B₃ s₃ = D O₄.
    - Cramer 2×2 minor elimination + primeDescentTriple showing that any
      3-term span yields either a zero quotient ray in F_5^16 / ⟨E₄, O₄⟩
      or three projectively coincident quotient rays (and any 2-term span
      always yields a zero quotient ray).
-/
import Init

namespace Wirkung.StabilizerRankT4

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

instance : Zero Zi := ⟨zero⟩
instance : One Zi := ⟨one⟩
instance : Add Zi := ⟨add⟩
instance : Sub Zi := ⟨sub⟩
instance : Neg Zi := ⟨neg⟩
instance : Mul Zi := ⟨mul⟩

def norm (z : Zi) : Nat := (z.re * z.re + z.im * z.im).toNat

/-- Ring homomorphism `φ : Z[i] → F_5` sending `i ↦ 2` (kernel = `(2 - i)`). -/
def phi (z : Zi) : Fin 5 :=
  ⟨((z.re + 2 * z.im) % 5).toNat, by
    have h1 : 0 ≤ (z.re + 2 * z.im) % 5 := Int.emod_nonneg _ (by decide)
    have h2 : (z.re + 2 * z.im) % 5 < 5 := Int.emod_lt_of_pos _ (by decide)
    omega⟩

def p5 : Zi := ⟨2, -1⟩
def divP5 (z : Zi) : Zi := ⟨(2 * z.re - z.im) / 5, (z.re + 2 * z.im) / 5⟩

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem int_sq_pos (a : Int) (h : a ≠ 0) : 0 < a * a := by
  cases Int.lt_or_gt_of_ne h with
  | inl hlt =>
    have h1 : 0 < -a := by omega
    have h2 : 0 < (-a) * (-a) := Int.mul_pos h1 h1
    simpa [Int.neg_mul_neg] using h2
  | inr hgt => exact Int.mul_pos hgt hgt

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

theorem add_neg_self (a : Zi) : a + (-a) = 0 := by
  cases a with | mk a1 a2 =>
  change (⟨a1 + -a1, a2 + -a2⟩ : Zi) = ⟨0, 0⟩; congr 1 <;> omega

theorem sub_self (a : Zi) : a - a = 0 := by
  cases a with | mk a1 a2 =>
  change (⟨a1 - a1, a2 - a2⟩ : Zi) = ⟨0, 0⟩; congr 1 <;> omega

theorem mul_comm (a b : Zi) : a * b = b * a := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  change (⟨a1 * b1 - a2 * b2, a1 * b2 + a2 * b1⟩ : Zi) = ⟨b1 * a1 - b2 * a2, b1 * a2 + b2 * a1⟩
  congr 1
  · rw [Int.mul_comm a1 b1, Int.mul_comm a2 b2]
  · rw [Int.mul_comm a1 b2, Int.mul_comm a2 b1]; omega

theorem mul_assoc (a b c : Zi) : (a * b) * c = a * (b * c) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  cases c with | mk c1 c2 =>
  change (⟨(a1 * b1 - a2 * b2) * c1 - (a1 * b2 + a2 * b1) * c2,
           (a1 * b1 - a2 * b2) * c2 + (a1 * b2 + a2 * b1) * c1⟩ : Zi) =
         ⟨a1 * (b1 * c1 - b2 * c2) - a2 * (b1 * c2 + b2 * c1),
          a1 * (b1 * c2 + b2 * c1) + a2 * (b1 * c1 - b2 * c2)⟩
  congr 1
  · rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
    simp only [Int.mul_assoc]; omega
  · rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub]
    simp only [Int.mul_assoc]; omega

theorem mul_add (a b c : Zi) : a * (b + c) = a * b + a * c := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  cases c with | mk c1 c2 =>
  change (⟨a1 * (b1 + c1) - a2 * (b2 + c2), a1 * (b2 + c2) + a2 * (b1 + c1)⟩ : Zi) =
         ⟨(a1 * b1 - a2 * b2) + (a1 * c1 - a2 * c2), (a1 * b2 + a2 * b1) + (a1 * c2 + a2 * c1)⟩
  congr 1
  · rw [Int.mul_add, Int.mul_add]; omega
  · rw [Int.mul_add, Int.mul_add]; omega

theorem add_mul (a b c : Zi) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_sub (a b c : Zi) : a * (b - c) = a * b - a * c := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  cases c with | mk c1 c2 =>
  change (⟨a1 * (b1 - c1) - a2 * (b2 - c2), a1 * (b2 - c2) + a2 * (b1 - c1)⟩ : Zi) =
         ⟨(a1 * b1 - a2 * b2) - (a1 * c1 - a2 * c2), (a1 * b2 + a2 * b1) - (a1 * c2 + a2 * c1)⟩
  congr 1
  · rw [Int.mul_sub, Int.mul_sub]; omega
  · rw [Int.mul_sub, Int.mul_sub]; omega

theorem sub_mul (a b c : Zi) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem mul_zero (a : Zi) : a * 0 = 0 := by
  cases a with | mk a1 a2 =>
  change (⟨a1 * 0 - a2 * 0, a1 * 0 + a2 * 0⟩ : Zi) = ⟨0, 0⟩; simp

theorem zero_mul (a : Zi) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem one_mul (a : Zi) : 1 * a = a := by
  cases a with | mk a1 a2 =>
  change (⟨1 * a1 - 0 * a2, 1 * a2 + 0 * a1⟩ : Zi) = ⟨a1, a2⟩; simp

theorem mul_one (a : Zi) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem neg_mul (a b : Zi) : (-a) * b = -(a * b) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  change (⟨(-a1) * b1 - (-a2) * b2, (-a1) * b2 + (-a2) * b1⟩ : Zi) =
         ⟨-(a1 * b1 - a2 * b2), -(a1 * b2 + a2 * b1)⟩
  simp only [Int.neg_mul]; congr 1 <;> omega

theorem mul_neg (a b : Zi) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem norm_eq_zero_iff (z : Zi) : norm z = 0 ↔ z = 0 := by
  cases z with
  | mk a b =>
    constructor
    · intro h
      have ha : 0 ≤ a * a := int_sq_nonneg a
      have hb : 0 ≤ b * b := int_sq_nonneg b
      simp only [norm] at h
      have ha0 : a = 0 := by
        by_cases hz : a = 0; · exact hz
        · have := int_sq_pos a hz; omega
      have hb0 : b = 0 := by
        by_cases hz : b = 0; · exact hz
        · have := int_sq_pos b hz; omega
      simp [ha0, hb0]; rfl
    · intro h; rw [h]; decide

theorem mul_eq_zero_iff (a b : Zi) : a * b = 0 → a = 0 ∨ b = 0 := by
  intro h
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  have hr : a1 * b1 - a2 * b2 = 0 := congrArg Zi.re h
  have hi : a1 * b2 + a2 * b1 = 0 := congrArg Zi.im h
  have hnorm : (a1 * a1 + a2 * a2) * (b1 * b1 + b2 * b2) = 0 := by
    have h1 : (a1 * b1 - a2 * b2) * (a1 * b1 - a2 * b2) = 0 := by rw [hr]; rfl
    have h2 : (a1 * b2 + a2 * b1) * (a1 * b2 + a2 * b1) = 0 := by rw [hi]; rfl
    have hid : (a1 * b1 - a2 * b2) * (a1 * b1 - a2 * b2) +
               (a1 * b2 + a2 * b1) * (a1 * b2 + a2 * b1) =
               (a1 * a1 + a2 * a2) * (b1 * b1 + b2 * b2) := by
      have e1 : (a1 * b1 - a2 * b2) * (a1 * b1 - a2 * b2) =
          (a1 * a1) * (b1 * b1) - 2 * ((a1 * a2) * (b1 * b2)) + (a2 * a2) * (b2 * b2) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have t1 : (a1 * b1) * (a1 * b1) = (a1 * a1) * (b1 * b1) := by
          rw [Int.mul_assoc, Int.mul_left_comm b1 a1, ← Int.mul_assoc]
        have t2 : (a2 * b2) * (a2 * b2) = (a2 * a2) * (b2 * b2) := by
          rw [Int.mul_assoc, Int.mul_left_comm b2 a2, ← Int.mul_assoc]
        have t3 : (a1 * b1) * (a2 * b2) = (a1 * a2) * (b1 * b2) := by
          rw [Int.mul_assoc, Int.mul_left_comm b1 a2, ← Int.mul_assoc]
        have t4 : (a2 * b2) * (a1 * b1) = (a1 * a2) * (b1 * b2) := by
          rw [Int.mul_comm (a2 * b2) (a1 * b1), t3]
        rw [t1, t2, t3, t4]; omega
      have e2 : (a1 * b2 + a2 * b1) * (a1 * b2 + a2 * b1) =
          (a1 * a1) * (b2 * b2) + 2 * ((a1 * a2) * (b1 * b2)) + (a2 * a2) * (b1 * b1) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have t1 : (a1 * b2) * (a1 * b2) = (a1 * a1) * (b2 * b2) := by
          rw [Int.mul_assoc, Int.mul_left_comm b2 a1, ← Int.mul_assoc]
        have t2 : (a2 * b1) * (a2 * b1) = (a2 * a2) * (b1 * b1) := by
          rw [Int.mul_assoc, Int.mul_left_comm b1 a2, ← Int.mul_assoc]
        have t3 : (a1 * b2) * (a2 * b1) = (a1 * a2) * (b1 * b2) := by
          rw [Int.mul_assoc, Int.mul_left_comm b2 a2, ← Int.mul_assoc, Int.mul_comm b2 b1]
        have t4 : (a2 * b1) * (a1 * b2) = (a1 * a2) * (b1 * b2) := by
          rw [Int.mul_comm (a2 * b1) (a1 * b2), t3]
        rw [t1, t2, t3, t4]; omega
      rw [e1, e2, Int.add_mul, Int.mul_add, Int.mul_add]; omega
    rw [← hid, h1, h2]; rfl
  rcases Int.mul_eq_zero.mp hnorm with ha | hb
  · left; exact (norm_eq_zero_iff ⟨a1, a2⟩).mp (by simp [norm, ha])
  · right; exact (norm_eq_zero_iff ⟨b1, b2⟩).mp (by simp [norm, hb])

theorem mul_left_cancel {g x y : Zi} (hg : g ≠ 0) (h : g * x = g * y) : x = y := by
  have hsub : g * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  rcases mul_eq_zero_iff g (x - y) hsub with h0 | hxy
  · exact False.elim (hg h0)
  · cases x with | mk x1 x2 =>
    cases y with | mk y1 y2 =>
    have h1 : x1 - y1 = 0 := congrArg Zi.re hxy
    have h2 : x2 - y2 = 0 := congrArg Zi.im hxy
    congr 1 <;> omega

theorem phi_zero : phi 0 = 0 := by decide
theorem phi_one : phi 1 = 1 := by decide
theorem phi_I : phi I = 2 := by decide

theorem phi_add (a b : Zi) : phi (a + b) = phi a + phi b := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  apply Fin.ext
  change (((a1 + b1) + 2 * (a2 + b2)) % 5).toNat =
         (((a1 + 2 * a2) % 5).toNat + ((b1 + 2 * b2) % 5).toNat) % 5
  have h1 : 0 ≤ (a1 + 2 * a2) % 5 := Int.emod_nonneg _ (by decide)
  have h2 : (a1 + 2 * a2) % 5 < 5 := Int.emod_lt_of_pos _ (by decide)
  have h3 : 0 ≤ (b1 + 2 * b2) % 5 := Int.emod_nonneg _ (by decide)
  have h4 : (b1 + 2 * b2) % 5 < 5 := Int.emod_lt_of_pos _ (by decide)
  have h5 : 0 ≤ ((a1 + b1) + 2 * (a2 + b2)) % 5 := Int.emod_nonneg _ (by decide)
  have h6 : ((a1 + b1) + 2 * (a2 + b2)) % 5 < 5 := Int.emod_lt_of_pos _ (by decide)
  omega

theorem phi_neg (a : Zi) : phi (-a) = -phi a := by
  cases a with | mk a1 a2 =>
  apply Fin.ext
  change ((-a1 + 2 * (-a2)) % 5).toNat = (5 - ((a1 + 2 * a2) % 5).toNat) % 5
  have h1 : 0 ≤ (a1 + 2 * a2) % 5 := Int.emod_nonneg _ (by decide)
  have h2 : (a1 + 2 * a2) % 5 < 5 := Int.emod_lt_of_pos _ (by decide)
  have h3 : 0 ≤ (-a1 + 2 * (-a2)) % 5 := Int.emod_nonneg _ (by decide)
  have h4 : (-a1 + 2 * (-a2)) % 5 < 5 := Int.emod_lt_of_pos _ (by decide)
  omega

theorem phi_sub (a b : Zi) : phi (a - b) = phi a - phi b := by
  rw [sub_eq_add_neg, phi_add, phi_neg]
  cases phi a with | mk x hx =>
  cases phi b with | mk y hy =>
  apply Fin.ext
  change (x + (5 - y) % 5) % 5 = (5 - y + x) % 5
  omega

theorem phi_mul (a b : Zi) : phi (a * b) = phi a * phi b := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  apply Fin.ext
  change (((a1 * b1 - a2 * b2) + 2 * (a1 * b2 + a2 * b1)) % 5).toNat =
         (((a1 + 2 * a2) % 5).toNat * ((b1 + 2 * b2) % 5).toNat) % 5
  have hmod : ((a1 * b1 - a2 * b2) + 2 * (a1 * b2 + a2 * b1)) % 5 =
              ((a1 + 2 * a2) * (b1 + 2 * b2)) % 5 := by
    have hdiff : (a1 + 2 * a2) * (b1 + 2 * b2) -
                 ((a1 * b1 - a2 * b2) + 2 * (a1 * b2 + a2 * b1)) = 5 * (a2 * b2) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have t1 : (2 * a2) * b1 = 2 * (a2 * b1) := Int.mul_assoc 2 a2 b1
      have t2 : a1 * (2 * b2) = 2 * (a1 * b2) := by rw [Int.mul_left_comm]
      have t3 : (2 * a2) * (2 * b2) = 4 * (a2 * b2) := by
        rw [Int.mul_assoc, Int.mul_left_comm a2 2, ← Int.mul_assoc]; omega
      rw [t1, t2, t3]; omega
    omega
  rw [hmod, Int.mul_emod]
  have h1 : 0 ≤ (a1 + 2 * a2) % 5 := Int.emod_nonneg _ (by decide)
  have h2 : (a1 + 2 * a2) % 5 < 5 := Int.emod_lt_of_pos _ (by decide)
  have h3 : 0 ≤ (b1 + 2 * b2) % 5 := Int.emod_nonneg _ (by decide)
  have h4 : (b1 + 2 * b2) % 5 < 5 := Int.emod_lt_of_pos _ (by decide)
  have hx : (a1 + 2 * a2) % 5 = Int.ofNat ((a1 + 2 * a2) % 5).toNat := (Int.toNat_of_nonneg h1).symm
  have hy : (b1 + 2 * b2) % 5 = Int.ofNat ((b1 + 2 * b2) % 5).toNat := (Int.toNat_of_nonneg h3).symm
  have hnat : ∀ m n : Nat, ((Int.ofNat m * Int.ofNat n) % 5).toNat = (m * n) % 5 := by
    intro m n; rfl
  rw [hx, hy]; exact hnat _ _

theorem mul_p5_of_phi_zero (z : Zi) (h : phi z = 0) : p5 * divP5 z = z := by
  have hm : (z.re + 2 * z.im) % 5 = 0 := by
    have hv : (phi z).val = 0 := congrArg Fin.val h
    simp only [phi] at hv
    have h1 : 0 ≤ (z.re + 2 * z.im) % 5 := Int.emod_nonneg _ (by decide)
    omega
  cases z with
  | mk a b =>
    have hq : 5 ∣ (a + 2 * b) := Int.dvd_of_emod_eq_zero hm
    rcases hq with ⟨k, hk⟩
    have h1 : (2 * a - b) / 5 = 2 * k - b := by omega
    have h2 : (a + 2 * b) / 5 = k := by omega
    change (⟨2 * ((2 * a - b) / 5) - (-1) * ((a + 2 * b) / 5),
             2 * ((a + 2 * b) / 5) + (-1) * ((2 * a - b) / 5)⟩ : Zi) = ⟨a, b⟩
    rw [h1, h2]; congr 1 <;> omega

theorem norm_divP5_lt (z : Zi) (h : phi z = 0) (hne : z ≠ 0) : norm (divP5 z) < norm z := by
  have hm : (z.re + 2 * z.im) % 5 = 0 := by
    have hv : (phi z).val = 0 := congrArg Fin.val h
    simp only [phi] at hv
    have h1 : 0 ≤ (z.re + 2 * z.im) % 5 := Int.emod_nonneg _ (by decide)
    omega
  cases z with
  | mk a b =>
    have hnz : a ≠ 0 ∨ b ≠ 0 := by
      by_cases ha : a = 0
      · right; intro hb; exact hne (by simp [ha, hb]; rfl)
      · exact Or.inl ha
    have hpos : 0 < a * a + b * b := by
      rcases hnz with ha | hb
      · have := int_sq_pos a ha; have := int_sq_nonneg b; omega
      · have := int_sq_nonneg a; have := int_sq_pos b hb; omega
    have hq : 5 ∣ (a + 2 * b) := Int.dvd_of_emod_eq_zero hm
    rcases hq with ⟨k, hk⟩
    have hdiv1 : (2 * a - b) / 5 = 2 * k - b := by omega
    have hdiv2 : (a + 2 * b) / 5 = k := by omega
    simp only [norm, divP5, hdiv1, hdiv2]
    have ha_eq : a = 5 * k - 2 * b := by omega
    have hsq : 5 * ((2 * k - b) * (2 * k - b) + k * k) = a * a + b * b := by
      rw [ha_eq]
      have e1 : (2 * k - b) * (2 * k - b) = 4 * (k * k) - 4 * (k * b) + b * b := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b (2 * k)]
        have t : (2 * k) * (2 * k) = 4 * (k * k) := by
          rw [Int.mul_assoc, Int.mul_left_comm k 2, ← Int.mul_assoc]; omega
        have u : 2 * k * b = 2 * (k * b) := Int.mul_assoc 2 k b
        rw [t, u]; omega
      have e2 : (5 * k - 2 * b) * (5 * k - 2 * b) = 25 * (k * k) - 20 * (k * b) + 4 * (b * b) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (2 * b) (5 * k)]
        have t1 : (5 * k) * (5 * k) = 25 * (k * k) := by
          rw [Int.mul_assoc, Int.mul_left_comm k 5, ← Int.mul_assoc]; omega
        have t2 : (5 * k) * (2 * b) = 10 * (k * b) := by
          rw [Int.mul_assoc, Int.mul_left_comm k 2, ← Int.mul_assoc, Int.mul_assoc]; omega
        have t3 : (2 * b) * (2 * b) = 4 * (b * b) := by
          rw [Int.mul_assoc, Int.mul_left_comm b 2, ← Int.mul_assoc]; omega
        rw [t1, t2, t3]; omega
      rw [e1, e2]; omega
    omega

/-- Elementary prime descent over `Z[i]` for `(2 - i)`. Zero `Classical.choice`. -/
theorem primeDescentTriple (N : Nat) :
    ∀ m1 m2 m3 : Zi, norm m1 + norm m2 + norm m3 ≤ N →
    (m1 ≠ 0 ∨ m2 ≠ 0 ∨ m3 ≠ 0) →
    ∃ g u1 u2 u3 : Zi, g ≠ 0 ∧
      g * u1 = m1 ∧ g * u2 = m2 ∧ g * u3 = m3 ∧
      (phi u1 ≠ 0 ∨ phi u2 ≠ 0 ∨ phi u3 ≠ 0) := by
  induction N with
  | zero =>
    intro m1 m2 m3 hle hne
    rcases hne with h | h | h
    · exact False.elim (h ((norm_eq_zero_iff m1).mp (by omega)))
    · exact False.elim (h ((norm_eq_zero_iff m2).mp (by omega)))
    · exact False.elim (h ((norm_eq_zero_iff m3).mp (by omega)))
  | succ N ih =>
    intro m1 m2 m3 hle hne
    by_cases h1 : phi m1 = 0
    · by_cases h2 : phi m2 = 0
      · by_cases h3 : phi m3 = 0
        · have e1 := mul_p5_of_phi_zero m1 h1
          have e2 := mul_p5_of_phi_zero m2 h2
          have e3 := mul_p5_of_phi_zero m3 h3
          have hd_ne : divP5 m1 ≠ 0 ∨ divP5 m2 ≠ 0 ∨ divP5 m3 ≠ 0 := by
            rcases hne with h | h | h
            · left; intro hz; rw [hz, mul_zero] at e1; exact h e1.symm
            · right; left; intro hz; rw [hz, mul_zero] at e2; exact h e2.symm
            · right; right; intro hz; rw [hz, mul_zero] at e3; exact h e3.symm
          have hlt : norm (divP5 m1) + norm (divP5 m2) + norm (divP5 m3) ≤ N := by
            have l1 : norm (divP5 m1) ≤ norm m1 := by
              by_cases hz : m1 = 0; · subst hz; decide
              · exact Nat.le_of_lt (norm_divP5_lt m1 h1 hz)
            have l2 : norm (divP5 m2) ≤ norm m2 := by
              by_cases hz : m2 = 0; · subst hz; decide
              · exact Nat.le_of_lt (norm_divP5_lt m2 h2 hz)
            have l3 : norm (divP5 m3) ≤ norm m3 := by
              by_cases hz : m3 = 0; · subst hz; decide
              · exact Nat.le_of_lt (norm_divP5_lt m3 h3 hz)
            rcases hne with h | h | h
            · have s := norm_divP5_lt m1 h1 h; omega
            · have s := norm_divP5_lt m2 h2 h; omega
            · have s := norm_divP5_lt m3 h3 h; omega
          obtain ⟨g, u1, u2, u3, hg, gu1, gu2, gu3, hu⟩ := ih (divP5 m1) (divP5 m2) (divP5 m3) hlt hd_ne
          refine ⟨p5 * g, u1, u2, u3, ?_, ?_, ?_, ?_, hu⟩
          · intro hz
            rcases mul_eq_zero_iff p5 g hz with hp | hg0
            · exact (by decide : p5 ≠ 0) hp
            · exact hg hg0
          · rw [mul_assoc, gu1, e1]
          · rw [mul_assoc, gu2, e2]
          · rw [mul_assoc, gu3, e3]
        · exact ⟨1, m1, m2, m3, by decide, one_mul m1, one_mul m2, one_mul m3, Or.inr (Or.inr h3)⟩
      · exact ⟨1, m1, m2, m3, by decide, one_mul m1, one_mul m2, one_mul m3, Or.inr (Or.inl h2)⟩
    · exact ⟨1, m1, m2, m3, by decide, one_mul m1, one_mul m2, one_mul m3, Or.inl h1⟩

end Zi

/-- Any commutative ring `R` equipped with a ring homomorphism `ofZi : Z[i] → R`
    and an element `zeta8 : R` such that `{1, zeta8}` is `Z[i]`-linearly
    independent (in particular `R = C` with `zeta8 = exp(i pi / 4)`). -/
structure Cyclo8Ring (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  zeta8 : R
  ofZi : Zi → R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  ofZi_zero : ofZi 0 = zero
  ofZi_one : ofZi 1 = one
  ofZi_add : ∀ u v, ofZi (u + v) = add (ofZi u) (ofZi v)
  ofZi_neg : ∀ u, ofZi (-u) = neg (ofZi u)
  ofZi_mul : ∀ u v, ofZi (u * v) = mul (ofZi u) (ofZi v)
  zeta8_sq : mul zeta8 zeta8 = ofZi Zi.I
  indep_zeta8 : ∀ u v : Zi, add (ofZi u) (mul zeta8 (ofZi v)) = zero → u = 0 ∧ v = 0

namespace Cyclo8Ring

variable {R : Type} (C : Cyclo8Ring R)

theorem zero_add (a : R) : C.add C.zero a = a := by
  rw [C.add_comm, C.add_zero]

theorem add_mul (a b c : R) : C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.mul_add, C.mul_comm c a, C.mul_comm c b]

theorem mul_zero (a : R) : C.mul a C.zero = C.zero := by
  have h1 : C.add (C.mul a C.zero) (C.mul a C.zero) = C.mul a C.zero := by
    rw [← C.mul_add, C.add_zero]
  have h2 := congrArg (fun x => C.add x (C.neg (C.mul a C.zero))) h1
  rw [C.add_assoc, C.add_neg, C.add_zero] at h2
  exact h2

theorem zero_mul (a : R) : C.mul C.zero a = C.zero := by
  rw [C.mul_comm, C.mul_zero]

theorem eq_zero_of_eq (a b : R) (h : a = b) : C.add a (C.neg b) = C.zero := by
  rw [h, C.add_neg]

theorem indep_eq {u1 v1 u2 v2 : Zi}
    (h : C.add (C.ofZi u1) (C.mul C.zeta8 (C.ofZi v1)) =
         C.add (C.ofZi u2) (C.mul C.zeta8 (C.ofZi v2))) :
    u1 = u2 ∧ v1 = v2 := by
  have h0 : C.add (C.add (C.ofZi u1) (C.mul C.zeta8 (C.ofZi v1)))
                  (C.neg (C.add (C.ofZi u2) (C.mul C.zeta8 (C.ofZi v2)))) = C.zero :=
    C.eq_zero_of_eq _ _ h
  have huniq : ∀ p q : R, C.add p q = C.zero → C.neg p = q := by
    intro p q hpq
    calc C.neg p = C.add (C.neg p) C.zero := (C.add_zero _).symm
      _ = C.add (C.neg p) (C.add p q) := by rw [hpq]
      _ = C.add (C.add (C.neg p) p) q := (C.add_assoc _ _ _).symm
      _ = C.add C.zero q := by rw [C.add_comm (C.neg p) p, C.add_neg]
      _ = q := C.zero_add q
  have hneg : ∀ x y : R, C.neg (C.add x y) = C.add (C.neg x) (C.neg y) := by
    intro x y
    apply huniq
    rw [C.add_assoc, C.add_comm y, C.add_assoc, ← C.add_assoc x (C.neg x),
        C.add_neg, C.zero_add, C.add_comm (C.neg y), C.add_neg]
  have hnmul : ∀ x y : R, C.neg (C.mul x y) = C.mul x (C.neg y) := by
    intro x y
    apply huniq
    rw [← C.mul_add, C.add_neg, C.mul_zero]
  rw [hneg, hnmul, ← C.ofZi_neg, ← C.ofZi_neg] at h0
  have hrearr : C.add (C.ofZi (u1 + (-u2))) (C.mul C.zeta8 (C.ofZi (v1 + (-v2)))) = C.zero := by
    rw [C.ofZi_add, C.ofZi_add, C.mul_add]
    calc C.add (C.add (C.ofZi u1) (C.ofZi (-u2)))
               (C.add (C.mul C.zeta8 (C.ofZi v1)) (C.mul C.zeta8 (C.ofZi (-v2))))
        = C.add (C.add (C.ofZi u1) (C.mul C.zeta8 (C.ofZi v1)))
                (C.add (C.ofZi (-u2)) (C.mul C.zeta8 (C.ofZi (-v2)))) := by
            rw [C.add_assoc, C.add_assoc, ← C.add_assoc (C.ofZi (-u2)),
                C.add_comm (C.ofZi (-u2)) (C.mul C.zeta8 (C.ofZi v1)),
                C.add_assoc (C.mul C.zeta8 (C.ofZi v1))]
      _ = C.zero := h0
  obtain ⟨hu, hv⟩ := C.indep_zeta8 _ _ hrearr
  constructor
  · cases u1 with | mk a1 a2 =>
    cases u2 with | mk b1 b2 =>
    have h1 : a1 + -b1 = 0 := congrArg Zi.re hu
    have h2 : a2 + -b2 = 0 := congrArg Zi.im hu
    congr 1 <;> omega
  · cases v1 with | mk a1 a2 =>
    cases v2 with | mk b1 b2 =>
    have h1 : a1 + -b1 = 0 := congrArg Zi.re hv
    have h2 : a2 + -b2 = 0 := congrArg Zi.im hv
    congr 1 <;> omega

end Cyclo8Ring

def det2 (a b c d : Zi) : Zi := a * d - b * c

def det3 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Zi) : Zi :=
  a1 * det2 b2 b3 c2 c3 - a2 * det2 b1 b3 c1 c3 + a3 * det2 b1 b2 c1 c2

private theorem perm3 (u v w : Zi) : u * v * w = w * v * u := by
  rw [Zi.mul_comm (u * v) w, Zi.mul_comm u v, Zi.mul_assoc, Zi.mul_comm v u, ← Zi.mul_assoc]

private theorem perm3r (a b c : Zi) : a * (b * c) = c * a * b := by
  rw [Zi.mul_comm b c, ← Zi.mul_assoc, Zi.mul_comm a c, Zi.mul_assoc, Zi.mul_comm a b, ← Zi.mul_assoc]

private theorem perm3r' (a b c : Zi) : a * (b * c) = c * b * a := by
  rw [Zi.mul_comm a (b * c), Zi.mul_comm b c]

private theorem d2_antisym (p1 p2 q1 q2 : Zi) : det2 p1 p2 q1 q2 = -(det2 q1 q2 p1 p2) := by
  simp only [det2]
  rw [Zi.mul_comm q1 p2, Zi.mul_comm q2 p1]
  cases (p1 * q2) with | mk a1 a2 =>
  cases (p2 * q1) with | mk b1 b2 =>
  change (⟨a1 - b1, a2 - b2⟩ : Zi) = ⟨-(b1 - a1), -(b2 - a2)⟩; congr 1 <;> omega

private theorem det3_col1 (p1 p2 p3 q1 q2 q3 r1 r2 r3 : Zi) :
    det3 p1 p2 p3 q1 q2 q3 r1 r2 r3 =
    p1 * det2 q2 q3 r2 r3 - q1 * det2 p2 p3 r2 r3 + r1 * det2 p2 p3 q2 q3 := by
  simp only [det3, det2, Zi.mul_sub]
  have e1 : p2 * (q1 * r3) = q1 * (p2 * r3) := by rw [← Zi.mul_assoc, Zi.mul_comm p2 q1, Zi.mul_assoc]
  have e2 : p2 * (q3 * r1) = r1 * (p2 * q3) := by rw [Zi.mul_comm q3 r1, ← Zi.mul_assoc, Zi.mul_comm p2 r1, Zi.mul_assoc]
  have e3 : p3 * (q1 * r2) = q1 * (p3 * r2) := by rw [← Zi.mul_assoc, Zi.mul_comm p3 q1, Zi.mul_assoc]
  have e4 : p3 * (q2 * r1) = r1 * (p3 * q2) := by rw [Zi.mul_comm q2 r1, ← Zi.mul_assoc, Zi.mul_comm p3 r1, Zi.mul_assoc]
  rw [e1, e2, e3, e4]
  cases (p1 * (q2 * r3)) with | mk a1 a2 =>
  cases (p1 * (q3 * r2)) with | mk b1 b2 =>
  cases (q1 * (p2 * r3)) with | mk c1 c2 =>
  cases (r1 * (p2 * q3)) with | mk d1 d2 =>
  cases (q1 * (p3 * r2)) with | mk f1 f2 =>
  cases (r1 * (p3 * q2)) with | mk g1 g2 =>
  change (⟨(a1 - b1) - (c1 - d1) + (f1 - g1), (a2 - b2) - (c2 - d2) + (f2 - g2)⟩ : Zi) =
         ⟨(a1 - b1) - (c1 - f1) + (d1 - g1), (a2 - b2) - (c2 - f2) + (d2 - g2)⟩
  congr 1 <;> omega

private theorem det3_col2 (p1 p2 p3 q1 q2 q3 r1 r2 r3 : Zi) :
    det3 p1 p2 p3 q1 q2 q3 r1 r2 r3 =
    -(p2 * det2 q1 q3 r1 r3) + q2 * det2 p1 p3 r1 r3 - r2 * det2 p1 p3 q1 q3 := by
  simp only [det3, det2, Zi.mul_sub]
  have e1 : p1 * (q2 * r3) = q2 * (p1 * r3) := by rw [← Zi.mul_assoc, Zi.mul_comm p1 q2, Zi.mul_assoc]
  have e2 : p1 * (q3 * r2) = r2 * (p1 * q3) := by rw [Zi.mul_comm q3 r2, ← Zi.mul_assoc, Zi.mul_comm p1 r2, Zi.mul_assoc]
  have e3 : p3 * (q1 * r2) = r2 * (p3 * q1) := by rw [Zi.mul_comm q1 r2, ← Zi.mul_assoc, Zi.mul_comm p3 r2, Zi.mul_assoc]
  have e4 : p3 * (q2 * r1) = q2 * (p3 * r1) := by rw [← Zi.mul_assoc, Zi.mul_comm p3 q2, Zi.mul_assoc]
  rw [e1, e2, e3, e4]
  cases (q2 * (p1 * r3)) with | mk a1 a2 =>
  cases (r2 * (p1 * q3)) with | mk b1 b2 =>
  cases (p2 * (q1 * r3)) with | mk c1 c2 =>
  cases (p2 * (q3 * r1)) with | mk d1 d2 =>
  cases (r2 * (p3 * q1)) with | mk f1 f2 =>
  cases (q2 * (p3 * r1)) with | mk g1 g2 =>
  change (⟨(a1 - b1) - (c1 - d1) + (f1 - g1), (a2 - b2) - (c2 - d2) + (f2 - g2)⟩ : Zi) =
         ⟨-(c1 - d1) + (a1 - g1) - (b1 - f1), -(c2 - d2) + (a2 - g2) - (b2 - f2)⟩
  congr 1 <;> omega

private theorem det3_col3 (p1 p2 p3 q1 q2 q3 r1 r2 r3 : Zi) :
    det3 p1 p2 p3 q1 q2 q3 r1 r2 r3 =
    p3 * det2 q1 q2 r1 r2 - q3 * det2 p1 p2 r1 r2 + r3 * det2 p1 p2 q1 q2 := by
  simp only [det3, det2, Zi.mul_sub]
  have e1 : p1 * (q2 * r3) = r3 * (p1 * q2) := by rw [Zi.mul_comm q2 r3, ← Zi.mul_assoc, Zi.mul_comm p1 r3, Zi.mul_assoc]
  have e2 : p1 * (q3 * r2) = q3 * (p1 * r2) := by rw [← Zi.mul_assoc, Zi.mul_comm p1 q3, Zi.mul_assoc]
  have e3 : p2 * (q1 * r3) = r3 * (p2 * q1) := by rw [Zi.mul_comm q1 r3, ← Zi.mul_assoc, Zi.mul_comm p2 r3, Zi.mul_assoc]
  have e4 : p2 * (q3 * r1) = q3 * (p2 * r1) := by rw [← Zi.mul_assoc, Zi.mul_comm p2 q3, Zi.mul_assoc]
  rw [e1, e2, e3, e4]
  cases (r3 * (p1 * q2)) with | mk a1 a2 =>
  cases (q3 * (p1 * r2)) with | mk b1 b2 =>
  cases (r3 * (p2 * q1)) with | mk c1 c2 =>
  cases (q3 * (p2 * r1)) with | mk d1 d2 =>
  cases (p3 * (q1 * r2)) with | mk f1 f2 =>
  cases (p3 * (q2 * r1)) with | mk g1 g2 =>
  change (⟨(a1 - b1) - (c1 - d1) + (f1 - g1), (a2 - b2) - (c2 - d2) + (f2 - g2)⟩ : Zi) =
         ⟨(f1 - g1) - (b1 - d1) + (a1 - c1), (f2 - g2) - (b2 - d2) + (a2 - c2)⟩
  congr 1 <;> omega

private theorem det3_row2 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Zi) :
    det3 a1 a2 a3 b1 b2 b3 c1 c2 c3 =
    -(b1 * det2 a2 a3 c2 c3) + b2 * det2 a1 a3 c1 c3 - b3 * det2 a1 a2 c1 c2 := by
  rw [det3_col1]; simp only [det2, Zi.mul_sub]
  have e1 : a1 * (b2 * c3) = b2 * (a1 * c3) := by rw [← Zi.mul_assoc, Zi.mul_comm a1 b2, Zi.mul_assoc]
  have e2 : a1 * (b3 * c2) = b3 * (a1 * c2) := by rw [← Zi.mul_assoc, Zi.mul_comm a1 b3, Zi.mul_assoc]
  have e3 : c1 * (a2 * b3) = b3 * (a2 * c1) := by rw [Zi.mul_comm a2 b3, ← Zi.mul_assoc, Zi.mul_comm c1 b3, Zi.mul_assoc, Zi.mul_comm c1 a2]
  have e4 : c1 * (a3 * b2) = b2 * (a3 * c1) := by rw [Zi.mul_comm a3 b2, ← Zi.mul_assoc, Zi.mul_comm c1 b2, Zi.mul_assoc, Zi.mul_comm c1 a3]
  rw [e1, e2, e3, e4]
  cases (b2 * (a1 * c3)) with | mk u1 u2 =>
  cases (b3 * (a1 * c2)) with | mk v1 v2 =>
  cases (b1 * (a2 * c3)) with | mk w1 w2 =>
  cases (b1 * (a3 * c2)) with | mk x1 x2 =>
  cases (b3 * (a2 * c1)) with | mk y1 y2 =>
  cases (b2 * (a3 * c1)) with | mk z1 z2 =>
  change (⟨(u1 - v1) - (w1 - x1) + (y1 - z1), (u2 - v2) - (w2 - x2) + (y2 - z2)⟩ : Zi) =
         ⟨-(w1 - x1) + (u1 - z1) - (v1 - y1), -(w2 - x2) + (u2 - z2) - (v2 - y2)⟩
  congr 1 <;> omega

private theorem det3_row3 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Zi) :
    det3 a1 a2 a3 b1 b2 b3 c1 c2 c3 =
    c1 * det2 a2 a3 b2 b3 - c2 * det2 a1 a3 b1 b3 + c3 * det2 a1 a2 b1 b2 := by
  rw [det3_col1]; simp only [det2, Zi.mul_sub]
  have e1 : a1 * (b2 * c3) = c3 * (a1 * b2) := by rw [Zi.mul_comm b2 c3, ← Zi.mul_assoc, Zi.mul_comm a1 c3, Zi.mul_assoc]
  have e2 : a1 * (b3 * c2) = c2 * (a1 * b3) := by rw [Zi.mul_comm b3 c2, ← Zi.mul_assoc, Zi.mul_comm a1 c2, Zi.mul_assoc]
  have e3 : b1 * (a2 * c3) = c3 * (a2 * b1) := by rw [Zi.mul_comm a2 c3, ← Zi.mul_assoc, Zi.mul_comm b1 c3, Zi.mul_assoc, Zi.mul_comm b1 a2]
  have e4 : b1 * (a3 * c2) = c2 * (a3 * b1) := by rw [Zi.mul_comm a3 c2, ← Zi.mul_assoc, Zi.mul_comm b1 c2, Zi.mul_assoc, Zi.mul_comm b1 a3]
  rw [e1, e2, e3, e4]
  cases (c3 * (a1 * b2)) with | mk u1 u2 =>
  cases (c2 * (a1 * b3)) with | mk v1 v2 =>
  cases (c3 * (a2 * b1)) with | mk w1 w2 =>
  cases (c2 * (a3 * b1)) with | mk x1 x2 =>
  cases (c1 * (a2 * b3)) with | mk y1 y2 =>
  cases (c1 * (a3 * b2)) with | mk z1 z2 =>
  change (⟨(u1 - v1) - (w1 - x1) + (y1 - z1), (u2 - v2) - (w2 - x2) + (y2 - z2)⟩ : Zi) =
         ⟨(y1 - z1) - (v1 - x1) + (u1 - w1), (y2 - z2) - (v2 - x2) + (u2 - w2)⟩
  congr 1 <;> omega

theorem det3_row_expand (a1 a2 a3 b1 b2 b3 c1 c2 c3 x1 x2 x3 : Zi) :
    let D := det3 a1 a2 a3 b1 b2 b3 c1 c2 c3
    let l1 := det3 x1 x2 x3 b1 b2 b3 c1 c2 c3
    let l2 := det3 a1 a2 a3 x1 x2 x3 c1 c2 c3
    let l3 := det3 a1 a2 a3 b1 b2 b3 x1 x2 x3
    (l1 * a1 + l2 * b1 + l3 * c1 = D * x1) ∧
    (l1 * a2 + l2 * b2 + l3 * c2 = D * x2) ∧
    (l1 * a3 + l2 * b3 + l3 * c3 = D * x3) := by
  intro D l1 l2 l3
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [D, l1, l2, l3]
    rw [det3_col1 x1, det3_col1 a1 a2 a3 x1, det3_col1 a1 a2 a3 b1 b2 b3 x1, det3_col1 a1]
    simp only [Zi.add_mul, Zi.sub_mul]
    rw [perm3 x1 _ a1, perm3 a1 _ b1, perm3 x1 _ b1, perm3 b1 _ c1, perm3 x1 _ c1]
    have m5 : a1 * det2 b2 b3 x2 x3 * c1 = -(c1 * det2 x2 x3 b2 b3 * a1) := by
      rw [d2_antisym b2 b3 x2 x3, Zi.mul_neg, Zi.neg_mul, perm3]
    rw [m5]
    cases (a1 * det2 b2 b3 c2 c3 * x1) with | mk p1 p2 =>
    cases (b1 * det2 x2 x3 c2 c3 * a1) with | mk q1 q2 =>
    cases (c1 * det2 x2 x3 b2 b3 * a1) with | mk r1 r2 =>
    cases (b1 * det2 a2 a3 c2 c3 * x1) with | mk s1 s2 =>
    cases (c1 * det2 a2 a3 x2 x3 * b1) with | mk t1 t2 =>
    cases (c1 * det2 a2 a3 b2 b3 * x1) with | mk u1 u2 =>
    change (⟨((p1 - q1 + r1) + (q1 - s1 + t1)) + (-r1 - t1 + u1),
             ((p2 - q2 + r2) + (q2 - s2 + t2)) + (-r2 - t2 + u2)⟩ : Zi) =
           ⟨p1 - s1 + u1, p2 - s2 + u2⟩
    congr 1 <;> omega
  · dsimp only [D, l1, l2, l3]
    rw [det3_col2 x1, det3_col2 a1 a2 a3 x1, det3_col2 a1 a2 a3 b1 b2 b3 x1, det3_col2 a1]
    simp only [Zi.add_mul, Zi.sub_mul, Zi.neg_mul]
    rw [perm3 x2 _ a2, perm3 a2 _ b2, perm3 x2 _ b2, perm3 b2 _ c2, perm3 x2 _ c2]
    have m5 : a2 * det2 b1 b3 x1 x3 * c2 = -(c2 * det2 x1 x3 b1 b3 * a2) := by
      rw [d2_antisym b1 b3 x1 x3, Zi.mul_neg, Zi.neg_mul, perm3]
    rw [m5]
    cases (a2 * det2 b1 b3 c1 c3 * x2) with | mk p1 p2 =>
    cases (b2 * det2 x1 x3 c1 c3 * a2) with | mk q1 q2 =>
    cases (c2 * det2 x1 x3 b1 b3 * a2) with | mk r1 r2 =>
    cases (b2 * det2 a1 a3 c1 c3 * x2) with | mk s1 s2 =>
    cases (c2 * det2 a1 a3 x1 x3 * b2) with | mk t1 t2 =>
    cases (c2 * det2 a1 a3 b1 b3 * x2) with | mk u1 u2 =>
    change (⟨((-p1 + q1 - r1) + (-q1 + s1 - t1)) + (-(-r1) + t1 - u1),
             ((-p2 + q2 - r2) + (-q2 + s2 - t2)) + (-(-r2) + t2 - u2)⟩ : Zi) =
           ⟨-p1 + s1 - u1, -p2 + s2 - u2⟩
    congr 1 <;> omega
  · dsimp only [D, l1, l2, l3]
    rw [det3_col3 x1, det3_col3 a1 a2 a3 x1, det3_col3 a1 a2 a3 b1 b2 b3 x1, det3_col3 a1]
    simp only [Zi.add_mul, Zi.sub_mul]
    rw [perm3 x3 _ a3, perm3 a3 _ b3, perm3 x3 _ b3, perm3 b3 _ c3, perm3 x3 _ c3]
    have m5 : a3 * det2 b1 b2 x1 x2 * c3 = -(c3 * det2 x1 x2 b1 b2 * a3) := by
      rw [d2_antisym b1 b2 x1 x2, Zi.mul_neg, Zi.neg_mul, perm3]
    rw [m5]
    cases (a3 * det2 b1 b2 c1 c2 * x3) with | mk p1 p2 =>
    cases (b3 * det2 x1 x2 c1 c2 * a3) with | mk q1 q2 =>
    cases (c3 * det2 x1 x2 b1 b2 * a3) with | mk r1 r2 =>
    cases (b3 * det2 a1 a2 c1 c2 * x3) with | mk s1 s2 =>
    cases (c3 * det2 a1 a2 x1 x2 * b3) with | mk t1 t2 =>
    cases (c3 * det2 a1 a2 b1 b2 * x3) with | mk u1 u2 =>
    change (⟨((p1 - q1 + r1) + (q1 - s1 + t1)) + (-r1 - t1 + u1),
             ((p2 - q2 + r2) + (q2 - s2 + t2)) + (-r2 - t2 + u2)⟩ : Zi) =
           ⟨p1 - s1 + u1, p2 - s2 + u2⟩
    congr 1 <;> omega

theorem det3_adj_transpose (a1 a2 a3 b1 b2 b3 c1 c2 c3 x1 x2 x3 y1 y2 y3 : Zi) :
    det3 y1 a2 a3 y2 b2 b3 y3 c2 c3 * x1 +
    det3 a1 y1 a3 b1 y2 b3 c1 y3 c3 * x2 +
    det3 a1 a2 y1 b1 b2 y2 c1 c2 y3 * x3 =
    det3 x1 x2 x3 b1 b2 b3 c1 c2 c3 * y1 +
    det3 a1 a2 a3 x1 x2 x3 c1 c2 c3 * y2 +
    det3 a1 a2 a3 b1 b2 b3 x1 x2 x3 * y3 := by
  rw [det3_col1 y1, det3_col2 a1, det3_col3 a1]
  rw [show det3 x1 x2 x3 b1 b2 b3 c1 c2 c3 =
        x1 * det2 b2 b3 c2 c3 - x2 * det2 b1 b3 c1 c3 + x3 * det2 b1 b2 c1 c2 from rfl]
  rw [det3_row2 a1 a2 a3 x1 x2 x3 c1 c2 c3, det3_row3 a1 a2 a3 b1 b2 b3 x1 x2 x3]
  simp only [Zi.add_mul, Zi.sub_mul, Zi.neg_mul]
  rw [perm3 y1 _ x1, perm3 y2 _ x1, perm3 y3 _ x1,
      perm3 y1 _ x2, perm3 y2 _ x2, perm3 y3 _ x2,
      perm3 y1 _ x3, perm3 y2 _ x3, perm3 y3 _ x3]
  cases (x1 * det2 b2 b3 c2 c3 * y1) with | mk a1' a2' =>
  cases (x1 * det2 a2 a3 c2 c3 * y2) with | mk b1' b2' =>
  cases (x1 * det2 a2 a3 b2 b3 * y3) with | mk c1' c2' =>
  cases (x2 * det2 b1 b3 c1 c3 * y1) with | mk d1' d2' =>
  cases (x2 * det2 a1 a3 c1 c3 * y2) with | mk e1' e2' =>
  cases (x2 * det2 a1 a3 b1 b3 * y3) with | mk f1' f2' =>
  cases (x3 * det2 b1 b2 c1 c2 * y1) with | mk g1' g2' =>
  cases (x3 * det2 a1 a2 c1 c2 * y2) with | mk h1' h2' =>
  cases (x3 * det2 a1 a2 b1 b2 * y3) with | mk k1' k2' =>
  change (⟨((a1' - b1' + c1') + (-d1' + e1' - f1')) + (g1' - h1' + k1'),
           ((a2' - b2' + c2') + (-d2' + e2' - f2')) + (g2' - h2' + k2')⟩ : Zi) =
         ⟨((a1' - d1' + g1') + (-b1' + e1' - h1')) + (c1' - f1' + k1'),
          ((a2' - d2' + g2') + (-b2' + e2' - h2')) + (c2' - f2' + k2')⟩
  congr 1 <;> omega

theorem det2_row_expand (a1 a2 a3 b1 b2 b3 x1 x2 x3 : Zi)
    (hdet3 : det3 a1 a2 a3 b1 b2 b3 x1 x2 x3 = 0) :
    let D := det2 a1 a2 b1 b2
    let l1 := det2 x1 x2 b1 b2
    let l2 := det2 a1 a2 x1 x2
    (l1 * a1 + l2 * b1 = D * x1) ∧
    (l1 * a2 + l2 * b2 = D * x2) ∧
    (l1 * a3 + l2 * b3 = D * x3) := by
  intro D l1 l2
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [D, l1, l2, det2]
    simp only [Zi.sub_mul]
    rw [perm3 x1 b2 a1]
    have t2 : x2 * b1 * a1 = a1 * x2 * b1 := by rw [Zi.mul_comm (x2 * b1) a1, ← Zi.mul_assoc, Zi.mul_assoc]
    have t3 : a2 * x1 * b1 = a2 * b1 * x1 := by rw [Zi.mul_assoc, Zi.mul_comm x1 b1, ← Zi.mul_assoc]
    rw [t2, t3]
    cases (a1 * b2 * x1) with | mk u1 u2 =>
    cases (a1 * x2 * b1) with | mk v1 v2 =>
    cases (a2 * b1 * x1) with | mk w1 w2 =>
    change (⟨(u1 - v1) + (v1 - w1), (u2 - v2) + (v2 - w2)⟩ : Zi) = ⟨u1 - w1, u2 - w2⟩
    congr 1 <;> omega
  · dsimp only [D, l1, l2, det2]
    simp only [Zi.sub_mul]
    rw [perm3 x1 b2 a2, perm3 x2 b1 a2]
    have t2 : a2 * x1 * b2 = a2 * b2 * x1 := by rw [Zi.mul_assoc, Zi.mul_comm x1 b2, ← Zi.mul_assoc]
    have t4 : a1 * x2 * b2 = a1 * b2 * x2 := by rw [Zi.mul_assoc, Zi.mul_comm x2 b2, ← Zi.mul_assoc]
    rw [t2, t4]
    cases (a2 * b2 * x1) with | mk u1 u2 =>
    cases (a2 * b1 * x2) with | mk v1 v2 =>
    cases (a1 * b2 * x2) with | mk w1 w2 =>
    change (⟨(u1 - v1) + (w1 - u1), (u2 - v2) + (w2 - u2)⟩ : Zi) = ⟨w1 - v1, w2 - v2⟩
    congr 1 <;> omega
  · dsimp only [D, l1, l2]
    rw [det3_col3] at hdet3
    rw [d2_antisym x1 x2 b1 b2, Zi.neg_mul,
        Zi.mul_comm (det2 b1 b2 x1 x2) a3, Zi.mul_comm (det2 a1 a2 x1 x2) b3,
        Zi.mul_comm (det2 a1 a2 b1 b2) x3]
    generalize ha : a3 * det2 b1 b2 x1 x2 = U at hdet3 ⊢
    generalize hb : b3 * det2 a1 a2 x1 x2 = V at hdet3 ⊢
    generalize hc : x3 * det2 a1 a2 b1 b2 = W at hdet3 ⊢
    cases U with | mk u1 u2 =>
    cases V with | mk v1 v2 =>
    cases W with | mk w1 w2 =>
    have hre : u1 - v1 + w1 = 0 := congrArg Zi.re hdet3
    have him : u2 - v2 + w2 = 0 := congrArg Zi.im hdet3
    change (⟨-u1 + v1, -u2 + v2⟩ : Zi) = ⟨w1, w2⟩
    congr 1 <;> omega

theorem det2_adj_transpose (a1 a2 b1 b2 x1 x2 y1 y2 : Zi) :
    det2 y1 a2 y2 b2 * x1 + det2 a1 y1 b1 y2 * x2 =
    det2 x1 x2 b1 b2 * y1 + det2 a1 a2 x1 x2 * y2 := by
  simp only [det2, Zi.sub_mul]
  have e1 : y1 * b2 * x1 = x1 * b2 * y1 := perm3 y1 b2 x1
  have e2 : a2 * y2 * x1 = a2 * x1 * y2 := by rw [Zi.mul_assoc, Zi.mul_comm y2 x1, ← Zi.mul_assoc]
  have e3 : a1 * y2 * x2 = a1 * x2 * y2 := by rw [Zi.mul_assoc, Zi.mul_comm y2 x2, ← Zi.mul_assoc]
  have e4 : y1 * b1 * x2 = x2 * b1 * y1 := perm3 y1 b1 x2
  rw [e1, e2, e3, e4]
  cases (x1 * b2 * y1) with | mk u1 u2 =>
  cases (a2 * x1 * y2) with | mk v1 v2 =>
  cases (a1 * x2 * y2) with | mk w1 w2 =>
  cases (x2 * b1 * y1) with | mk z1 z2 =>
  change (⟨(u1 - v1) + (w1 - z1), (u2 - v2) + (w2 - z2)⟩ : Zi) =
         ⟨(u1 - z1) + (w1 - v1), (u2 - z2) + (w2 - v2)⟩
  congr 1 <;> omega

private theorem det3_swap23 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Zi) :
    det3 a1 a3 a2 b1 b3 b2 c1 c3 c2 = -(det3 a1 a2 a3 b1 b2 b3 c1 c2 c3) := by
  simp only [det3, det2, Zi.mul_sub]
  rw [Zi.mul_comm b3 c2, Zi.mul_comm b2 c3]
  cases (a1 * (c2 * b3)) with | mk u1 u2 =>
  cases (a1 * (c3 * b2)) with | mk v1 v2 =>
  cases (a3 * (b1 * c2)) with | mk w1 w2 =>
  cases (a3 * (b2 * c1)) with | mk x1 x2 =>
  cases (a2 * (b1 * c3)) with | mk y1 y2 =>
  cases (a2 * (b3 * c1)) with | mk z1 z2 =>
  change (⟨(u1 - v1) - (w1 - x1) + (y1 - z1), (u2 - v2) - (w2 - x2) + (y2 - z2)⟩ : Zi) =
         ⟨-((v1 - u1) - (y1 - z1) + (w1 - x1)), -((v2 - u2) - (y2 - z2) + (w2 - x2))⟩
  congr 1 <;> omega

private theorem det3_swap13 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Zi) :
    det3 a3 a2 a1 b3 b2 b1 c3 c2 c1 = -(det3 a1 a2 a3 b1 b2 b3 c1 c2 c3) := by
  simp only [det3, det2, Zi.mul_sub]
  rw [Zi.mul_comm b2 c1, Zi.mul_comm b1 c2, Zi.mul_comm b3 c1, Zi.mul_comm b1 c3,
      Zi.mul_comm b3 c2, Zi.mul_comm b2 c3]
  cases (a3 * (c1 * b2)) with | mk u1 u2 =>
  cases (a3 * (c2 * b1)) with | mk v1 v2 =>
  cases (a2 * (c1 * b3)) with | mk w1 w2 =>
  cases (a2 * (c3 * b1)) with | mk x1 x2 =>
  cases (a1 * (c2 * b3)) with | mk y1 y2 =>
  cases (a1 * (c3 * b2)) with | mk z1 z2 =>
  change (⟨(u1 - v1) - (w1 - x1) + (y1 - z1), (u2 - v2) - (w2 - x2) + (y2 - z2)⟩ : Zi) =
         ⟨-((z1 - y1) - (x1 - w1) + (v1 - u1)), -((z2 - y2) - (x2 - w2) + (v2 - u2))⟩
  congr 1 <;> omega

private theorem findSome?_none {α β : Type} {f : α → Option β} {xs : List α}
    (h : xs.findSome? f = none) : ∀ a ∈ xs, f a = none := by
  induction xs with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    intro a hm
    simp only [List.findSome?] at h
    cases hfx : f x with
    | some b => rw [hfx] at h; cases h
    | none =>
      rw [hfx] at h
      cases hm with
      | head => exact hfx
      | tail _ ht => exact ih h a ht

/-- Constructive linear elimination over ANY `Cyclo8Ring R` (zero `Classical.choice`,
    zero fractions): reduces any 3-term relation over `R` to exact `Z[i]` relations
    for both the even (`E`) and odd (`O`) Galois components. -/
theorem ring_to_zi_split {R : Type} (C : Cyclo8Ring R)
    (s1 s2 s3 E O : Fin 16 → Zi) (hE0 : E 0 = 1) (hO0 : O 0 = 0)
    (c1 c2 c3 : R)
    (hspan : ∀ x : Fin 16,
      C.add (C.add (C.mul c1 (C.ofZi (s1 x))) (C.mul c2 (C.ofZi (s2 x))))
            (C.mul c3 (C.ofZi (s3 x))) =
      C.add (C.ofZi (E x)) (C.mul C.zeta8 (C.ofZi (O x)))) :
    ∃ D A1 A2 A3 B1 B2 B3 : Zi, D ≠ 0 ∧
      (∀ x : Fin 16, A1 * s1 x + A2 * s2 x + A3 * s3 x = D * E x) ∧
      (∀ x : Fin 16, B1 * s1 x + B2 * s2 x + B3 * s3 x = D * O x) := by
  have swap4 : ∀ w x y z : R,
      C.add (C.add w x) (C.add y z) = C.add (C.add w y) (C.add x z) := by
    intro w x y z
    rw [C.add_assoc, C.add_assoc, ← C.add_assoc x, C.add_comm x y, C.add_assoc y]
  have mv : ∀ (u : Zi) (c : R) (v : Zi), C.mul (C.ofZi u) (C.mul c (C.ofZi v)) =
      C.mul c (C.ofZi (u * v)) := by
    intro u c v; rw [C.ofZi_mul, ← C.mul_assoc, C.mul_comm (C.ofZi u) c, C.mul_assoc]
  have stepEO : ∀ (u v w : Zi), C.mul (C.ofZi u) (C.add (C.ofZi v) (C.mul C.zeta8 (C.ofZi w))) =
      C.add (C.ofZi (u * v)) (C.mul C.zeta8 (C.ofZi (u * w))) := by
    intro u v w
    rw [C.mul_add, ← C.ofZi_mul, ← C.mul_assoc, C.mul_comm (C.ofZi u) C.zeta8,
        C.mul_assoc, ← C.ofZi_mul]
  -- Pull back a 3-row relation
  have pull3 : ∀ (D l1 l2 l3 : Zi) (p1 p2 p3 x : Fin 16),
      l1 * s1 p1 + l2 * s1 p2 + l3 * s1 p3 = D * s1 x →
      l1 * s2 p1 + l2 * s2 p2 + l3 * s2 p3 = D * s2 x →
      l1 * s3 p1 + l2 * s3 p2 + l3 * s3 p3 = D * s3 x →
      D * E x = l1 * E p1 + l2 * E p2 + l3 * E p3 ∧
      D * O x = l1 * O p1 + l2 * O p2 + l3 * O p3 := by
    intro D l1 l2 l3 p1 p2 p3 x h1 h2 h3
    have hR : C.mul (C.ofZi D) (C.add (C.ofZi (E x)) (C.mul C.zeta8 (C.ofZi (O x)))) =
        C.add (C.add (C.mul (C.ofZi l1) (C.add (C.ofZi (E p1)) (C.mul C.zeta8 (C.ofZi (O p1)))))
                     (C.mul (C.ofZi l2) (C.add (C.ofZi (E p2)) (C.mul C.zeta8 (C.ofZi (O p2))))))
              (C.mul (C.ofZi l3) (C.add (C.ofZi (E p3)) (C.mul C.zeta8 (C.ofZi (O p3))))) := by
      rw [← hspan x, ← hspan p1, ← hspan p2, ← hspan p3]
      simp only [C.mul_add, mv]
      rw [← h1, ← h2, ← h3]
      simp only [C.ofZi_add, C.mul_add]
      have tr3 : ∀ a1 a2 a3 b1 b2 b3 d1 d2 d3 : R,
          C.add (C.add (C.add (C.add a1 a2) a3) (C.add (C.add b1 b2) b3)) (C.add (C.add d1 d2) d3) =
          C.add (C.add (C.add (C.add a1 b1) d1) (C.add (C.add a2 b2) d2)) (C.add (C.add a3 b3) d3) := by
        intro a1 a2 a3 b1 b2 b3 d1 d2 d3
        rw [swap4 (C.add a1 a2) a3 (C.add b1 b2) b3, swap4 a1 a2 b1 b2]
        rw [swap4 (C.add (C.add a1 b1) (C.add a2 b2)) (C.add a3 b3) (C.add d1 d2) d3]
        rw [swap4 (C.add a1 b1) (C.add a2 b2) d1 d2]
      exact tr3 _ _ _ _ _ _ _ _ _
    rw [stepEO D, stepEO l1, stepEO l2, stepEO l3] at hR
    have rhs : C.add (C.add (C.add (C.ofZi (l1 * E p1)) (C.mul C.zeta8 (C.ofZi (l1 * O p1))))
                            (C.add (C.ofZi (l2 * E p2)) (C.mul C.zeta8 (C.ofZi (l2 * O p2)))))
                     (C.add (C.ofZi (l3 * E p3)) (C.mul C.zeta8 (C.ofZi (l3 * O p3)))) =
        C.add (C.ofZi (l1 * E p1 + l2 * E p2 + l3 * E p3))
              (C.mul C.zeta8 (C.ofZi (l1 * O p1 + l2 * O p2 + l3 * O p3))) := by
      simp only [C.ofZi_add, C.mul_add]
      rw [swap4 (C.ofZi (l1 * E p1)) _ (C.ofZi (l2 * E p2)) _]
      exact swap4 _ _ _ _
    rw [rhs] at hR
    exact C.indep_eq hR
  -- Pull back a 2-row relation
  have pull2 : ∀ (D l1 l2 : Zi) (p1 p2 x : Fin 16),
      l1 * s1 p1 + l2 * s1 p2 = D * s1 x →
      l1 * s2 p1 + l2 * s2 p2 = D * s2 x →
      l1 * s3 p1 + l2 * s3 p2 = D * s3 x →
      D * E x = l1 * E p1 + l2 * E p2 ∧ D * O x = l1 * O p1 + l2 * O p2 := by
    intro D l1 l2 p1 p2 x h1 h2 h3
    have hR := pull3 D l1 l2 0 p1 p2 p2 x
      (by rw [Zi.zero_mul, Zi.add_zero]; exact h1)
      (by rw [Zi.zero_mul, Zi.add_zero]; exact h2)
      (by rw [Zi.zero_mul, Zi.add_zero]; exact h3)
    simpa only [Zi.zero_mul, Zi.add_zero] using hR
  -- Pull back a 1-row relation
  have pull1 : ∀ (D l1 : Zi) (p1 x : Fin 16),
      l1 * s1 p1 = D * s1 x → l1 * s2 p1 = D * s2 x → l1 * s3 p1 = D * s3 x →
      D * E x = l1 * E p1 ∧ D * O x = l1 * O p1 := by
    intro D l1 p1 x h1 h2 h3
    have hR := pull2 D l1 0 p1 p1 x
      (by rw [Zi.zero_mul, Zi.add_zero]; exact h1)
      (by rw [Zi.zero_mul, Zi.add_zero]; exact h2)
      (by rw [Zi.zero_mul, Zi.add_zero]; exact h3)
    simpa only [Zi.zero_mul, Zi.add_zero] using hR
  -- Rank 3 check: search for a nonzero 3×3 minor
  let has3 : Option (Fin 16 × Fin 16 × Fin 16) :=
    (List.finRange 16).findSome? fun p1 =>
    (List.finRange 16).findSome? fun p2 =>
    (List.finRange 16).findSome? fun p3 =>
      if det3 (s1 p1) (s2 p1) (s3 p1) (s1 p2) (s2 p2) (s3 p2) (s1 p3) (s2 p3) (s3 p3) != 0
      then some (p1, p2, p3) else none
  cases h3 : has3 with
  | some triple =>
    rcases triple with ⟨p1, p2, p3⟩
    have hD : det3 (s1 p1) (s2 p1) (s3 p1) (s1 p2) (s2 p2) (s3 p2) (s1 p3) (s2 p3) (s3 p3) ≠ 0 := by
      rcases List.exists_of_findSome?_eq_some h3 with ⟨a, _, ha⟩
      rcases List.exists_of_findSome?_eq_some ha with ⟨b, _, hb⟩
      rcases List.exists_of_findSome?_eq_some hb with ⟨c, _, hc⟩
      split at hc
      · rename_i hne; injection hc with heq; cases heq; exact of_decide_eq_true hne
      · cases hc
    refine ⟨det3 (s1 p1) (s2 p1) (s3 p1) (s1 p2) (s2 p2) (s3 p2) (s1 p3) (s2 p3) (s3 p3),
            det3 (E p1) (s2 p1) (s3 p1) (E p2) (s2 p2) (s3 p2) (E p3) (s2 p3) (s3 p3),
            det3 (s1 p1) (E p1) (s3 p1) (s1 p2) (E p2) (s3 p2) (s1 p3) (E p3) (s3 p3),
            det3 (s1 p1) (s2 p1) (E p1) (s1 p2) (s2 p2) (E p2) (s1 p3) (s2 p3) (E p3),
            det3 (O p1) (s2 p1) (s3 p1) (O p2) (s2 p2) (s3 p2) (O p3) (s2 p3) (s3 p3),
            det3 (s1 p1) (O p1) (s3 p1) (s1 p2) (O p2) (s3 p2) (s1 p3) (O p3) (s3 p3),
            det3 (s1 p1) (s2 p1) (O p1) (s1 p2) (s2 p2) (O p2) (s1 p3) (s2 p3) (O p3),
            hD, ?_, ?_⟩
    · intro x
      have hexp := det3_row_expand (s1 p1) (s2 p1) (s3 p1) (s1 p2) (s2 p2) (s3 p2)
        (s1 p3) (s2 p3) (s3 p3) (s1 x) (s2 x) (s3 x)
      rw [(pull3 _ _ _ _ p1 p2 p3 x hexp.1 hexp.2.1 hexp.2.2).1]
      exact det3_adj_transpose (s1 p1) (s2 p1) (s3 p1) (s1 p2) (s2 p2) (s3 p2)
        (s1 p3) (s2 p3) (s3 p3) (s1 x) (s2 x) (s3 x) (E p1) (E p2) (E p3)
    · intro x
      have hexp := det3_row_expand (s1 p1) (s2 p1) (s3 p1) (s1 p2) (s2 p2) (s3 p2)
        (s1 p3) (s2 p3) (s3 p3) (s1 x) (s2 x) (s3 x)
      rw [(pull3 _ _ _ _ p1 p2 p3 x hexp.1 hexp.2.1 hexp.2.2).2]
      exact det3_adj_transpose (s1 p1) (s2 p1) (s3 p1) (s1 p2) (s2 p2) (s3 p2)
        (s1 p3) (s2 p3) (s3 p3) (s1 x) (s2 x) (s3 x) (O p1) (O p2) (O p3)
  | none =>
    -- All 3×3 minors vanish
    have hall3 : ∀ p1 p2 p3 : Fin 16,
        det3 (s1 p1) (s2 p1) (s3 p1) (s1 p2) (s2 p2) (s3 p2) (s1 p3) (s2 p3) (s3 p3) = 0 := by
      intro p1 p2 p3
      have h1 := findSome?_none h3 p1 (List.mem_finRange p1)
      have h2 := findSome?_none h1 p2 (List.mem_finRange p2)
      have h3' := findSome?_none h2 p3 (List.mem_finRange p3)
      by_cases hz : det3 (s1 p1) (s2 p1) (s3 p1) (s1 p2) (s2 p2) (s3 p2) (s1 p3) (s2 p3) (s3 p3) = 0
      · exact hz
      · have hb : (det3 (s1 p1) (s2 p1) (s3 p1) (s1 p2) (s2 p2) (s3 p2) (s1 p3) (s2 p3) (s3 p3) != 0) = true := by
          simp [bne, hz]
        simp [hb] at h3'
    -- Rank 2 helper for any column pair
    let has2_12 : Option (Fin 16 × Fin 16) :=
      (List.finRange 16).findSome? fun p1 =>
      (List.finRange 16).findSome? fun p2 =>
        if det2 (s1 p1) (s2 p1) (s1 p2) (s2 p2) != 0 then some (p1, p2) else none
    cases h12 : has2_12 with
    | some pair =>
      rcases pair with ⟨p1, p2⟩
      have hD : det2 (s1 p1) (s2 p1) (s1 p2) (s2 p2) ≠ 0 := by
        rcases List.exists_of_findSome?_eq_some h12 with ⟨a, _, ha⟩
        rcases List.exists_of_findSome?_eq_some ha with ⟨b, _, hb⟩
        split at hb
        · rename_i hne; injection hb with heq; cases heq; exact of_decide_eq_true hne
        · cases hb
      refine ⟨det2 (s1 p1) (s2 p1) (s1 p2) (s2 p2),
              det2 (E p1) (s2 p1) (E p2) (s2 p2), det2 (s1 p1) (E p1) (s1 p2) (E p2), 0,
              det2 (O p1) (s2 p1) (O p2) (s2 p2), det2 (s1 p1) (O p1) (s1 p2) (O p2), 0,
              hD, ?_, ?_⟩
      · intro x
        have hexp := det2_row_expand (s1 p1) (s2 p1) (s3 p1) (s1 p2) (s2 p2) (s3 p2)
          (s1 x) (s2 x) (s3 x) (hall3 p1 p2 x)
        rw [Zi.zero_mul, Zi.add_zero, (pull2 _ _ _ p1 p2 x hexp.1 hexp.2.1 hexp.2.2).1]
        exact det2_adj_transpose (s1 p1) (s2 p1) (s1 p2) (s2 p2) (s1 x) (s2 x) (E p1) (E p2)
      · intro x
        have hexp := det2_row_expand (s1 p1) (s2 p1) (s3 p1) (s1 p2) (s2 p2) (s3 p2)
          (s1 x) (s2 x) (s3 x) (hall3 p1 p2 x)
        rw [Zi.zero_mul, Zi.add_zero, (pull2 _ _ _ p1 p2 x hexp.1 hexp.2.1 hexp.2.2).2]
        exact det2_adj_transpose (s1 p1) (s2 p1) (s1 p2) (s2 p2) (s1 x) (s2 x) (O p1) (O p2)
    | none =>
      let has2_13 : Option (Fin 16 × Fin 16) :=
        (List.finRange 16).findSome? fun p1 =>
        (List.finRange 16).findSome? fun p2 =>
          if det2 (s1 p1) (s3 p1) (s1 p2) (s3 p2) != 0 then some (p1, p2) else none
      cases h13 : has2_13 with
      | some pair =>
        rcases pair with ⟨p1, p2⟩
        have hD : det2 (s1 p1) (s3 p1) (s1 p2) (s3 p2) ≠ 0 := by
          rcases List.exists_of_findSome?_eq_some h13 with ⟨a, _, ha⟩
          rcases List.exists_of_findSome?_eq_some ha with ⟨b, _, hb⟩
          split at hb
          · rename_i hne; injection hb with heq; cases heq; exact of_decide_eq_true hne
          · cases hb
        refine ⟨det2 (s1 p1) (s3 p1) (s1 p2) (s3 p2),
                det2 (E p1) (s3 p1) (E p2) (s3 p2), 0, det2 (s1 p1) (E p1) (s1 p2) (E p2),
                det2 (O p1) (s3 p1) (O p2) (s3 p2), 0, det2 (s1 p1) (O p1) (s1 p2) (O p2),
                hD, ?_, ?_⟩
        · intro x
          have h0 : det3 (s1 p1) (s3 p1) (s2 p1) (s1 p2) (s3 p2) (s2 p2) (s1 x) (s3 x) (s2 x) = 0 := by
            rw [det3_swap23, hall3 p1 p2 x]; rfl
          have hexp := det2_row_expand (s1 p1) (s3 p1) (s2 p1) (s1 p2) (s3 p2) (s2 p2)
            (s1 x) (s3 x) (s2 x) h0
          rw [Zi.zero_mul, Zi.add_zero, (pull2 _ _ _ p1 p2 x hexp.1 hexp.2.2 hexp.2.1).1]
          exact det2_adj_transpose (s1 p1) (s3 p1) (s1 p2) (s3 p2) (s1 x) (s3 x) (E p1) (E p2)
        · intro x
          have h0 : det3 (s1 p1) (s3 p1) (s2 p1) (s1 p2) (s3 p2) (s2 p2) (s1 x) (s3 x) (s2 x) = 0 := by
            rw [det3_swap23, hall3 p1 p2 x]; rfl
          have hexp := det2_row_expand (s1 p1) (s3 p1) (s2 p1) (s1 p2) (s3 p2) (s2 p2)
            (s1 x) (s3 x) (s2 x) h0
          rw [Zi.zero_mul, Zi.add_zero, (pull2 _ _ _ p1 p2 x hexp.1 hexp.2.2 hexp.2.1).2]
          exact det2_adj_transpose (s1 p1) (s3 p1) (s1 p2) (s3 p2) (s1 x) (s3 x) (O p1) (O p2)
      | none =>
        let has2_23 : Option (Fin 16 × Fin 16) :=
          (List.finRange 16).findSome? fun p1 =>
          (List.finRange 16).findSome? fun p2 =>
            if det2 (s2 p1) (s3 p1) (s2 p2) (s3 p2) != 0 then some (p1, p2) else none
        cases h23 : has2_23 with
        | some pair =>
          rcases pair with ⟨p1, p2⟩
          have hD : det2 (s2 p1) (s3 p1) (s2 p2) (s3 p2) ≠ 0 := by
            rcases List.exists_of_findSome?_eq_some h23 with ⟨a, _, ha⟩
            rcases List.exists_of_findSome?_eq_some ha with ⟨b, _, hb⟩
            split at hb
            · rename_i hne; injection hb with heq; cases heq; exact of_decide_eq_true hne
            · cases hb
          refine ⟨det2 (s2 p1) (s3 p1) (s2 p2) (s3 p2),
                  0, det2 (E p1) (s3 p1) (E p2) (s3 p2), det2 (s2 p1) (E p1) (s2 p2) (E p2),
                  0, det2 (O p1) (s3 p1) (O p2) (s3 p2), det2 (s2 p1) (O p1) (s2 p2) (O p2),
                  hD, ?_, ?_⟩
          · intro x
            have h0 : det3 (s3 p1) (s2 p1) (s1 p1) (s3 p2) (s2 p2) (s1 p2) (s3 x) (s2 x) (s1 x) = 0 := by
              rw [det3_swap13, hall3 p1 p2 x]; rfl
            have h0' : det3 (s2 p1) (s3 p1) (s1 p1) (s2 p2) (s3 p2) (s1 p2) (s2 x) (s3 x) (s1 x) = 0 := by
              have hsw : det3 (s2 p1) (s3 p1) (s1 p1) (s2 p2) (s3 p2) (s1 p2) (s2 x) (s3 x) (s1 x) =
                         -(det3 (s1 p1) (s3 p1) (s2 p1) (s1 p2) (s3 p2) (s2 p2) (s1 x) (s3 x) (s2 x)) :=
                det3_swap13 _ _ _ _ _ _ _ _ _
              rw [hsw, det3_swap23, hall3 p1 p2 x]; rfl
            have hexp := det2_row_expand (s2 p1) (s3 p1) (s1 p1) (s2 p2) (s3 p2) (s1 p2)
              (s2 x) (s3 x) (s1 x) h0'
            rw [Zi.zero_mul, Zi.zero_add, (pull2 _ _ _ p1 p2 x hexp.2.2 hexp.1 hexp.2.1).1]
            exact det2_adj_transpose (s2 p1) (s3 p1) (s2 p2) (s3 p2) (s2 x) (s3 x) (E p1) (E p2)
          · intro x
            have h0' : det3 (s2 p1) (s3 p1) (s1 p1) (s2 p2) (s3 p2) (s1 p2) (s2 x) (s3 x) (s1 x) = 0 := by
              have hsw : det3 (s2 p1) (s3 p1) (s1 p1) (s2 p2) (s3 p2) (s1 p2) (s2 x) (s3 x) (s1 x) =
                         -(det3 (s1 p1) (s3 p1) (s2 p1) (s1 p2) (s3 p2) (s2 p2) (s1 x) (s3 x) (s2 x)) :=
                det3_swap13 _ _ _ _ _ _ _ _ _
              rw [hsw, det3_swap23, hall3 p1 p2 x]; rfl
            have hexp := det2_row_expand (s2 p1) (s3 p1) (s1 p1) (s2 p2) (s3 p2) (s1 p2)
              (s2 x) (s3 x) (s1 x) h0'
            rw [Zi.zero_mul, Zi.zero_add, (pull2 _ _ _ p1 p2 x hexp.2.2 hexp.1 hexp.2.1).2]
            exact det2_adj_transpose (s2 p1) (s3 p1) (s2 p2) (s3 p2) (s2 x) (s3 x) (O p1) (O p2)
        | none =>
          -- All 2×2 minors vanish!
          have z12 : ∀ p1 p2 : Fin 16, s1 p1 * s2 p2 = s2 p1 * s1 p2 := by
            intro p1 p2
            have h1 := findSome?_none h12 p1 (List.mem_finRange p1)
            have h2 := findSome?_none h1 p2 (List.mem_finRange p2)
            by_cases hz : det2 (s1 p1) (s2 p1) (s1 p2) (s2 p2) = 0
            · simp only [det2] at hz
              generalize s1 p1 * s2 p2 = U at hz ⊢
              generalize s2 p1 * s1 p2 = V at hz ⊢
              cases U with | mk a1 a2 =>
              cases V with | mk b1 b2 =>
              have hr : a1 - b1 = 0 := congrArg Zi.re hz
              have hi : a2 - b2 = 0 := congrArg Zi.im hz
              congr 1 <;> omega
            · have hb : (det2 (s1 p1) (s2 p1) (s1 p2) (s2 p2) != 0) = true := by simp [bne, hz]
              simp [hb] at h2
          have z13 : ∀ p1 p2 : Fin 16, s1 p1 * s3 p2 = s3 p1 * s1 p2 := by
            intro p1 p2
            have h1 := findSome?_none h13 p1 (List.mem_finRange p1)
            have h2 := findSome?_none h1 p2 (List.mem_finRange p2)
            by_cases hz : det2 (s1 p1) (s3 p1) (s1 p2) (s3 p2) = 0
            · simp only [det2] at hz
              generalize s1 p1 * s3 p2 = U at hz ⊢
              generalize s3 p1 * s1 p2 = V at hz ⊢
              cases U with | mk a1 a2 =>
              cases V with | mk b1 b2 =>
              have hr : a1 - b1 = 0 := congrArg Zi.re hz
              have hi : a2 - b2 = 0 := congrArg Zi.im hz
              congr 1 <;> omega
            · have hb : (det2 (s1 p1) (s3 p1) (s1 p2) (s3 p2) != 0) = true := by simp [bne, hz]
              simp [hb] at h2
          have z23 : ∀ p1 p2 : Fin 16, s2 p1 * s3 p2 = s3 p1 * s2 p2 := by
            intro p1 p2
            have h1 := findSome?_none h23 p1 (List.mem_finRange p1)
            have h2 := findSome?_none h1 p2 (List.mem_finRange p2)
            by_cases hz : det2 (s2 p1) (s3 p1) (s2 p2) (s3 p2) = 0
            · simp only [det2] at hz
              generalize s2 p1 * s3 p2 = U at hz ⊢
              generalize s3 p1 * s2 p2 = V at hz ⊢
              cases U with | mk a1 a2 =>
              cases V with | mk b1 b2 =>
              have hr : a1 - b1 = 0 := congrArg Zi.re hz
              have hi : a2 - b2 = 0 := congrArg Zi.im hz
              congr 1 <;> omega
            · have hb : (det2 (s2 p1) (s3 p1) (s2 p2) (s3 p2) != 0) = true := by simp [bne, hz]
              simp [hb] at h2
          -- Search for a single nonzero entry in s1, s2, or s3
          by_cases hs1 : s1 0 = 0
          · by_cases hs2 : s2 0 = 0
            · by_cases hs3 : s3 0 = 0
              · -- At x = 0: LHS = 0, RHS = 1 + 0*zeta8 → contradiction!
                have h0 := hspan 0
                rw [hs1, hs2, hs3, hE0, hO0, C.ofZi_zero, C.mul_zero, C.mul_zero, C.mul_zero,
                    C.add_zero, C.add_zero, C.mul_zero, C.add_zero] at h0
                have hcontra := C.indep_zeta8 1 0 (by rw [C.ofZi_zero, C.mul_zero, C.add_zero]; exact h0.symm)
                exact False.elim ((by decide : (1 : Zi) ≠ 0) hcontra.1)
              · refine ⟨s3 0, 0, 0, E 0, 0, 0, O 0, hs3, ?_, ?_⟩
                · intro x
                  have h1 : s3 x * s1 0 = s3 0 * s1 x := by rw [Zi.mul_comm, ← z13 0 x, Zi.mul_comm]
                  have h2 : s3 x * s2 0 = s3 0 * s2 x := by rw [Zi.mul_comm, ← z23 0 x, Zi.mul_comm]
                  have h3 : s3 x * s3 0 = s3 0 * s3 x := Zi.mul_comm _ _
                  rw [Zi.zero_mul, Zi.zero_mul, Zi.zero_add, Zi.zero_add,
                      (pull1 (s3 0) (s3 x) 0 x h1 h2 h3).1, Zi.mul_comm]
                · intro x
                  have h1 : s3 x * s1 0 = s3 0 * s1 x := by rw [Zi.mul_comm, ← z13 0 x, Zi.mul_comm]
                  have h2 : s3 x * s2 0 = s3 0 * s2 x := by rw [Zi.mul_comm, ← z23 0 x, Zi.mul_comm]
                  have h3 : s3 x * s3 0 = s3 0 * s3 x := Zi.mul_comm _ _
                  rw [Zi.zero_mul, Zi.zero_mul, Zi.zero_add, Zi.zero_add,
                      (pull1 (s3 0) (s3 x) 0 x h1 h2 h3).2, Zi.mul_comm]
            · refine ⟨s2 0, 0, E 0, 0, 0, O 0, 0, hs2, ?_, ?_⟩
              · intro x
                have h1 : s2 x * s1 0 = s2 0 * s1 x := by rw [Zi.mul_comm, ← z12 0 x, Zi.mul_comm]
                have h2 : s2 x * s2 0 = s2 0 * s2 x := Zi.mul_comm _ _
                have h3 : s2 x * s3 0 = s2 0 * s3 x := by rw [Zi.mul_comm (s2 x), ← z23 0 x]
                rw [Zi.zero_mul, Zi.zero_mul, Zi.zero_add, Zi.add_zero,
                    (pull1 (s2 0) (s2 x) 0 x h1 h2 h3).1, Zi.mul_comm]
              · intro x
                have h1 : s2 x * s1 0 = s2 0 * s1 x := by rw [Zi.mul_comm, ← z12 0 x, Zi.mul_comm]
                have h2 : s2 x * s2 0 = s2 0 * s2 x := Zi.mul_comm _ _
                have h3 : s2 x * s3 0 = s2 0 * s3 x := by rw [Zi.mul_comm (s2 x), ← z23 0 x]
                rw [Zi.zero_mul, Zi.zero_mul, Zi.zero_add, Zi.add_zero,
                    (pull1 (s2 0) (s2 x) 0 x h1 h2 h3).2, Zi.mul_comm]
          · refine ⟨s1 0, E 0, 0, 0, O 0, 0, 0, hs1, ?_, ?_⟩
            · intro x
              have h1 : s1 x * s1 0 = s1 0 * s1 x := Zi.mul_comm _ _
              have h2 : s1 x * s2 0 = s1 0 * s2 x := by rw [Zi.mul_comm (s1 x), ← z12 0 x]
              have h3 : s1 x * s3 0 = s1 0 * s3 x := by rw [Zi.mul_comm (s1 x), ← z13 0 x]
              rw [Zi.zero_mul, Zi.zero_mul, Zi.add_zero, Zi.add_zero,
                  (pull1 (s1 0) (s1 x) 0 x h1 h2 h3).1, Zi.mul_comm]
            · intro x
              have h1 : s1 x * s1 0 = s1 0 * s1 x := Zi.mul_comm _ _
              have h2 : s1 x * s2 0 = s1 0 * s2 x := by rw [Zi.mul_comm (s1 x), ← z12 0 x]
              have h3 : s1 x * s3 0 = s1 0 * s3 x := by rw [Zi.mul_comm (s1 x), ← z13 0 x]
              rw [Zi.zero_mul, Zi.zero_mul, Zi.add_zero, Zi.add_zero,
                  (pull1 (s1 0) (s1 x) 0 x h1 h2 h3).2, Zi.mul_comm]

/-- Quotient projection into `F_5^16 / ⟨E, O⟩` when `E 0 = 1, O 0 = 0, E 1 = 0, O 1 = 1`. -/
def quotVecZi (E O s : Fin 16 → Zi) (x : Fin 16) : Zi :=
  s x - s 0 * E x - s 1 * O x

def quotVecF5 (E O s : Fin 16 → Zi) (x : Fin 16) : Fin 5 :=
  Zi.phi (quotVecZi E O s x)

/-- Core Cramer-2×2-Minor + Gaussian-prime-`(2 - i)` descent theorem:
    From `A₁ s₁ + A₂ s₂ + A₃ s₃ = D E` and `B₁ s₁ + B₂ s₂ + B₃ s₃ = D O` (with `D ≠ 0`,
    `E 0 = 1, O 0 = 0, E 1 = 0, O 1 = 1`), EITHER one of the three `F_5` quotient vectors
    `q₁, q₂, q₃` vanishes identically, OR all three are nonzero scalar multiples of each
    other in `F_5^16`! Moreover, if `A₃ = 0 ∧ B₃ = 0` (2-term collapse), one of `q₁, q₂`
    MUST vanish identically! -/
theorem zi_split_to_f5_quotient
    (s1 s2 s3 E O : Fin 16 → Zi)
    (hE0 : E 0 = 1) (hO0 : O 0 = 0) (hE1 : E 1 = 0) (hO1 : O 1 = 1)
    (D A1 A2 A3 B1 B2 B3 : Zi) (hD : D ≠ 0)
    (hA : ∀ x : Fin 16, A1 * s1 x + A2 * s2 x + A3 * s3 x = D * E x)
    (hB : ∀ x : Fin 16, B1 * s1 x + B2 * s2 x + B3 * s3 x = D * O x) :
    (∀ x, quotVecF5 E O s1 x = 0) ∨
    (∀ x, quotVecF5 E O s2 x = 0) ∨
    (∀ x, quotVecF5 E O s3 x = 0) ∨
    (∃ c12 c13 : Fin 5, c12 ≠ 0 ∧ c13 ≠ 0 ∧
      (∀ x, quotVecF5 E O s2 x = c12 * quotVecF5 E O s1 x) ∧
      (∀ x, quotVecF5 E O s3 x = c13 * quotVecF5 E O s1 x)) := by
  let M12 := A1 * B2 - A2 * B1
  let M13 := A1 * B3 - A3 * B1
  let M23 := A2 * B3 - A3 * B2
  -- Verify the 3 exact Cramer identities in Z[i]:
  -- eq1: B3*(D*E x) - A3*(D*O x) = M13*s1 x + M23*s2 x
  -- eq2: B2*(D*E x) - A2*(D*O x) = M12*s1 x - M23*s3 x
  -- eq3: B1*(D*E x) - A1*(D*O x) = -M12*s2 x - M13*s3 x
  have cramer1 : ∀ x : Fin 16, B3 * (D * E x) - A3 * (D * O x) = M13 * s1 x + M23 * s2 x := by
    intro x; rw [← hA x, ← hB x]
    dsimp only [M13, M23]
    simp only [Zi.mul_add, Zi.sub_mul]
    rw [perm3 A1 B3 (s1 x), perm3 A3 B1 (s1 x), perm3 A2 B3 (s2 x), perm3 A3 B2 (s2 x)]
    have p1 : B3 * (A1 * s1 x) = s1 x * B3 * A1 := perm3r B3 A1 (s1 x)
    have p2 : B3 * (A2 * s2 x) = s2 x * B3 * A2 := perm3r B3 A2 (s2 x)
    have p3 : B3 * (A3 * s3 x) = A3 * (B3 * s3 x) := by rw [← Zi.mul_assoc, Zi.mul_comm B3 A3, Zi.mul_assoc]
    have p4 : A3 * (B1 * s1 x) = s1 x * B1 * A3 := perm3r' A3 B1 (s1 x)
    have p5 : A3 * (B2 * s2 x) = s2 x * B2 * A3 := perm3r' A3 B2 (s2 x)
    rw [p1, p2, p3, p4, p5]
    cases (s1 x * B3 * A1) with | mk a1 a2 =>
    cases (s2 x * B3 * A2) with | mk b1 b2 =>
    cases (A3 * (B3 * s3 x)) with | mk c1 c2 =>
    cases (s1 x * B1 * A3) with | mk d1 d2 =>
    cases (s2 x * B2 * A3) with | mk f1 f2 =>
    change (⟨(a1 + b1 + c1) - (d1 + f1 + c1), (a2 + b2 + c2) - (d2 + f2 + c2)⟩ : Zi) =
           ⟨(a1 - d1) + (b1 - f1), (a2 - d2) + (b2 - f2)⟩
    congr 1 <;> omega
  have cramer2 : ∀ x : Fin 16, B2 * (D * E x) - A2 * (D * O x) = M12 * s1 x - M23 * s3 x := by
    intro x; rw [← hA x, ← hB x]
    dsimp only [M12, M23]
    simp only [Zi.mul_add, Zi.sub_mul]
    rw [perm3 A1 B2 (s1 x), perm3 A2 B1 (s1 x), perm3 A2 B3 (s3 x), perm3 A3 B2 (s3 x)]
    have p1 : B2 * (A1 * s1 x) = s1 x * B2 * A1 := perm3r B2 A1 (s1 x)
    have p2 : B2 * (A2 * s2 x) = A2 * (B2 * s2 x) := by rw [← Zi.mul_assoc, Zi.mul_comm B2 A2, Zi.mul_assoc]
    have p3 : B2 * (A3 * s3 x) = s3 x * B2 * A3 := perm3r B2 A3 (s3 x)
    have p4 : A2 * (B1 * s1 x) = s1 x * B1 * A2 := perm3r' A2 B1 (s1 x)
    have p5 : A2 * (B3 * s3 x) = s3 x * B3 * A2 := perm3r' A2 B3 (s3 x)
    rw [p1, p2, p3, p4, p5]
    cases (s1 x * B2 * A1) with | mk a1 a2 =>
    cases (A2 * (B2 * s2 x)) with | mk b1 b2 =>
    cases (s3 x * B2 * A3) with | mk c1 c2 =>
    cases (s1 x * B1 * A2) with | mk d1 d2 =>
    cases (s3 x * B3 * A2) with | mk f1 f2 =>
    change (⟨(a1 + b1 + c1) - (d1 + b1 + f1), (a2 + b2 + c2) - (d2 + b2 + f2)⟩ : Zi) =
           ⟨(a1 - d1) - (f1 - c1), (a2 - d2) - (f2 - c2)⟩
    congr 1 <;> omega
  have cramer3 : ∀ x : Fin 16, B1 * (D * E x) - A1 * (D * O x) = -(M12 * s2 x) - M13 * s3 x := by
    intro x; rw [← hA x, ← hB x]
    dsimp only [M12, M13]
    simp only [Zi.mul_add, Zi.sub_mul]
    rw [perm3 A1 B2 (s2 x), perm3 A2 B1 (s2 x), perm3 A1 B3 (s3 x), perm3 A3 B1 (s3 x)]
    have p1 : B1 * (A1 * s1 x) = A1 * (B1 * s1 x) := by rw [← Zi.mul_assoc, Zi.mul_comm B1 A1, Zi.mul_assoc]
    have p2 : B1 * (A2 * s2 x) = s2 x * B1 * A2 := perm3r B1 A2 (s2 x)
    have p3 : B1 * (A3 * s3 x) = s3 x * B1 * A3 := perm3r B1 A3 (s3 x)
    have p4 : A1 * (B2 * s2 x) = s2 x * B2 * A1 := perm3r' A1 B2 (s2 x)
    have p5 : A1 * (B3 * s3 x) = s3 x * B3 * A1 := perm3r' A1 B3 (s3 x)
    rw [p1, p2, p3, p4, p5]
    cases (A1 * (B1 * s1 x)) with | mk a1 a2 =>
    cases (s2 x * B1 * A2) with | mk b1 b2 =>
    cases (s3 x * B1 * A3) with | mk c1 c2 =>
    cases (s2 x * B2 * A1) with | mk d1 d2 =>
    cases (s3 x * B3 * A1) with | mk f1 f2 =>
    change (⟨(a1 + b1 + c1) - (a1 + d1 + f1), (a2 + b2 + c2) - (a2 + d2 + f2)⟩ : Zi) =
           ⟨-(d1 - b1) - (f1 - c1), -(d2 - b2) - (f2 - c2)⟩
    congr 1 <;> omega
  -- Helper: from `B * (D * E x) - A * (D * O x) = u * p x + v * q x` deduce
  -- `u * quotVecZi E O p x + v * quotVecZi E O q x = 0`!
  have elimEO : ∀ (A B u v : Zi) (p q : Fin 16 → Zi),
      (∀ x, B * (D * E x) - A * (D * O x) = u * p x + v * q x) →
      ∀ x, u * quotVecZi E O p x + v * quotVecZi E O q x = 0 := by
    intro A B u v p q h x
    have h0 := h 0
    rw [hE0, hO0, Zi.mul_one, Zi.mul_zero, Zi.mul_zero] at h0
    have hBD : B * D = u * p 0 + v * q 0 := by
      rw [← h0]; cases (B * D) with | mk a1 a2 =>
      change (⟨a1, a2⟩ : Zi) = ⟨a1 - 0, a2 - 0⟩; congr 1 <;> omega
    have h1 := h 1
    rw [hE1, hO1, Zi.mul_zero, Zi.mul_one, Zi.mul_zero] at h1
    have hAD : -(A * D) = u * p 1 + v * q 1 := by
      rw [← h1]; cases (A * D) with | mk a1 a2 =>
      change (⟨-a1, -a2⟩ : Zi) = ⟨0 - a1, 0 - a2⟩; congr 1 <;> omega
    have hx := h x
    have hlhs : B * (D * E x) - A * (D * O x) = (B * D) * E x + (-(A * D)) * O x := by
      rw [← Zi.mul_assoc, ← Zi.mul_assoc, Zi.neg_mul]
      cases (B * D * E x) with | mk a1 a2 =>
      cases (A * D * O x) with | mk b1 b2 =>
      change (⟨a1 - b1, a2 - b2⟩ : Zi) = ⟨a1 + -b1, a2 + -b2⟩; congr 1 <;> omega
    rw [hlhs, hBD, hAD] at hx
    dsimp only [quotVecZi]
    simp only [Zi.mul_sub, Zi.add_mul, Zi.mul_assoc] at hx ⊢
    have a1 : u * (p 0 * E x) = u * p 0 * E x := (Zi.mul_assoc _ _ _).symm
    have a2 : v * (q 0 * E x) = v * q 0 * E x := (Zi.mul_assoc _ _ _).symm
    have a3 : u * (p 1 * O x) = u * p 1 * O x := (Zi.mul_assoc _ _ _).symm
    have a4 : v * (q 1 * O x) = v * q 1 * O x := (Zi.mul_assoc _ _ _).symm
    rw [a1, a2, a3, a4]
    rw [a1, a2, a3, a4] at hx
    generalize u * p x = P at hx ⊢
    generalize u * p 0 * E x = Q at hx ⊢
    generalize u * p 1 * O x = R' at hx ⊢
    generalize v * q x = S' at hx ⊢
    generalize v * q 0 * E x = T' at hx ⊢
    generalize v * q 1 * O x = W' at hx ⊢
    cases P with | mk p1 p2 =>
    cases Q with | mk q1 q2 =>
    cases R' with | mk r1 r2 =>
    cases S' with | mk s1 s2 =>
    cases T' with | mk t1 t2 =>
    cases W' with | mk w1 w2 =>
    have hre : (q1 + t1) + (r1 + w1) = p1 + s1 := congrArg Zi.re hx
    have him : (q2 + t2) + (r2 + w2) = p2 + s2 := congrArg Zi.im hx
    change (⟨(p1 - q1 - r1) + (s1 - t1 - w1), (p2 - q2 - r2) + (s2 - t2 - w2)⟩ : Zi) = ⟨0, 0⟩
    congr 1 <;> omega
  -- Check if all three minors vanish (impossible since D ≠ 0 and E, O are independent at 0, 1!)
  by_cases hM : M12 ≠ 0 ∨ M13 ≠ 0 ∨ M23 ≠ 0
  · -- Prime descent on (M12, M13, M23)!
    obtain ⟨g, u12, u13, u23, hg, g12, g13, g23, hu⟩ :=
      Zi.primeDescentTriple (Zi.norm M12 + Zi.norm M13 + Zi.norm M23) M12 M13 M23 (Nat.le_refl _) hM
    have q1 := elimEO A3 B3 M13 M23 s1 s2 cramer1
    have q2 := elimEO A2 B2 M12 (-M23) s1 s3 (fun x => by
      rw [cramer2 x, Zi.neg_mul]; rw [Zi.sub_eq_add_neg])
    have q3 := elimEO A1 B1 (-M12) (-M13) s2 s3 (fun x => by
      rw [cramer3 x, Zi.neg_mul, Zi.neg_mul, Zi.sub_eq_add_neg])
    -- Cancel `g ≠ 0` from all three quotient relations!
    have r1 : ∀ x, u13 * quotVecZi E O s1 x + u23 * quotVecZi E O s2 x = 0 := by
      intro x
      apply Zi.mul_left_cancel hg
      rw [Zi.mul_zero, Zi.mul_add, ← Zi.mul_assoc, ← Zi.mul_assoc, g13, g23]
      exact q1 x
    have r2 : ∀ x, u12 * quotVecZi E O s1 x - u23 * quotVecZi E O s3 x = 0 := by
      intro x
      apply Zi.mul_left_cancel hg
      rw [Zi.mul_zero, Zi.mul_sub, ← Zi.mul_assoc, ← Zi.mul_assoc, g12, g23]
      have hx := q2 x
      rw [Zi.neg_mul, ← Zi.sub_eq_add_neg] at hx; exact hx
    have r3 : ∀ x, -(u12 * quotVecZi E O s2 x) - u13 * quotVecZi E O s3 x = 0 := by
      intro x
      apply Zi.mul_left_cancel hg
      rw [Zi.mul_zero, Zi.mul_sub, Zi.mul_neg, ← Zi.mul_assoc, ← Zi.mul_assoc, g12, g13]
      have hx := q3 x
      rw [Zi.neg_mul, Zi.neg_mul, ← Zi.sub_eq_add_neg] at hx; exact hx
    -- Reduce modulo (2 - i) into F_5!
    have f1 : ∀ x, Zi.phi u13 * quotVecF5 E O s1 x + Zi.phi u23 * quotVecF5 E O s2 x = 0 := by
      intro x
      have h := congrArg Zi.phi (r1 x)
      rw [Zi.phi_add, Zi.phi_mul, Zi.phi_mul, Zi.phi_zero] at h; exact h
    have f2 : ∀ x, Zi.phi u12 * quotVecF5 E O s1 x - Zi.phi u23 * quotVecF5 E O s3 x = 0 := by
      intro x
      have h := congrArg Zi.phi (r2 x)
      rw [Zi.phi_sub, Zi.phi_mul, Zi.phi_mul, Zi.phi_zero] at h; exact h
    have f3 : ∀ x, -(Zi.phi u12 * quotVecF5 E O s2 x) - Zi.phi u13 * quotVecF5 E O s3 x = 0 := by
      intro x
      have h := congrArg Zi.phi (r3 x)
      rw [Zi.phi_sub, Zi.phi_neg, Zi.phi_mul, Zi.phi_mul, Zi.phi_zero] at h; exact h
    -- Small finite-field F_5 helpers (all 0 Classical.choice by decide!)
    have f5_inv : ∀ a : Fin 5, a ≠ 0 → ∃ b : Fin 5, b ≠ 0 ∧ b * a = 1 := by decide
    have f5_mul_zero : ∀ a b : Fin 5, a ≠ 0 → a * b = 0 → b = 0 := by decide
    have f5_solve_add : ∀ a b x y : Fin 5, a ≠ 0 → b ≠ 0 → a * x + b * y = 0 →
        ∃ c : Fin 5, c ≠ 0 ∧ (∀ u v : Fin 5, a * u + b * v = 0 → v = c * u) := by decide
    have f5_solve_sub : ∀ a b x y : Fin 5, a ≠ 0 → b ≠ 0 → a * x - b * y = 0 →
        ∃ c : Fin 5, c ≠ 0 ∧ (∀ u v : Fin 5, a * u - b * v = 0 → v = c * u) := by decide
    have f5_z1 : ∀ a x : Fin 5, a ≠ 0 → a * x + 0 * (0 : Fin 5) = 0 → x = 0 := by decide
    have f5_add0r : ∀ a x : Fin 5, a ≠ 0 → a * x + 0 = 0 → x = 0 := by decide
    have f5_add0l : ∀ a x : Fin 5, a ≠ 0 → 0 + a * x = 0 → x = 0 := by decide
    have f5_sub0r : ∀ a x : Fin 5, a ≠ 0 → a * x - 0 = 0 → x = 0 := by decide
    have f5_sub0l : ∀ a x : Fin 5, a ≠ 0 → 0 - a * x = 0 → x = 0 := by decide
    have f5_negsub0 : ∀ a x : Fin 5, a ≠ 0 → -(a * x) - 0 = 0 → x = 0 := by decide
    have f5_zero_mul : ∀ x : Fin 5, (0 : Fin 5) * x = 0 := by decide
    by_cases h12z : Zi.phi u12 = 0
    · by_cases h13z : Zi.phi u13 = 0
      · have h23nz : Zi.phi u23 ≠ 0 := by
          rcases hu with h | h | h
          · exact False.elim (h h12z)
          · exact False.elim (h h13z)
          · exact h
        right; left; intro x
        have hx := f1 x; rw [h13z, f5_zero_mul] at hx
        exact f5_add0l _ _ h23nz hx
      · by_cases h23z : Zi.phi u23 = 0
        · left; intro x
          have hx := f1 x; rw [h23z, f5_zero_mul] at hx
          exact f5_add0r _ _ h13z hx
        · right; right; left; intro x
          have hx := f2 x; rw [h12z, f5_zero_mul] at hx
          exact f5_sub0l _ _ h23z hx
    · by_cases h13z : Zi.phi u13 = 0
      · by_cases h23z : Zi.phi u23 = 0
        · left; intro x
          have hx := f2 x; rw [h23z, f5_zero_mul] at hx
          exact f5_sub0r _ _ h12z hx
        · right; left; intro x
          have hx := f1 x; rw [h13z, f5_zero_mul] at hx
          exact f5_add0l _ _ h23z hx
      · by_cases h23z : Zi.phi u23 = 0
        · left; intro x
          have hx := f1 x; rw [h23z, f5_zero_mul] at hx
          exact f5_add0r _ _ h13z hx
        · -- ALL THREE nonzero in F_5 → q2 = c12 * q1 and q3 = c13 * q1!
          right; right; right
          obtain ⟨c12, hc12, hrel12⟩ := f5_solve_add (Zi.phi u13) (Zi.phi u23)
            (quotVecF5 E O s1 0) (quotVecF5 E O s2 0) h13z h23z (f1 0)
          obtain ⟨c13, hc13, hrel13⟩ := f5_solve_sub (Zi.phi u12) (Zi.phi u23)
            (quotVecF5 E O s1 0) (quotVecF5 E O s3 0) h12z h23z (f2 0)
          exact ⟨c12, c13, hc12, hc13, fun x => hrel12 _ _ (f1 x), fun x => hrel13 _ _ (f2 x)⟩
  · -- All three minors are zero → impossible!
    have hm12 : M12 = 0 := if h : M12 = 0 then h else False.elim (hM (Or.inl h))
    have hm13 : M13 = 0 := if h : M13 = 0 then h else False.elim (hM (Or.inr (Or.inl h)))
    have hm23 : M23 = 0 := if h : M23 = 0 then h else False.elim (hM (Or.inr (Or.inr h)))
    have c10 := cramer1 0; rw [hm13, hm23, Zi.zero_mul, Zi.zero_mul, Zi.add_zero, hE0, hO0, Zi.mul_one, Zi.mul_zero, Zi.mul_zero] at c10
    have c11 := cramer1 1; rw [hm13, hm23, Zi.zero_mul, Zi.zero_mul, Zi.add_zero, hE1, hO1, Zi.mul_zero, Zi.mul_one, Zi.mul_zero] at c11
    have c20 := cramer2 0; rw [hm12, hm23, Zi.zero_mul, Zi.zero_mul, Zi.sub_self, hE0, hO0, Zi.mul_one, Zi.mul_zero, Zi.mul_zero] at c20
    have c21 := cramer2 1; rw [hm12, hm23, Zi.zero_mul, Zi.zero_mul, Zi.sub_self, hE1, hO1, Zi.mul_zero, Zi.mul_one, Zi.mul_zero] at c21
    have c30 := cramer3 0; rw [hm12, hm13, Zi.zero_mul, Zi.zero_mul, hE0, hO0, Zi.mul_one, Zi.mul_zero, Zi.mul_zero] at c30
    have c31 := cramer3 1; rw [hm12, hm13, Zi.zero_mul, Zi.zero_mul, hE1, hO1, Zi.mul_zero, Zi.mul_one, Zi.mul_zero] at c31
    have sub0 : ∀ z : Zi, z - 0 = 0 → z = 0 := by
      intro z hz; cases z with | mk a b =>
      have : a - 0 = 0 := congrArg Zi.re hz; have : b - 0 = 0 := congrArg Zi.im hz
      change (⟨a, b⟩ : Zi) = ⟨0, 0⟩; congr 1 <;> omega
    have zsub : ∀ z : Zi, 0 - z = 0 → z = 0 := by
      intro z hz; cases z with | mk a b =>
      have : 0 - a = 0 := congrArg Zi.re hz; have : 0 - b = 0 := congrArg Zi.im hz
      change (⟨a, b⟩ : Zi) = ⟨0, 0⟩; congr 1 <;> omega
    have hA3 : A3 = 0 := by
      have : A3 * D = 0 := zsub _ c11
      exact (Zi.mul_eq_zero_iff A3 D this).resolve_right hD
    have hA2 : A2 = 0 := by
      have : A2 * D = 0 := zsub _ c21
      exact (Zi.mul_eq_zero_iff A2 D this).resolve_right hD
    have hA1 : A1 = 0 := by
      have h0 : 0 - A1 * D = 0 := by simpa only [show -((0 : Zi)) - 0 = 0 from rfl] using c31
      have : A1 * D = 0 := zsub _ h0
      exact (Zi.mul_eq_zero_iff A1 D this).resolve_right hD
    have hD0 := hA 0
    rw [hA1, hA2, hA3, Zi.zero_mul, Zi.zero_mul, Zi.zero_mul, Zi.add_zero, Zi.add_zero, hE0, Zi.mul_one] at hD0
    exact False.elim (hD hD0.symm)

/-- 2-term collapse corollary: if `A₃ = 0` and `B₃ = 0`, one of `q₁, q₂` MUST vanish identically. -/
theorem zi_split_two_to_zero
    (s1 s2 E O : Fin 16 → Zi)
    (hE0 : E 0 = 1) (hO0 : O 0 = 0) (hE1 : E 1 = 0) (hO1 : O 1 = 1)
    (D A1 A2 B1 B2 : Zi) (hD : D ≠ 0)
    (hA : ∀ x : Fin 16, A1 * s1 x + A2 * s2 x = D * E x)
    (hB : ∀ x : Fin 16, B1 * s1 x + B2 * s2 x = D * O x) :
    (∀ x, quotVecF5 E O s1 x = 0) ∨ (∀ x, quotVecF5 E O s2 x = 0) := by
  -- Since s3 = 0, we can't use the general third branch; directly use M12!
  -- Wait: simpler — with A3=B3=0, M13 = M23 = 0 so M12 ≠ 0, prime descent on (M12, 0, 0) gives u12 ≠ 0 mod 5,
  -- and cramer2 gives M12 * s1 x = B2*(D*E x) - A2*(D*O x) → u12 * quot(s1) = 0 → quot(s1) = 0!
  let M12 := A1 * B2 - A2 * B1
  have hM12 : M12 ≠ 0 := by
    intro hm
    have heq : ∀ x, B2 * (D * E x) - A2 * (D * O x) = M12 * s1 x := by
      intro x; rw [← hA x, ← hB x]; dsimp only [M12]
      simp only [Zi.mul_add, Zi.sub_mul]
      rw [perm3 A1 B2 (s1 x), perm3 A2 B1 (s1 x)]
      have p1 : B2 * (A1 * s1 x) = s1 x * B2 * A1 := perm3r B2 A1 (s1 x)
      have p2 : B2 * (A2 * s2 x) = A2 * (B2 * s2 x) := by rw [← Zi.mul_assoc, Zi.mul_comm B2 A2, Zi.mul_assoc]
      have p3 : A2 * (B1 * s1 x) = s1 x * B1 * A2 := perm3r' A2 B1 (s1 x)
      rw [p1, p2, p3]
      cases (s1 x * B2 * A1) with | mk a1 a2 =>
      cases (A2 * (B2 * s2 x)) with | mk b1 b2 =>
      cases (s1 x * B1 * A2) with | mk c1 c2 =>
      change (⟨(a1 + b1) - (c1 + b1), (a2 + b2) - (c2 + b2)⟩ : Zi) = ⟨a1 - c1, a2 - c2⟩
      congr 1 <;> omega
    have heq2 : ∀ x, B1 * (D * E x) - A1 * (D * O x) = -(M12 * s2 x) := by
      intro x; rw [← hA x, ← hB x]; dsimp only [M12]
      simp only [Zi.mul_add, Zi.sub_mul]
      rw [perm3 A1 B2 (s2 x), perm3 A2 B1 (s2 x)]
      have p1 : B1 * (A1 * s1 x) = A1 * (B1 * s1 x) := by rw [← Zi.mul_assoc, Zi.mul_comm B1 A1, Zi.mul_assoc]
      have p2 : B1 * (A2 * s2 x) = s2 x * B1 * A2 := perm3r B1 A2 (s2 x)
      have p3 : A1 * (B2 * s2 x) = s2 x * B2 * A1 := perm3r' A1 B2 (s2 x)
      rw [p1, p2, p3]
      cases (A1 * (B1 * s1 x)) with | mk a1 a2 =>
      cases (s2 x * B1 * A2) with | mk b1 b2 =>
      cases (s2 x * B2 * A1) with | mk c1 c2 =>
      change (⟨(a1 + b1) - (a1 + c1), (a2 + b2) - (a2 + c2)⟩ : Zi) = ⟨-(c1 - b1), -(c2 - b2)⟩
      congr 1 <;> omega
    have c1 := heq 1; rw [hm, Zi.zero_mul, hE1, hO1, Zi.mul_zero, Zi.mul_one, Zi.mul_zero] at c1
    have c2 := heq2 1; rw [hm, Zi.zero_mul, hE1, hO1, Zi.mul_zero, Zi.mul_one, Zi.mul_zero] at c2
    have zsub : ∀ z : Zi, 0 - z = 0 → z = 0 := by
      intro z hz; cases z with | mk a b =>
      have : 0 - a = 0 := congrArg Zi.re hz; have : 0 - b = 0 := congrArg Zi.im hz
      change (⟨a, b⟩ : Zi) = ⟨0, 0⟩; congr 1 <;> omega
    have hA2 : A2 = 0 := by
      exact (Zi.mul_eq_zero_iff A2 D (zsub _ c1)).resolve_right hD
    have hA1 : A1 = 0 := by
      have c2' : 0 - A1 * D = 0 := by simpa only [show -((0 : Zi)) = 0 from rfl] using c2
      exact (Zi.mul_eq_zero_iff A1 D (zsub _ c2')).resolve_right hD
    have hD0 := hA 0
    rw [hA1, hA2, Zi.zero_mul, Zi.zero_mul, Zi.add_zero, hE0, Zi.mul_one] at hD0
    exact hD hD0.symm
  -- Direct prime descent on (M12, 0, 0) → u12 with phi u12 ≠ 0 and u12 * quot(s1) = 0 → quot(s1) = 0!
  obtain ⟨g, u12, _, _, hg, g12, g0a, g0b, hu⟩ :=
    Zi.primeDescentTriple (Zi.norm M12 + 0 + 0) M12 0 0 (Nat.le_refl _) (Or.inl hM12)
  have hu12 : Zi.phi u12 ≠ 0 := by
    have z1 : ∀ u : Zi, g * u = 0 → u = 0 := fun u hu0 =>
      (Zi.mul_eq_zero_iff g u hu0).resolve_left hg
    rcases hu with h | h | h
    · exact h
    · rw [z1 _ g0a, Zi.phi_zero] at h; exact False.elim (h rfl)
    · rw [z1 _ g0b, Zi.phi_zero] at h; exact False.elim (h rfl)
  have heq : ∀ x, B2 * (D * E x) - A2 * (D * O x) = M12 * s1 x := by
    intro x; rw [← hA x, ← hB x]; dsimp only [M12]
    simp only [Zi.mul_add, Zi.sub_mul]
    rw [perm3 A1 B2 (s1 x), perm3 A2 B1 (s1 x)]
    have p1 : B2 * (A1 * s1 x) = s1 x * B2 * A1 := perm3r B2 A1 (s1 x)
    have p2 : B2 * (A2 * s2 x) = A2 * (B2 * s2 x) := by rw [← Zi.mul_assoc, Zi.mul_comm B2 A2, Zi.mul_assoc]
    have p3 : A2 * (B1 * s1 x) = s1 x * B1 * A2 := perm3r' A2 B1 (s1 x)
    rw [p1, p2, p3]
    cases (s1 x * B2 * A1) with | mk a1 a2 =>
    cases (A2 * (B2 * s2 x)) with | mk b1 b2 =>
    cases (s1 x * B1 * A2) with | mk c1 c2 =>
    change (⟨(a1 + b1) - (c1 + b1), (a2 + b2) - (c2 + b2)⟩ : Zi) = ⟨a1 - c1, a2 - c2⟩
    congr 1 <;> omega
  left; intro x
  have h0 := heq 0; rw [hE0, hO0, Zi.mul_one, Zi.mul_zero, Zi.mul_zero] at h0
  have hBD : B2 * D = M12 * s1 0 := by
    rw [← h0]; cases (B2 * D) with | mk a1 a2 =>
    change (⟨a1, a2⟩ : Zi) = ⟨a1 - 0, a2 - 0⟩; congr 1 <;> omega
  have h1 := heq 1; rw [hE1, hO1, Zi.mul_zero, Zi.mul_one, Zi.mul_zero] at h1
  have hAD : -(A2 * D) = M12 * s1 1 := by
    rw [← h1]; cases (A2 * D) with | mk a1 a2 =>
    change (⟨-a1, -a2⟩ : Zi) = ⟨0 - a1, 0 - a2⟩; congr 1 <;> omega
  have hMq : M12 * quotVecZi E O s1 x = 0 := by
    dsimp only [quotVecZi]
    rw [Zi.mul_sub, Zi.mul_sub, ← Zi.mul_assoc, ← Zi.mul_assoc, ← hBD, ← hAD, ← heq x]
    rw [Zi.neg_mul, ← Zi.mul_assoc, ← Zi.mul_assoc]
    cases (B2 * D * E x) with | mk a1 a2 =>
    cases (A2 * D * O x) with | mk b1 b2 =>
    change (⟨(a1 - b1) - a1 - (-b1), (a2 - b2) - a2 - (-b2)⟩ : Zi) = ⟨0, 0⟩
    congr 1 <;> omega
  have huq : u12 * quotVecZi E O s1 x = 0 := by
    apply Zi.mul_left_cancel hg
    rw [Zi.mul_zero, ← Zi.mul_assoc, g12]; exact hMq
  have hfq : Zi.phi u12 * quotVecF5 E O s1 x = 0 := by
    have := congrArg Zi.phi huq
    rw [Zi.phi_mul, Zi.phi_zero] at this; exact this
  have f5_mul_zero : ∀ a b : Fin 5, a ≠ 0 → a * b = 0 → b = 0 := by decide
  exact f5_mul_zero _ _ hu12 hfq

end Wirkung.StabilizerRankT4
