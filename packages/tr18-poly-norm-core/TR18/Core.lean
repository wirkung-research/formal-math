/- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved. -/
import Init

namespace TR18

/-- Exact integer exponentiation on Nat. -/
def powNat (b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => b * powNat b n

/-- Sum of a list of natural numbers. -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

/-- Sum of squares of a list of natural numbers. -/
def sumSqNat : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + sumSqNat xs

/-- Evaluate integer polynomial `a_0 + a_1 x + ...` via Horner's rule. -/
def evalPoly : List Int → Int → Int
  | [], _ => 0
  | a :: rest, x => a + x * evalPoly rest x

/-- Weighted sum of absolute coefficients `∑ |a_i| * X^i` (Horner form). -/
def weightedSumAbs : List Int → Nat → Nat
  | [], _ => 0
  | a :: rest, X => a.natAbs + X * weightedSumAbs rest X

/-- Weighted list of `|a_i| * X^i` entries for Howgrave-Graham Cauchy-Schwarz. -/
def weightedTermsAux (X pX : Nat) : List Int → List Nat
  | [] => []
  | a :: rest => (a.natAbs * pX) :: weightedTermsAux X (pX * X) rest

def weightedTerms (poly : List Int) (X : Nat) : List Nat :=
  weightedTermsAux X 1 poly

def weightedNormSq (poly : List Int) (X : Nat) : Nat :=
  sumSqNat (weightedTerms poly X)

/-- Constructive proof of `2 * (a * b) ≤ a * a + b * b` over Nat (constructive). -/
theorem nat_two_mul_le_sq_sum (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  if h : a ≤ b then
    have hdiff : b = a + (b - a) := (Nat.add_sub_of_le h).symm
    let d := b - a
    have hb : b = a + d := hdiff
    rw [hb]
    have hL : 2 * (a * (a + d)) = 2 * (a * a) + 2 * (a * d) := by
      rw [Nat.mul_add, Nat.mul_add]
    have hR : a * a + (a + d) * (a + d) = 2 * (a * a) + 2 * (a * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d a,
          Nat.two_mul (a * a), Nat.two_mul (a * d)]
      ac_rfl
    rw [hL, hR]
    exact Nat.le_add_right _ _
  else
    have hba : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge h)
    have hdiff : a = b + (a - b) := (Nat.add_sub_of_le hba).symm
    let d := a - b
    have ha : a = b + d := hdiff
    rw [ha]
    have hL : 2 * ((b + d) * b) = 2 * (b * b) + 2 * (d * b) := by
      rw [Nat.add_mul, Nat.mul_add]
    have hR : (b + d) * (b + d) + b * b = 2 * (b * b) + 2 * (d * b) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b d,
          Nat.two_mul (b * b), Nat.two_mul (d * b)]
      ac_rfl
    rw [hL, hR]
    exact Nat.le_add_right _ _

/-- Helper: `2 * a * sumNat xs ≤ xs.length * (a * a) + sumSqNat xs` (constructive). -/
theorem nat_cross_le_sq_sum (a : Nat) : ∀ xs : List Nat,
    2 * (a * sumNat xs) ≤ xs.length * (a * a) + sumSqNat xs
  | [] => by simp [sumNat, sumSqNat]
  | b :: rest => by
    have ih := nat_cross_le_sq_sum a rest
    have hab := nat_two_mul_le_sq_sum a b
    simp only [sumNat, sumSqNat, List.length_cons]
    rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    have hstep : 2 * (a * b) + 2 * (a * sumNat rest)
               ≤ (a * a + b * b) + (rest.length * (a * a) + sumSqNat rest) :=
      Nat.add_le_add hab ih
    have hre : (a * a + b * b) + (rest.length * (a * a) + sumSqNat rest)
             = (rest.length * (a * a) + a * a) + (b * b + sumSqNat rest) := by ac_rfl
    rw [← hre]
    exact hstep

/-- Universal Constructive Discrete Cauchy-Schwarz Inequality over Nat (constructive). -/
theorem list_cauchy_schwarz_nat : ∀ xs : List Nat,
    sumNat xs * sumNat xs ≤ xs.length * sumSqNat xs
  | [] => by simp [sumNat, sumSqNat]
  | a :: rest => by
    have ih := list_cauchy_schwarz_nat rest
    have hcross := nat_cross_le_sq_sum a rest
    simp only [sumNat, sumSqNat, List.length_cons]
    have hL : (a + sumNat rest) * (a + sumNat rest)
            = a * a + 2 * (a * sumNat rest) + sumNat rest * sumNat rest := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (sumNat rest) a,
          Nat.two_mul (a * sumNat rest)]
      ac_rfl
    have hR : (rest.length + 1) * (a * a + sumSqNat rest)
            = a * a + (rest.length * (a * a) + sumSqNat rest) + rest.length * sumSqNat rest := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      ac_rfl
    rw [hL, hR]
    exact Nat.add_le_add (Nat.add_le_add_left hcross (a * a)) ih

theorem weightedTermsAux_length (X pX : Nat) : ∀ poly : List Int,
    (weightedTermsAux X pX poly).length = poly.length
  | [] => rfl
  | _ :: rest => by simp [weightedTermsAux, weightedTermsAux_length X (pX * X) rest]

theorem weightedTerms_length (poly : List Int) (X : Nat) :
    (weightedTerms poly X).length = poly.length :=
  weightedTermsAux_length X 1 poly

theorem sumNat_weightedTermsAux (X pX : Nat) : ∀ poly : List Int,
    sumNat (weightedTermsAux X pX poly) = pX * weightedSumAbs poly X
  | [] => by simp [weightedTermsAux, sumNat, weightedSumAbs]
  | a :: rest => by
    simp only [weightedTermsAux, sumNat, weightedSumAbs]
    rw [sumNat_weightedTermsAux X (pX * X) rest]
    rw [Nat.mul_add, Nat.mul_comm a.natAbs pX, Nat.mul_assoc]

theorem sumNat_weightedTerms (poly : List Int) (X : Nat) :
    sumNat (weightedTerms poly X) = weightedSumAbs poly X := by
  unfold weightedTerms
  rw [sumNat_weightedTermsAux, Nat.one_mul]

/-- Universal triangle-inequality bound `|evalPoly poly x0| ≤ weightedSumAbs poly X` for `|x0| ≤ X`. -/
theorem eval_abs_le_weighted_sum (x0 : Int) (X : Nat) (hx : x0.natAbs ≤ X) :
    ∀ poly : List Int, (evalPoly poly x0).natAbs ≤ weightedSumAbs poly X
  | [] => by simp [evalPoly, weightedSumAbs]
  | a :: rest => by
    have ih := eval_abs_le_weighted_sum x0 X hx rest
    simp only [evalPoly, weightedSumAbs]
    have htri := Int.natAbs_add_le a (x0 * evalPoly rest x0)
    rw [Int.natAbs_mul] at htri
    exact Nat.le_trans htri (Nat.add_le_add_left (Nat.mul_le_mul hx ih) a.natAbs)

/-- Universal constructive divisibility-vanishing lemma: if `0 < W`, `W ∣ v`, and `v < W`, then `v = 0`. -/
theorem nat_dvd_lt_zero (W v : Nat) (_hW : 0 < W) (hdvd : W ∣ v) (hlt : v < W) : v = 0 := by
  cases hdvd with
  | intro k hk =>
    cases k with
    | zero =>
      rw [Nat.mul_zero] at hk
      exact hk
    | succ k' =>
      have hge : W ≤ W * (k' + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.le_add_left W (W * k')
      rw [← hk] at hge
      exact False.elim (Nat.not_le_of_gt hlt hge)

/-- Constructive square-order monotonicity on Nat: if `a * a < b * b`, then `a < b`. -/
theorem nat_lt_of_sq_lt (a b : Nat) (h : a * a < b * b) : a < b := by
  if hab : a < b then
    exact hab
  else
    have hba : b ≤ a := Nat.le_of_not_lt hab
    have hsq : b * b ≤ a * a := Nat.mul_le_mul hba hba
    exact False.elim (Nat.not_le_of_gt h hsq)

/-- Constructive Int divisibility -> Nat divisibility of natAbs. -/
theorem nat_dvd_natAbs_of_int_dvd (W : Nat) (z : Int) (h : (W : Int) ∣ z) : W ∣ z.natAbs := by
  cases h with
  | intro k hk =>
    refine ⟨k.natAbs, ?_⟩
    have h1 := congrArg Int.natAbs hk
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1

/-- Simple constructive primality predicate over Nat (0 Mathlib, constructive). -/
def IsPrimeNat (q : Nat) : Prop :=
  1 < q ∧ ∀ d : Nat, d ∣ q → d = 1 ∨ d = q

/-- If `q` is prime and `¬(q ∣ D)`, then `Nat.Coprime D q`. -/
theorem coprime_of_prime_not_dvd (q D : Nat) (hq : IsPrimeNat q) (hnd : ¬(q ∣ D)) :
    Nat.Coprime D q := by
  unfold Nat.Coprime
  have hdiv : Nat.gcd D q ∣ q := Nat.gcd_dvd_right D q
  cases hq.2 (Nat.gcd D q) hdiv with
  | inl h1 => exact h1
  | inr hqeq =>
    have hqD : q ∣ D := by
      rw [← hqeq]
      exact Nat.gcd_dvd_left D q
    exact False.elim (hnd hqD)

end TR18
