/-
  Wirkung Technical Report #02:
  Machine-Checked Stabilizer-Rank Lower Bound χ(|T⟩⊗³) ≥ 3 over Arbitrary
  Characteristic-Zero Commutative Rings Containing ζ₈ (including ℂ)

  Author: David Tom Foss (Wirkung, wirku.ng, david@wirku.ng)
  Toolchain: leanprover/lean4:v4.36.0 (Core only, zero Mathlib, zero Classical.choice)
-/

namespace Wirkung

/-! ## Part 1: Minimal Characteristic-Zero Commutative Ring Interface -/

/-- Minimal characteristic-zero commutative ring interface (parametric over any
    commutative ring `K` of characteristic zero, including `ℂ`). -/
class CharZeroCommRing (K : Type) where
  zero : K
  one  : K
  add  : K → K → K
  neg  : K → K
  mul  : K → K → K
  ofInt : Int → K
  add_assoc    : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm     : ∀ a b : K, add a b = add b a
  add_zero     : ∀ a : K, add a zero = a
  add_neg      : ∀ a : K, add a (neg a) = zero
  mul_assoc    : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm     : ∀ a b : K, mul a b = mul b a
  mul_one      : ∀ a : K, mul a one = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  ofInt_zero   : ofInt 0 = zero
  ofInt_one    : ofInt 1 = one
  ofInt_add    : ∀ a b : Int, ofInt (a + b) = add (ofInt a) (ofInt b)
  ofInt_neg    : ∀ a : Int, ofInt (-a) = neg (ofInt a)
  ofInt_mul    : ∀ a b : Int, ofInt (a * b) = mul (ofInt a) (ofInt b)
  ofInt_inj    : ∀ a b : Int, ofInt a = ofInt b → a = b

namespace RingOps

variable {K : Type} [CharZeroCommRing K]

local notation "𝟘" => CharZeroCommRing.zero
local notation "𝟙" => CharZeroCommRing.one
local infixl:65 " +ᵣ " => CharZeroCommRing.add
local prefix:75 "~ᵣ" => CharZeroCommRing.neg
local infixl:70 " *ᵣ " => CharZeroCommRing.mul
def sub (a b : K) : K := a +ᵣ (~ᵣ b)
local infixl:65 " -ᵣ " => sub

def pow (x : K) : Nat → K
  | 0 => 𝟙
  | n + 1 => x *ᵣ pow x n

theorem zero_add (a : K) : (𝟘 : K) +ᵣ a = a := by
  rw [CharZeroCommRing.add_comm, CharZeroCommRing.add_zero]

theorem neg_add (a : K) : (~ᵣ a) +ᵣ a = 𝟘 := by
  rw [CharZeroCommRing.add_comm, CharZeroCommRing.add_neg]

theorem one_mul (a : K) : (𝟙 : K) *ᵣ a = a := by
  rw [CharZeroCommRing.mul_comm, CharZeroCommRing.mul_one]

theorem right_distrib (a b c : K) : (a +ᵣ b) *ᵣ c = (a *ᵣ c) +ᵣ (b *ᵣ c) := by
  rw [CharZeroCommRing.mul_comm, CharZeroCommRing.left_distrib,
      CharZeroCommRing.mul_comm c a, CharZeroCommRing.mul_comm c b]

theorem mul_zero (a : K) : a *ᵣ (𝟘 : K) = 𝟘 := by
  have h1 : (a *ᵣ 𝟘) +ᵣ (a *ᵣ 𝟘) = a *ᵣ 𝟘 := by
    rw [← CharZeroCommRing.left_distrib, CharZeroCommRing.add_zero]
  have h2 : ((a *ᵣ 𝟘) +ᵣ (a *ᵣ 𝟘)) +ᵣ (~ᵣ (a *ᵣ 𝟘)) = (a *ᵣ 𝟘) +ᵣ (~ᵣ (a *ᵣ 𝟘)) := by rw [h1]
  rw [CharZeroCommRing.add_assoc, CharZeroCommRing.add_neg, CharZeroCommRing.add_zero] at h2
  exact h2

theorem zero_mul (a : K) : (𝟘 : K) *ᵣ a = 𝟘 := by
  rw [CharZeroCommRing.mul_comm, mul_zero]

theorem mul_neg (a b : K) : a *ᵣ (~ᵣ b) = ~ᵣ (a *ᵣ b) := by
  have h : (a *ᵣ b) +ᵣ (a *ᵣ (~ᵣ b)) = 𝟘 := by
    rw [← CharZeroCommRing.left_distrib, CharZeroCommRing.add_neg, mul_zero]
  have h2 : (~ᵣ (a *ᵣ b)) +ᵣ ((a *ᵣ b) +ᵣ (a *ᵣ (~ᵣ b))) = (~ᵣ (a *ᵣ b)) +ᵣ 𝟘 := by rw [h]
  rw [← CharZeroCommRing.add_assoc, neg_add, zero_add, CharZeroCommRing.add_zero] at h2
  exact h2

theorem neg_mul (a b : K) : (~ᵣ a) *ᵣ b = ~ᵣ (a *ᵣ b) := by
  rw [CharZeroCommRing.mul_comm, mul_neg, CharZeroCommRing.mul_comm]

theorem neg_neg (a : K) : ~ᵣ (~ᵣ a) = a := by
  have h : (~ᵣ a) +ᵣ (~ᵣ (~ᵣ a)) = 𝟘 := CharZeroCommRing.add_neg (~ᵣ a)
  have h2 : a +ᵣ ((~ᵣ a) +ᵣ (~ᵣ (~ᵣ a))) = a +ᵣ 𝟘 := by rw [h]
  rw [← CharZeroCommRing.add_assoc, CharZeroCommRing.add_neg, zero_add, CharZeroCommRing.add_zero] at h2
  exact h2

theorem neg_add_rev (a b : K) : ~ᵣ (a +ᵣ b) = (~ᵣ a) +ᵣ (~ᵣ b) := by
  have h : (a +ᵣ b) +ᵣ ((~ᵣ a) +ᵣ (~ᵣ b)) = 𝟘 := by
    rw [CharZeroCommRing.add_assoc, ← CharZeroCommRing.add_assoc b (~ᵣ a) (~ᵣ b),
        CharZeroCommRing.add_comm b (~ᵣ a), CharZeroCommRing.add_assoc (~ᵣ a) b (~ᵣ b),
        CharZeroCommRing.add_neg, CharZeroCommRing.add_zero, CharZeroCommRing.add_neg]
  have h2 : (~ᵣ (a +ᵣ b)) +ᵣ ((a +ᵣ b) +ᵣ ((~ᵣ a) +ᵣ (~ᵣ b))) = (~ᵣ (a +ᵣ b)) +ᵣ 𝟘 := by rw [h]
  rw [← CharZeroCommRing.add_assoc, neg_add, zero_add, CharZeroCommRing.add_zero] at h2
  exact h2.symm

theorem sub_self (a : K) : a -ᵣ a = 𝟘 := CharZeroCommRing.add_neg a

theorem eq_of_sub_eq_zero {a b : K} (h : a -ᵣ b = 𝟘) : a = b := by
  have h2 : (a -ᵣ b) +ᵣ b = (𝟘 : K) +ᵣ b := by rw [h]
  simp only [sub] at h2
  rw [CharZeroCommRing.add_assoc, neg_add, CharZeroCommRing.add_zero, zero_add] at h2
  exact h2

theorem left_sub_distrib (a b c : K) : a *ᵣ (b -ᵣ c) = (a *ᵣ b) -ᵣ (a *ᵣ c) := by
  simp only [sub, CharZeroCommRing.left_distrib, mul_neg]

theorem right_sub_distrib (a b c : K) : (a -ᵣ b) *ᵣ c = (a *ᵣ c) -ᵣ (b *ᵣ c) := by
  simp only [sub, right_distrib, neg_mul]

theorem ofInt_sub (a b : Int) :
    CharZeroCommRing.ofInt (K := K) (a - b) =
    CharZeroCommRing.ofInt a -ᵣ CharZeroCommRing.ofInt b := by
  have h : a - b = a + (-b) := by omega
  rw [h, CharZeroCommRing.ofInt_add, CharZeroCommRing.ofInt_neg]; rfl

theorem add_four (a b c d : K) : (a +ᵣ b) +ᵣ (c +ᵣ d) = (a +ᵣ c) +ᵣ (b +ᵣ d) := by
  rw [CharZeroCommRing.add_assoc, ← CharZeroCommRing.add_assoc b c d,
      CharZeroCommRing.add_comm b c, CharZeroCommRing.add_assoc c b d, ← CharZeroCommRing.add_assoc]

theorem mul_four (a b c d : K) : (a *ᵣ b) *ᵣ (c *ᵣ d) = (a *ᵣ c) *ᵣ (b *ᵣ d) := by
  rw [CharZeroCommRing.mul_assoc, ← CharZeroCommRing.mul_assoc b c d,
      CharZeroCommRing.mul_comm b c, CharZeroCommRing.mul_assoc c b d, ← CharZeroCommRing.mul_assoc]

end RingOps

/-! ## Part 2: Gaussian-Phase Stabilizer Rays and 2×2 Minor Obstruction -/

abbrev Phase5 := Fin 5
abbrev GaussInt := Int × Int

def gaussOfPhase (u : Phase5) : GaussInt :=
  #[(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1)][u.val]!

def phaseMul (u v : Phase5) : Phase5 :=
  if u = 0 ∨ v = 0 then 0 else ⟨1 + (u.val + v.val - 2) % 4, by omega⟩

def gSub (a b : GaussInt) : GaussInt := (a.1 - b.1, a.2 - b.2)
def gAdd (a b : GaussInt) : GaussInt := (a.1 + b.1, a.2 + b.2)
def gMul (a b : GaussInt) : GaussInt := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def evGauss {K : Type} [CharZeroCommRing K] (i : K) (a : GaussInt) : K :=
  CharZeroCommRing.add (CharZeroCommRing.ofInt a.1)
    (CharZeroCommRing.mul (CharZeroCommRing.ofInt a.2) i)

section Algebra
variable {K : Type} [CharZeroCommRing K]

local notation "𝟘" => CharZeroCommRing.zero
local notation "𝟙" => CharZeroCommRing.one
local infixl:65 " +ᵣ " => CharZeroCommRing.add
local prefix:75 "~ᵣ" => CharZeroCommRing.neg
local infixl:70 " *ᵣ " => CharZeroCommRing.mul
local infixl:65 " -ᵣ " => RingOps.sub

private theorem ev_add (i : K) (a b : GaussInt) :
    evGauss i (gAdd a b) = evGauss i a +ᵣ evGauss i b := by
  simp only [evGauss, gAdd, CharZeroCommRing.ofInt_add, RingOps.right_distrib, RingOps.add_four]

private theorem ev_sub (i : K) (a b : GaussInt) :
    evGauss i (gSub a b) = evGauss i a -ᵣ evGauss i b := by
  simp only [evGauss, gSub, RingOps.ofInt_sub, RingOps.sub, RingOps.right_distrib,
             RingOps.neg_mul, RingOps.neg_add_rev, RingOps.add_four]

private theorem ev_gMul (i : K) (hi : i *ᵣ i = ~ᵣ 𝟙) (a b : GaussInt) :
    evGauss i (gMul a b) = evGauss i a *ᵣ evGauss i b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [evGauss, gMul]
  rw [RingOps.ofInt_sub, CharZeroCommRing.ofInt_add,
      CharZeroCommRing.ofInt_mul, CharZeroCommRing.ofInt_mul,
      CharZeroCommRing.ofInt_mul, CharZeroCommRing.ofInt_mul]
  rw [RingOps.right_distrib, CharZeroCommRing.left_distrib,
      RingOps.right_distrib, RingOps.right_distrib]
  have t1 : (CharZeroCommRing.ofInt a1 *ᵣ (CharZeroCommRing.ofInt b2 *ᵣ i)) =
            (CharZeroCommRing.ofInt a1 *ᵣ CharZeroCommRing.ofInt b2) *ᵣ i :=
    (CharZeroCommRing.mul_assoc _ _ _).symm
  have t2 : ((CharZeroCommRing.ofInt a2 *ᵣ i) *ᵣ CharZeroCommRing.ofInt b1) =
            (CharZeroCommRing.ofInt a2 *ᵣ CharZeroCommRing.ofInt b1) *ᵣ i := by
    rw [CharZeroCommRing.mul_assoc, CharZeroCommRing.mul_comm i, ← CharZeroCommRing.mul_assoc]
  have t3 : ((CharZeroCommRing.ofInt a2 *ᵣ i) *ᵣ (CharZeroCommRing.ofInt b2 *ᵣ i)) =
            ~ᵣ (CharZeroCommRing.ofInt a2 *ᵣ CharZeroCommRing.ofInt b2) := by
    rw [RingOps.mul_four, hi, RingOps.mul_neg, CharZeroCommRing.mul_one]
  rw [t1, t2, t3, RingOps.sub]
  rw [RingOps.add_four,
      CharZeroCommRing.add_comm (~ᵣ (CharZeroCommRing.ofInt a2 *ᵣ CharZeroCommRing.ofInt b2))
        ((CharZeroCommRing.ofInt a2 *ᵣ CharZeroCommRing.ofInt b1) *ᵣ i),
      RingOps.add_four]

private theorem ev_mul (i : K) (hi : i *ᵣ i = ~ᵣ 𝟙) (u v : Phase5) :
    evGauss i (gaussOfPhase (phaseMul u v)) = evGauss i (gaussOfPhase u) *ᵣ evGauss i (gaussOfPhase v) := by
  have h : ∀ p q : Phase5, gaussOfPhase (phaseMul p q) = gMul (gaussOfPhase p) (gaussOfPhase q) := by
    decide
  rw [h, ev_gMul i hi]

private theorem conj_zero (i : K) (hi : i *ᵣ i = ~ᵣ 𝟙) (a b : Int)
    (h : evGauss i (a, b) = 𝟘) : a * a + b * b = 0 := by
  have hprod : evGauss i (gMul (a, -b) (a, b)) = 𝟘 := by
    rw [ev_gMul i hi, h, RingOps.mul_zero]
  have hcalc : gMul (a, -b) (a, b) = (a * a + b * b, 0) := by
    simp only [gMul, Int.neg_mul, Prod.mk.injEq]
    constructor
    · omega
    · rw [Int.mul_comm b a]; omega
  rw [hcalc] at hprod
  simp only [evGauss, CharZeroCommRing.ofInt_zero, RingOps.zero_mul,
             CharZeroCommRing.add_zero] at hprod
  exact CharZeroCommRing.ofInt_inj (K := K) (a * a + b * b) 0
    (hprod.trans CharZeroCommRing.ofInt_zero.symm)

private theorem unit_inj (i : K) (hi : i *ᵣ i = ~ᵣ 𝟙) (u v : Phase5)
    (h : evGauss i (gaussOfPhase u) = evGauss i (gaussOfPhase v)) : u = v := by
  let d := gSub (gaussOfPhase u) (gaussOfPhase v)
  have he : evGauss i d = 𝟘 := by rw [ev_sub, h, RingOps.sub_self]
  have hn := conj_zero i hi d.1 d.2 he
  have check : ∀ p q : Phase5,
      let e := gSub (gaussOfPhase p) (gaussOfPhase q);
      e.1 * e.1 + e.2 * e.2 = 0 → p = q := by decide
  exact check u v hn

private def small (a : GaussInt) (n : Int) : Prop :=
  -n ≤ a.1 ∧ a.1 ≤ n ∧ -n ≤ a.2 ∧ a.2 ≤ n

private theorem small_g (u : Phase5) : small (gaussOfPhase u) 1 := by
  have check : ∀ p : Phase5,
      -1 ≤ (gaussOfPhase p).1 ∧ (gaussOfPhase p).1 ≤ 1 ∧
      -1 ≤ (gaussOfPhase p).2 ∧ (gaussOfPhase p).2 ≤ 1 := by decide
  exact check u

private theorem sm_sub (a b : GaussInt) (m n : Int) (h : small a m) (k : small b n) :
    small (gSub a b) (m + n) := by
  rcases h with ⟨h1, h2, h3, h4⟩
  rcases k with ⟨k1, k2, k3, k4⟩
  exact ⟨by dsimp [gSub]; omega, by dsimp [gSub]; omega,
         by dsimp [gSub]; omega, by dsimp [gSub]; omega⟩

private theorem sm_add (a b : GaussInt) (m n : Int) (h : small a m) (k : small b n) :
    small (gAdd a b) (m + n) := by
  rcases h with ⟨h1, h2, h3, h4⟩
  rcases k with ⟨k1, k2, k3, k4⟩
  exact ⟨by dsimp [gAdd]; omega, by dsimp [gAdd]; omega,
         by dsimp [gAdd]; omega, by dsimp [gAdd]; omega⟩

private def normObstruction (a b c d : Int) : Int :=
  let re := a * a - b * b + 2 * c * d
  let im := 2 * a * b - c * c + d * d
  re * re + im * im

private theorem cyclo (z i : K) (hi : i *ᵣ i = ~ᵣ 𝟙) (hz : z *ᵣ z = i)
    (p q : GaussInt) (hp : small p 4) (hq : small q 2)
    (rel : evGauss i p = z *ᵣ evGauss i q) : q = (0, 0) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  have hsq : evGauss i (a, b) *ᵣ evGauss i (a, b) =
             (z *ᵣ evGauss i (c, d)) *ᵣ (z *ᵣ evGauss i (c, d)) := by rw [rel]
  have hlhs : evGauss i (a, b) *ᵣ evGauss i (a, b) = evGauss i (gMul (a, b) (a, b)) :=
    (ev_gMul i hi (a, b) (a, b)).symm
  have hrhs : (z *ᵣ evGauss i (c, d)) *ᵣ (z *ᵣ evGauss i (c, d)) =
              evGauss i (gMul (0, 1) (gMul (c, d) (c, d))) := by
    rw [RingOps.mul_four, hz, ← ev_gMul i hi (c, d) (c, d), ev_gMul i hi (0, 1)]
    have hevi : evGauss i (0, 1) = i := by
      simp only [evGauss, CharZeroCommRing.ofInt_zero, CharZeroCommRing.ofInt_one,
                 RingOps.one_mul, RingOps.zero_add]
    rw [hevi]
  rw [hlhs, hrhs] at hsq
  have hsub : evGauss i (gSub (gMul (a, b) (a, b)) (gMul (0, 1) (gMul (c, d) (c, d)))) = 𝟘 := by
    rw [ev_sub, hsq, RingOps.sub_self]
  have hcoords : gSub (gMul (a, b) (a, b)) (gMul (0, 1) (gMul (c, d) (c, d))) =
                 (a * a - b * b + 2 * c * d, 2 * a * b - c * c + d * d) := by
    simp only [gSub, gMul, Prod.mk.injEq]
    constructor
    · rw [Int.mul_assoc 2 c d, Int.mul_comm d c]; omega
    · rw [Int.mul_assoc 2 a b, Int.mul_comm b a]; omega
  rw [hcoords] at hsub
  have hn : normObstruction a b c d = 0 := conj_zero i hi _ _ hsub
  rcases hp with ⟨ha1, ha2, hb1, hb2⟩
  rcases hq with ⟨hc1, hc2, hd1, hd2⟩
  let aa : Fin 9 := ⟨(a + 4).toNat, by omega⟩
  let bb : Fin 9 := ⟨(b + 4).toNat, by omega⟩
  let cc : Fin 5 := ⟨(c + 2).toNat, by omega⟩
  let dd : Fin 5 := ⟨(d + 2).toNat, by omega⟩
  have cert : ∀ s t : Fin 9, ∀ u v : Fin 5,
      normObstruction ((s.val : Int) - 4) ((t.val : Int) - 4)
                      ((u.val : Int) - 2) ((v.val : Int) - 2) = 0 →
      u.val = 2 ∧ v.val = 2 := by decide
  have ha : (aa.val : Int) - 4 = a := by dsimp [aa]; omega
  have hbb : (bb.val : Int) - 4 = b := by dsimp [bb]; omega
  have hc : (cc.val : Int) - 2 = c := by dsimp [cc]; omega
  have hdd : (dd.val : Int) - 2 = d := by dsimp [dd]; omega
  have res := cert aa bb cc dd
  rw [ha, hbb, hc, hdd] at res
  obtain ⟨hc0, hd0⟩ := res hn
  exact Prod.ext (by omega) (by omega)

/-- Exact Cramer minor identities over any commutative ring `K`. -/
private theorem cramer_left (α β A B C D U V : K)
    (h1 : (α *ᵣ A) +ᵣ (β *ᵣ B) = U) (h2 : (α *ᵣ C) +ᵣ (β *ᵣ D) = V) :
    (U *ᵣ D) -ᵣ (V *ᵣ B) = α *ᵣ ((A *ᵣ D) -ᵣ (C *ᵣ B)) := by
  rw [← h1, ← h2, RingOps.right_distrib, RingOps.right_distrib]
  have hbb : (β *ᵣ B) *ᵣ D = (β *ᵣ D) *ᵣ B := by
    rw [CharZeroCommRing.mul_assoc, CharZeroCommRing.mul_comm B D, ← CharZeroCommRing.mul_assoc]
  rw [hbb, RingOps.sub, RingOps.neg_add_rev, RingOps.add_four,
      CharZeroCommRing.add_neg, CharZeroCommRing.add_zero,
      RingOps.left_sub_distrib, CharZeroCommRing.mul_assoc, CharZeroCommRing.mul_assoc]
  rfl

private theorem cramer_right (α β A B C D U V : K)
    (h1 : (α *ᵣ A) +ᵣ (β *ᵣ B) = U) (h2 : (α *ᵣ C) +ᵣ (β *ᵣ D) = V) :
    (A *ᵣ V) -ᵣ (C *ᵣ U) = β *ᵣ ((A *ᵣ D) -ᵣ (C *ᵣ B)) := by
  rw [← h1, ← h2, CharZeroCommRing.left_distrib, CharZeroCommRing.left_distrib]
  have haa : A *ᵣ (α *ᵣ C) = C *ᵣ (α *ᵣ A) := by
    rw [← CharZeroCommRing.mul_assoc, CharZeroCommRing.mul_comm A α,
        CharZeroCommRing.mul_assoc, CharZeroCommRing.mul_comm A C,
        ← CharZeroCommRing.mul_assoc, CharZeroCommRing.mul_comm α C, CharZeroCommRing.mul_assoc]
  rw [haa, RingOps.sub, RingOps.neg_add_rev, RingOps.add_four,
      CharZeroCommRing.add_neg, RingOps.zero_add,
      RingOps.left_sub_distrib]
  have h1' : A *ᵣ (β *ᵣ D) = β *ᵣ (A *ᵣ D) := by
    rw [← CharZeroCommRing.mul_assoc, CharZeroCommRing.mul_comm A β, CharZeroCommRing.mul_assoc]
  have h2' : C *ᵣ (β *ᵣ B) = β *ᵣ (C *ᵣ B) := by
    rw [← CharZeroCommRing.mul_assoc, CharZeroCommRing.mul_comm C β, CharZeroCommRing.mul_assoc]
  rw [h1', h2']; rfl

/-- Each pair of even-parity rows supplies a Gaussian 2×2 minor. If two global scalars
    `(α, β)` reach the odd-parity amplitude `ζ₈`, every such minor collapses identically. -/
private theorem collapse (z i : K) (hi : i *ᵣ i = ~ᵣ 𝟙) (hz : z *ᵣ z = i) (α β : K)
    (a b c d m n u v : Phase5)
    (h1 : (α *ᵣ evGauss i (gaussOfPhase a)) +ᵣ (β *ᵣ evGauss i (gaussOfPhase b)) =
          evGauss i (gaussOfPhase u))
    (h2 : (α *ᵣ evGauss i (gaussOfPhase c)) +ᵣ (β *ᵣ evGauss i (gaussOfPhase d)) =
          evGauss i (gaussOfPhase v))
    (h3 : (α *ᵣ evGauss i (gaussOfPhase m)) +ᵣ (β *ᵣ evGauss i (gaussOfPhase n)) = z) :
    phaseMul a v = phaseMul c u := by
  let A := evGauss i (gaussOfPhase a); let B := evGauss i (gaussOfPhase b)
  let C := evGauss i (gaussOfPhase c); let D := evGauss i (gaussOfPhase d)
  let M := evGauss i (gaussOfPhase m); let N := evGauss i (gaussOfPhase n)
  let U := evGauss i (gaussOfPhase u); let V := evGauss i (gaussOfPhase v)
  let wedge := gSub (gaussOfPhase (phaseMul a d)) (gaussOfPhase (phaseMul c b))
  let p := gSub (gaussOfPhase (phaseMul m (phaseMul u d))) (gaussOfPhase (phaseMul m (phaseMul v b)))
  let q := gSub (gaussOfPhase (phaseMul n (phaseMul a v))) (gaussOfPhase (phaseMul n (phaseMul c u)))
  have hwedge : evGauss i wedge = (A *ᵣ D) -ᵣ (C *ᵣ B) := by
    simp only [wedge, ev_sub, ev_mul i hi, A, B, C, D]
  have hp : evGauss i p = M *ᵣ (α *ᵣ ((A *ᵣ D) -ᵣ (C *ᵣ B))) := by
    simp only [p, ev_sub, ev_mul i hi, M, D, B]
    rw [← RingOps.left_sub_distrib, cramer_left α β A B C D U V h1 h2]
  have hq : evGauss i q = N *ᵣ (β *ᵣ ((A *ᵣ D) -ᵣ (C *ᵣ B))) := by
    simp only [q, ev_sub, ev_mul i hi, N, A, C]
    rw [← RingOps.left_sub_distrib, cramer_right α β A B C D U V h1 h2]
  have eqn : evGauss i (gAdd p q) = z *ᵣ evGauss i wedge := by
    rw [ev_add, hp, hq, hwedge, ← h3, RingOps.right_distrib]
    rw [← CharZeroCommRing.mul_assoc M α, CharZeroCommRing.mul_comm M α,
        ← CharZeroCommRing.mul_assoc N β, CharZeroCommRing.mul_comm N β]
  have hzero : wedge = (0, 0) := cyclo z i hi hz (gAdd p q) wedge
    (sm_add _ _ 2 2 (sm_sub _ _ 1 1 (small_g _) (small_g _)) (sm_sub _ _ 1 1 (small_g _) (small_g _)))
    (sm_sub _ _ 1 1 (small_g _) (small_g _)) eqn
  have hdet : (A *ᵣ D) -ᵣ (C *ᵣ B) = 𝟘 := by
    rw [← hwedge, hzero]
    simp only [evGauss, CharZeroCommRing.ofInt_zero, RingOps.zero_mul, CharZeroCommRing.add_zero]
  have hminor : (A *ᵣ V) -ᵣ (C *ᵣ U) = 𝟘 := by
    rw [cramer_right α β A B C D U V h1 h2, hdet, RingOps.mul_zero]
  have heq : A *ᵣ V = C *ᵣ U := RingOps.eq_of_sub_eq_zero hminor
  apply unit_inj i hi
  rw [ev_mul i hi, ev_mul i hi]
  exact heq

end Algebra

/-! ## Part 3: Affine 3-Qubit Stabilizer Rays & 60-Ray / 19-Orbit Certificate -/

abbrev Basis3 := Fin 8

def parity3 (m x : Basis3) : Bool :=
  let n := m.val &&& x.val
  (n % 2 + n / 2 % 2 + n / 4 % 2) % 2 == 1

def inAffineSupport (cuts : List (Basis3 × Bool)) (x : Basis3) : Bool :=
  cuts.all (fun c => parity3 c.1 x == c.2)

def isAffineFlat4 (a b c d : Bool) : Bool :=
  a.toNat + b.toNat + c.toNat + d.toNat != 3

private theorem even_flat (cuts : List (Basis3 × Bool)) :
    isAffineFlat4 (inAffineSupport cuts 0) (inAffineSupport cuts 3)
                  (inAffineSupport cuts 5) (inAffineSupport cuts 6) := by
  induction cuts with
  | nil => decide
  | cons cut tail ih =>
    have step : ∀ m : Basis3, ∀ t a b c d : Bool, isAffineFlat4 a b c d →
        isAffineFlat4 ((parity3 m 0 == t) && a) ((parity3 m 3 == t) && b)
                      ((parity3 m 5 == t) && c) ((parity3 m 6 == t) && d) := by decide
    exact step cut.1 cut.2 _ _ _ _ ih

/-- Canonical 3-qubit affine stabilizer column (affine support, affine `i`-phase bit,
    arbitrary sign function — strictly containing all quadratic stabilizer phases). -/
structure StabilizerColumn where
  cuts : List (Basis3 × Bool)
  imagMask : Basis3
  imagOffset : Bool
  sign : Basis3 → Bool

def phaseSymbol (on imag neg : Bool) : Phase5 :=
  if on then ⟨1 + imag.toNat + 2 * neg.toNat, by cases imag <;> cases neg <;> decide⟩ else 0

def colSymbol (s : StabilizerColumn) (x : Basis3) : Phase5 :=
  phaseSymbol (inAffineSupport s.cuts x) (xor (parity3 s.imagMask x) s.imagOffset) (s.sign x)

def imagBit (a : Phase5) : Nat := (a.val - 1) % 2

def eligibleEvenSlice (a b c d : Phase5) : Bool :=
  isAffineFlat4 (a.val != 0) (b.val != 0) (c.val != 0) (d.val != 0) &&
  (a.val == 0 || b.val == 0 || c.val == 0 || d.val == 0 ||
   (imagBit a + imagBit b + imagBit c + imagBit d) % 2 == 0)

private theorem column_even_eligible (s : StabilizerColumn) :
    eligibleEvenSlice (colSymbol s 0) (colSymbol s 3) (colSymbol s 5) (colSymbol s 6) := by
  have hp : ∀ m : Basis3, ∀ o : Bool,
      xor (xor (xor (xor (parity3 m 0) o) (xor (parity3 m 3) o))
               (xor (parity3 m 5) o)) (xor (parity3 m 6) o) = false := by decide
  have check : ∀ a b c d i j k l p q r t : Bool,
      isAffineFlat4 a b c d → xor (xor (xor i j) k) l = false →
      eligibleEvenSlice (phaseSymbol a i p) (phaseSymbol b j q)
                        (phaseSymbol c k r) (phaseSymbol d l t) := by decide
  exact check _ _ _ _ _ _ _ _ _ _ _ _ (even_flat s.cuts) (hp s.imagMask s.imagOffset)

def pack4 (a b c d : Phase5) : Nat := a.val + 5 * b.val + 25 * c.val + 125 * d.val
def unpackAt (w j : Nat) : Phase5 := ⟨w / 5 ^ j % 5, by omega⟩
def pick4 (a b c d : Phase5) (j : Fin 4) : Phase5 := #[a, b, c, d][j.val]!

private theorem unpack_pack (a b c d : Phase5) (j : Fin 4) :
    unpackAt (pack4 a b c d) j = pick4 a b c d j := by
  have h : ∀ a b c d : Phase5, ∀ j : Fin 4, unpackAt (pack4 a b c d) j = pick4 a b c d j := by
    decide
  exact h a b c d j

def normalizeRay (a b c d : Phase5) : Nat :=
  let fst := if a.val != 0 then a else if b.val != 0 then b else if c.val != 0 then c else d
  let inv : Phase5 := ⟨1 + (5 - fst.val) % 4, by omega⟩
  pack4 (phaseMul inv a) (phaseMul inv b) (phaseMul inv c) (phaseMul inv d)

def orbitRep (w : Nat) : Nat :=
  let a := unpackAt w 0; let b := unpackAt w 1; let c := unpackAt w 2; let d := unpackAt w 3
  [ normalizeRay a b c d, normalizeRay a b d c, normalizeRay a c b d
  , normalizeRay a c d b, normalizeRay a d b c, normalizeRay a d c b ].min?.getD 0

structure OrbitCertRow where
  word : Nat
  rep : Nat
  size : Nat
  witness : Nat
  deriving Inhabited

def orbitCount : Nat := 19

def orbitRows : Array OrbitCertRow := #[
  ⟨1,1,1,1⟩,     ⟨5,5,3,1⟩,     ⟨6,6,3,1⟩,     ⟨11,11,3,2⟩,   ⟨16,16,3,1⟩,
  ⟨21,21,3,1⟩,   ⟨25,5,3,2⟩,    ⟨26,6,3,1⟩,    ⟨30,30,3,1⟩,   ⟨51,11,3,1⟩,
  ⟨55,55,6,1⟩,   ⟨76,16,3,1⟩,   ⟨80,80,3,1⟩,   ⟨101,21,3,1⟩,  ⟨105,55,6,1⟩,
  ⟨125,5,3,3⟩,   ⟨126,6,3,1⟩,   ⟨130,30,3,1⟩,  ⟨150,30,3,2⟩,  ⟨156,156,1,1⟩,
  ⟨166,166,3,1⟩, ⟨186,186,3,3⟩, ⟨196,196,6,1⟩, ⟨206,166,3,1⟩, ⟨216,216,3,1⟩,
  ⟨236,196,6,2⟩, ⟨246,246,3,1⟩, ⟨251,11,3,1⟩,  ⟨255,55,6,1⟩,  ⟨275,55,6,2⟩,
  ⟨286,186,3,2⟩, ⟨296,196,6,1⟩, ⟨306,186,3,1⟩, ⟨316,316,3,1⟩, ⟨336,316,3,2⟩,
  ⟨346,346,6,1⟩, ⟨356,196,6,1⟩, ⟨366,346,6,1⟩, ⟨376,16,3,1⟩,  ⟨380,80,3,1⟩,
  ⟨400,80,3,2⟩,  ⟨406,166,3,1⟩, ⟨416,216,3,1⟩, ⟨436,316,3,3⟩, ⟨446,346,6,1⟩,
  ⟨456,216,3,1⟩, ⟨466,466,1,1⟩, ⟨486,346,6,2⟩, ⟨496,496,3,1⟩, ⟨501,21,3,1⟩,
  ⟨505,55,6,1⟩,  ⟨525,55,6,2⟩,  ⟨536,196,6,2⟩, ⟨546,246,3,1⟩, ⟨556,196,6,1⟩,
  ⟨566,346,6,1⟩, ⟨586,346,6,2⟩, ⟨596,496,3,1⟩, ⟨606,246,3,1⟩, ⟨616,496,3,1⟩
]

def targetEvenPhase (j : Nat) : Phase5 := if j = 0 then 1 else 2

def minorRejects (w h : Nat) : Bool :=
  let a := h / 4; let b := h % 4
  a < b && b < 4 && decide (phaseMul (unpackAt w a) (targetEvenPhase b) ≠
                            phaseMul (unpackAt w b) (targetEvenPhase a))

def lookupRay (w : Nat) : OrbitCertRow :=
  (orbitRows.toList.find? (fun r => r.word == w)).getD default

def validCertRow (r : OrbitCertRow) : Bool :=
  r.word > 0 && r.word < 625 &&
  normalizeRay (unpackAt r.word 0) (unpackAt r.word 1)
               (unpackAt r.word 2) (unpackAt r.word 3) == r.word &&
  eligibleEvenSlice (unpackAt r.word 0) (unpackAt r.word 1)
                    (unpackAt r.word 2) (unpackAt r.word 3) &&
  orbitRep r.word == r.rep &&
  (orbitRows.toList.filter (fun s => s.rep == r.rep)).length == r.size &&
  minorRejects r.word r.witness

/-- Certificate completeness: all 60 canonical even-parity stabilizer rays decompose cleanly
    into 19 permutation orbits, each carrying a verified 2×2-minor obstruction witness. -/
theorem orbit_partition :
    orbitRows.size = 60 ∧
    orbitRows.toList.all validCertRow ∧
    (orbitRows.toList.filter (fun r => r.word == r.rep)).length = orbitCount := by
  decide

private theorem ray_coverage : ∀ a b c d : Phase5,
    eligibleEvenSlice a b c d → pack4 a b c d ≠ 0 →
    let r := lookupRay (normalizeRay a b c d)
    r.word = normalizeRay a b c d ∧ minorRejects (pack4 a b c d) r.witness := by
  decide

def evenRow (j : Fin 4) : Basis3 := #[0, 3, 5, 6][j.val]!

private theorem even_minor_obstruction (s : StabilizerColumn) (h : colSymbol s 0 ≠ 0) :
    ∃ a b : Fin 4,
      phaseMul (colSymbol s (evenRow a)) (targetEvenPhase b) ≠
      phaseMul (colSymbol s (evenRow b)) (targetEvenPhase a) := by
  let a := colSymbol s 0; let b := colSymbol s 3
  let c := colSymbol s 5; let d := colSymbol s 6
  have ha : a.val ≠ 0 := fun q => h (Fin.ext q)
  have hnz : pack4 a b c d ≠ 0 := by unfold pack4; omega
  let w := pack4 a b c d
  let r := lookupRay (normalizeRay a b c d)
  have hr := (ray_coverage a b c d (column_even_eligible s) hnz).2
  change minorRejects w r.witness = true at hr
  simp only [minorRejects, Bool.and_eq_true, decide_eq_true_eq] at hr
  rcases hr with ⟨⟨hlt, hfour⟩, hne⟩
  let j : Fin 4 := ⟨r.witness / 4, by omega⟩
  let k : Fin 4 := ⟨r.witness % 4, by omega⟩
  have hget (t : Fin 4) : unpackAt w t = colSymbol s (evenRow t) := by
    rw [unpack_pack]
    rcases t with ⟨t, ht⟩
    match t with | 0 | 1 | 2 | 3 => rfl
  exact ⟨j, k, by simpa only [← hget j, ← hget k] using hne⟩

def hammingWeight3 (x : Basis3) : Nat := x.val % 2 + x.val / 2 % 2 + x.val / 4 % 2

/-- Unnormalized `|T⟩⊗³` magic-state amplitude `ζ₈^{wt(x)}` on `x ∈ {0,1}³`. -/
def t3Amp {K : Type} [CharZeroCommRing K] (z : K) (x : Basis3) : K :=
  RingOps.pow z (hammingWeight3 x)

/-- Main Theorem: Over ANY characteristic-zero commutative ring `K` containing a primitive
    8th root of unity `z` (`z⁴ = -1`, including `ℂ`), NO linear combination of two 3-qubit
    affine stabilizer states with arbitrary scalars `α, β ∈ K` equals `|T⟩⊗³`.
    Equivalently, the exact stabilizer rank satisfies `χ(|T⟩⊗³) ≥ 3`. -/
theorem t3_rank_at_least_three {K : Type} [CharZeroCommRing K]
    (z : K) (hz : RingOps.pow z 4 = CharZeroCommRing.neg CharZeroCommRing.one)
    (s t : StabilizerColumn) (α β : K) :
    ¬ ∀ x : Basis3,
      CharZeroCommRing.add
        (CharZeroCommRing.mul α (evGauss (CharZeroCommRing.mul z z) (gaussOfPhase (colSymbol s x))))
        (CharZeroCommRing.mul β (evGauss (CharZeroCommRing.mul z z) (gaussOfPhase (colSymbol t x)))) =
      t3Amp z x := by
  intro decomp
  let i := CharZeroCommRing.mul z z
  have hi : CharZeroCommRing.mul i i = CharZeroCommRing.neg CharZeroCommRing.one := by
    have h4 : RingOps.pow z 4 = CharZeroCommRing.mul i i := by
      simp only [RingOps.pow, CharZeroCommRing.mul_one, i, CharZeroCommRing.mul_assoc]
    exact h4.symm.trans hz
  have hev0 : evGauss i (gaussOfPhase 0) = CharZeroCommRing.zero := by
    change CharZeroCommRing.add (CharZeroCommRing.ofInt 0)
      (CharZeroCommRing.mul (CharZeroCommRing.ofInt 0) i) = CharZeroCommRing.zero
    rw [CharZeroCommRing.ofInt_zero, RingOps.zero_mul, CharZeroCommRing.add_zero]
  have hev1 : evGauss i (gaussOfPhase 1) = CharZeroCommRing.one := by
    change CharZeroCommRing.add (CharZeroCommRing.ofInt 1)
      (CharZeroCommRing.mul (CharZeroCommRing.ofInt 0) i) = CharZeroCommRing.one
    rw [CharZeroCommRing.ofInt_one, CharZeroCommRing.ofInt_zero, RingOps.zero_mul,
        CharZeroCommRing.add_zero]
  have hevi : evGauss i (gaussOfPhase 2) = i := by
    change CharZeroCommRing.add (CharZeroCommRing.ofInt 0)
      (CharZeroCommRing.mul (CharZeroCommRing.ofInt 1) i) = i
    rw [CharZeroCommRing.ofInt_zero, CharZeroCommRing.ofInt_one, RingOps.one_mul, RingOps.zero_add]
  have htarg (j : Fin 4) : t3Amp z (evenRow j) = evGauss i (gaussOfPhase (targetEvenPhase j)) := by
    have hw : ∀ k : Fin 4, hammingWeight3 (evenRow k) = if k.val = 0 then 0 else 2 := by decide
    unfold t3Amp targetEvenPhase
    rw [hw]
    split
    · simp only [RingOps.pow]; exact hev1.symm
    · simp only [RingOps.pow, CharZeroCommRing.mul_one]; exact hevi.symm
  have hodd : t3Amp z 1 = z := by
    have hw1 : hammingWeight3 1 = 1 := by decide
    rw [t3Amp, hw1]; simp only [RingOps.pow, CharZeroCommRing.mul_one]
  have hbad (p q : StabilizerColumn) (u v : K) (hn : colSymbol p 0 ≠ 0)
      (dec : ∀ x : Basis3,
        CharZeroCommRing.add
          (CharZeroCommRing.mul u (evGauss i (gaussOfPhase (colSymbol p x))))
          (CharZeroCommRing.mul v (evGauss i (gaussOfPhase (colSymbol q x)))) = t3Amp z x) :
      False := by
    obtain ⟨j, k, hne⟩ := even_minor_obstruction p hn
    exact hne (collapse z i hi rfl u v _ _ _ _ _ _ _ _
      ((dec (evenRow j)).trans (htarg j))
      ((dec (evenRow k)).trans (htarg k))
      ((dec 1).trans hodd))
  if hs : colSymbol s 0 = 0 then
    if ht : colSymbol t 0 = 0 then
      have h0 := decomp 0
      rw [hs, ht, hev0, RingOps.mul_zero, RingOps.mul_zero, CharZeroCommRing.add_zero] at h0
      have hone : t3Amp z 0 = CharZeroCommRing.one := rfl
      rw [hone] at h0
      have himp : (0 : Int) = 1 :=
        CharZeroCommRing.ofInt_inj (K := K) 0 1
          ((CharZeroCommRing.ofInt_zero.trans h0).trans CharZeroCommRing.ofInt_one.symm)
      exact (by decide : (0 : Int) ≠ 1) himp
    else
      apply hbad t s β α ht
      intro x
      rw [CharZeroCommRing.add_comm]
      exact decomp x
  else
    exact hbad s t α β hs decomp

end Wirkung
