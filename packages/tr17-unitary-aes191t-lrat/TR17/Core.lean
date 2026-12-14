/- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved. -/
import Init

namespace TR17

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- Constructive structural equality & ordering on `Int` (ZERO axioms, zero `Int.decEq` choice). -/
def intEq : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => a == b
  | Int.negSucc a, Int.negSucc b => a == b
  | _, _ => false

theorem intEq_eq_true (a b : Int) (h : intEq a b = true) : a = b := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y =>
      simp only [intEq] at h
      rw [Nat.eq_of_beq_eq_true h]
    | negSucc y => simp [intEq] at h
  | negSucc x =>
    cases b with
    | ofNat y => simp [intEq] at h
    | negSucc y =>
      simp only [intEq] at h
      rw [Nat.eq_of_beq_eq_true h]

theorem intEq_ne_zero (a : Int) (h : intEq a 0 = false) : a ≠ 0 := by
  intro heq; subst heq; cases h

def intLe : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => decide (a ≤ b)
  | Int.negSucc _, Int.ofNat _ => true
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc a, Int.negSucc b => decide (b ≤ a)

/-- Exact bit-extraction from `Nat`. -/
def bitAt (x i : Nat) : Nat := (x >>> i) &&& 1

/-- Exact bit-parity of the low 20 bits of `v`. -/
def parity20 (v : Nat) : Nat :=
  let v := v ^^^ (v >>> 16)
  let v := v ^^^ (v >>> 8)
  let v := v ^^^ (v >>> 4)
  let v := v ^^^ (v >>> 2)
  (v ^^^ (v >>> 1)) % 2

/-- Exact Hamming weight (popcount) over the low `n` bits of `x`. -/
def popcntN : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (x % 2) + popcntN n (x / 2)

/-- Exact binomial C(w, 2) via Pascal recurrence. -/
def choose2 : Nat → Nat
  | 0 => 0
  | k + 1 => choose2 k + k

/-- Exact binomial C(w, 3) via Pascal recurrence. -/
def choose3 : Nat → Nat
  | 0 => 0
  | k + 1 => choose3 k + choose2 k

private theorem mod8_parity_aux (w : Nat) :
    (w % 2 = (w + 6 * choose2 w + 4 * choose3 w) % 8) ∧
    (choose2 w % 2 = if w % 4 = 2 ∨ w % 4 = 3 then 1 else 0) := by
  induction w with
  | zero => decide
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [choose2, choose3]
    have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases h4 with hk | hk | hk | hk
    · have hk1 : (k + 1) % 4 = 1 := by omega
      simp [hk, hk1] at h2 ⊢; constructor <;> omega
    · have hk1 : (k + 1) % 4 = 2 := by omega
      simp [hk, hk1] at h2 ⊢; constructor <;> omega
    · have hk1 : (k + 1) % 4 = 3 := by omega
      simp [hk, hk1] at h2 ⊢; constructor <;> omega
    · have hk1 : (k + 1) % 4 = 0 := by omega
      simp [hk, hk1] at h2 ⊢; constructor <;> omega

/-- Theorem 0.1 (Universal Mod-8 Parity Binomial Expansion):
    For EVERY `w : Nat`, `w % 2 = (w + 6 * C(w, 2) + 4 * C(w, 3)) % 8`. -/
theorem mod8_parity_binomial (w : Nat) :
    w % 2 = (w + 6 * choose2 w + 4 * choose3 w) % 8 :=
  (mod8_parity_aux w).1

/-- Exact integer-weighted discrete tail mass for values `>= thr`. -/
def tailMass (thr : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (v, w) :: tl => (if thr ≤ v then w else 0) + tailMass thr tl

/-- Exact integer-weighted moment sum `sum_{(v,w)} w * f v`. -/
def momentSum (f : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (v, w) :: tl => w * f v + momentSum f tl

/-- Theorem 0.2 (Universal Constructive Finite-Sum Monotone Markov Inequality):
    For ANY non-negative integer-weighted distribution `xs`, ANY threshold `thr`,
    and ANY monotone weight function `f : Nat → Nat` (`a ≤ b → f a ≤ f b`),
      `f thr * tailMass thr xs ≤ momentSum f xs`. -/
theorem markov_monotone_nat (f : Nat → Nat)
    (hmono : ∀ a b, a ≤ b → f a ≤ f b)
    (thr : Nat) (xs : List (Nat × Nat)) :
    f thr * tailMass thr xs ≤ momentSum f xs := by
  induction xs with
  | nil => simp [tailMass, momentSum]
  | cons hd tl ih =>
    rcases hd with ⟨v, w⟩
    simp only [tailMass, momentSum, Nat.mul_add]
    by_cases h : thr ≤ v
    · simp only [h, ↓reduceIte]
      have hfv : f thr ≤ f v := hmono thr v h
      have hmul : f thr * w ≤ w * f v := by
        rw [Nat.mul_comm (f thr) w]
        exact Nat.mul_le_mul_left w hfv
      exact Nat.add_le_add hmul ih
    · simp only [h, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
      exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem pow_ratio_step (rNum rDen : Nat) (hge : rDen ≤ rNum) (M v : Nat) (hv : v < M) :
    rNum ^ v * rDen ^ (M - v) ≤ rNum ^ (v + 1) * rDen ^ (M - (v + 1)) := by
  have hsub : M - v = (M - (v + 1)) + 1 := by omega
  rw [hsub, Nat.pow_succ rDen, Nat.pow_succ rNum]
  have e1 : rNum ^ v * (rDen ^ (M - (v + 1)) * rDen) = (rNum ^ v * rDen ^ (M - (v + 1))) * rDen := by
    rw [Nat.mul_assoc]
  have e2 : (rNum ^ v * rNum) * rDen ^ (M - (v + 1)) = (rNum ^ v * rDen ^ (M - (v + 1))) * rNum := by
    rw [Nat.mul_assoc, Nat.mul_comm rNum (rDen ^ (M - (v + 1))), ← Nat.mul_assoc]
  rw [e1, e2]
  exact Nat.mul_le_mul_left _ hge

theorem pow_ratio_monotone (rNum rDen : Nat) (hge : rDen ≤ rNum) (M : Nat) :
    ∀ a b, a ≤ b → b ≤ M →
      rNum ^ a * rDen ^ (M - a) ≤ rNum ^ b * rDen ^ (M - b) := by
  intro a b hab hbM
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m ham ih =>
    exact Nat.le_trans (ih (by omega)) (pow_ratio_step rNum rDen hge M m (by omega))

/-- Theorem 0.3 (Universal Rational Cramér-Chernoff Inequality — Constructive, Zero Floats, Zero `Real.exp`!):
    With `f(v) = rNum ^ (min v M) * rDen ^ (M - min v M)` (`rDen ≤ rNum`), for any `thr ≤ M`:
      `(rNum ^ thr * rDen ^ (M - thr)) * tailMass thr xs ≤ momentSum f xs`. -/
theorem markov_rational_chernoff (rNum rDen M thr : Nat)
    (hge : rDen ≤ rNum) (hthr : thr ≤ M) (xs : List (Nat × Nat)) :
    (rNum ^ thr * rDen ^ (M - thr)) * tailMass thr xs ≤
      momentSum (fun v => rNum ^ (min v M) * rDen ^ (M - min v M)) xs := by
  have hmono : ∀ a b, a ≤ b →
      rNum ^ (min a M) * rDen ^ (M - min a M) ≤ rNum ^ (min b M) * rDen ^ (M - min b M) := by
    intro a b hab
    exact pow_ratio_monotone rNum rDen hge M (min a M) (min b M) (by omega) (by omega)
  have hbase := markov_monotone_nat (fun v => rNum ^ (min v M) * rDen ^ (M - min v M)) hmono thr xs
  have hmin : min thr M = thr := by omega
  simpa [hmin] using hbase

/-- Count of `u < n` satisfying `u < L ∧ (u + b) % Q < L` (exact Kronecker circle-interval overlap). -/
def kroneckerCount (Q L b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => kroneckerCount Q L b n + (if n < L ∧ (n + b) % Q < L then 1 else 0)

def kroneckerClosed (Q L b : Nat) : Nat :=
  let d := if b ≤ Q - b then b else Q - b
  if d < L then L - d else 0

private theorem kroneckerCount_eq_range (Q L b n : Nat) (_hQ : 0 < Q) (h2L : 2 * L ≤ Q) (hb : b < Q) (hn : n ≤ Q) :
    kroneckerCount Q L b n =
      if b ≤ Q - b then
        if b < L then min n (L - b) else 0
      else
        if Q - b < L then min n L - (Q - b) else 0 := by
  induction n with
  | zero =>
    simp only [kroneckerCount]
    split <;> split <;> simp
  | succ k ih =>
    have hkle : k ≤ Q := by omega
    rw [kroneckerCount, ih hkle]
    by_cases hside : b ≤ Q - b
    · simp only [hside, ↓reduceIte]
      by_cases hbl : b < L
      · simp only [hbl, ↓reduceIte]
        by_cases h1 : k < L - b
        · have hmod : (k + b) % Q = k + b := Nat.mod_eq_of_lt (by omega)
          have hcond : k < L ∧ (k + b) % Q < L := ⟨by omega, by omega⟩
          simp only [hcond, and_self, ↓reduceIte]; clear hcond hmod; omega
        · have hnot : ¬ (k < L ∧ (k + b) % Q < L) := by
            intro ⟨hkL, hmodL⟩
            have hmod : (k + b) % Q = k + b := Nat.mod_eq_of_lt (by omega)
            omega
          simp only [hnot, ↓reduceIte]; clear hnot; omega
      · simp only [hbl, ↓reduceIte]
        have hnot : ¬ (k < L ∧ (k + b) % Q < L) := by
          intro ⟨hkL, hmodL⟩
          have hmod : (k + b) % Q = k + b := Nat.mod_eq_of_lt (by omega)
          omega
        simp only [hnot, ↓reduceIte]
    · simp only [hside, ↓reduceIte]
      by_cases hqbl : Q - b < L
      · simp only [hqbl, ↓reduceIte]
        by_cases h1a : Q - b ≤ k
        · by_cases h1b : k < L
          · have hmod : (k + b) % Q = k + b - Q := by
              have hlt : k + b - Q < Q := by omega
              have hadd : k + b = (k + b - Q) + Q := by omega
              calc (k + b) % Q = ((k + b - Q) + Q) % Q := congrArg (· % Q) hadd
                _ = (k + b - Q) % Q := Nat.add_mod_right _ _
                _ = k + b - Q := Nat.mod_eq_of_lt hlt
            have hcond : k < L ∧ (k + b) % Q < L := ⟨by omega, by omega⟩
            simp only [hcond, and_self, ↓reduceIte]; clear hcond hmod; omega
          · have hnot : ¬ (k < L ∧ (k + b) % Q < L) := fun ⟨hkL, _⟩ => h1b hkL
            simp only [hnot, ↓reduceIte]; clear hnot; omega
        · have hnot : ¬ (k < L ∧ (k + b) % Q < L) := by
            intro ⟨hkL, hmodL⟩
            have hmod : (k + b) % Q = k + b := Nat.mod_eq_of_lt (by omega)
            omega
          simp only [hnot, ↓reduceIte]; clear hnot; omega
      · simp only [hqbl, ↓reduceIte]
        have hnot : ¬ (k < L ∧ (k + b) % Q < L) := by
          intro ⟨hkL, hmodL⟩
          have hmod : (k + b) % Q = k + b := Nat.mod_eq_of_lt (by omega)
          omega
        simp only [hnot, ↓reduceIte]

/-- Theorem 0.4 (Universal Kronecker Circle-Interval Overlap Theorem):
    For ALL `Q, L, b : Nat` with `0 < Q`, `2 * L ≤ Q`, and `b < Q`,
      `kroneckerCount Q L b Q = kroneckerClosed Q L b`. -/
theorem kronecker_interval_overlap (Q L b : Nat) (hQ : 0 < Q) (h2L : 2 * L ≤ Q) (hb : b < Q) :
    kroneckerCount Q L b Q = kroneckerClosed Q L b := by
  rw [kroneckerCount_eq_range Q L b Q hQ h2L hb (Nat.le_refl Q)]
  unfold kroneckerClosed
  by_cases hside : b ≤ Q - b
  · simp only [hside, ↓reduceIte]
    by_cases hbl : b < L
    · simp only [hbl, ↓reduceIte]; omega
    · simp only [hbl, ↓reduceIte]
  · simp only [hside, ↓reduceIte]
    by_cases hqbl : Q - b < L
    · simp only [hqbl, ↓reduceIte]; omega
    · simp only [hqbl, ↓reduceIte]

/-- Tree-balanced accumulator-free binary exponentiation (depth <= 14, zero `exponentiation.threshold` warning!). -/
def powNatGo : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | f + 1, b, e =>
    if e == 0 then 1
    else
      let h := powNatGo f b (e / 2)
      let hh := h * h
      if e % 2 == 1 then hh * b else hh

def powNat (b e : Nat) : Nat := powNatGo 14 b e

/-- Tree-balanced range universal quantifier (depth <= 13). -/
def allRangeGo : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, hi, p => if lo < hi then p lo else true
  | f + 1, lo, hi, p =>
    if hi ≤ lo then true
    else if hi == lo + 1 then p lo
    else
      let mid := (lo + hi) / 2
      allRangeGo f lo mid p && allRangeGo f mid hi p

def allRange (n : Nat) (p : Nat → Bool) : Bool := allRangeGo 13 0 n p

/-- Tree-balanced range Nat sum (depth <= 13, ZERO linear thunk chains!). -/
def sumRangeGo : Nat → Nat → Nat → (Nat → Nat) → Nat
  | 0, lo, hi, f => if lo < hi then f lo else 0
  | fuel + 1, lo, hi, f =>
    if hi ≤ lo then 0
    else if hi == lo + 1 then f lo
    else
      let mid := (lo + hi) / 2
      sumRangeGo fuel lo mid f + sumRangeGo fuel mid hi f

def sumRange (n : Nat) (f : Nat → Nat) : Nat := sumRangeGo 13 0 n f

/-- Exact GF(2^8) multiplication modulo AES polynomial `0x11b`. -/
def gf256MulStep : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, r => r
  | k + 1, a, b, r =>
    let r' := if b &&& 1 = 1 then r ^^^ a else r
    let a1 := (a <<< 1) &&& 0xFF
    let a' := if (a &&& 0x80) ≠ 0 then a1 ^^^ 0x1B else a1
    gf256MulStep k a' (b >>> 1) r'

def gf256Mul (a b : Nat) : Nat := gf256MulStep 8 a b 0

def gf256Inv (x : Nat) : Nat :=
  if x = 0 then 0
  else
    let r := x
    let r := gf256Mul (gf256Mul r r) x
    let r := gf256Mul (gf256Mul r r) x
    let r := gf256Mul (gf256Mul r r) x
    let r := gf256Mul (gf256Mul r r) x
    let r := gf256Mul (gf256Mul r r) x
    let r := gf256Mul (gf256Mul r r) x
    gf256Mul r r

def aesSbox (x : Nat) : Nat :=
  let v := gf256Inv x
  let r1 := ((v <<< 1) ||| (v >>> 7)) &&& 0xFF
  let r2 := ((v <<< 2) ||| (v >>> 6)) &&& 0xFF
  let r3 := ((v <<< 3) ||| (v >>> 5)) &&& 0xFF
  let r4 := ((v <<< 4) ||| (v >>> 4)) &&& 0xFF
  v ^^^ r1 ^^^ r2 ^^^ r3 ^^^ r4 ^^^ 0x63

/-- O(8)-step literal binary lookup tree for `aesSbox`, proven 256/256 identical to `aesSbox`. -/
inductive BTree where
  | leaf (v : Nat)
  | node (l r : BTree)

def btreeGet : Nat → BTree → Nat → Nat
  | 0, BTree.leaf v, _ => v
  | d + 1, BTree.node l r, k => if k % 2 == 0 then btreeGet d l (k / 2) else btreeGet d r (k / 2)
  | _, _, _ => 0

def aesSboxTree : BTree := (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 99) (BTree.leaf 205)) (BTree.node (BTree.leaf 9) (BTree.leaf 186))) (BTree.node (BTree.node (BTree.leaf 183) (BTree.leaf 224)) (BTree.node (BTree.leaf 208) (BTree.leaf 225)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 202) (BTree.leaf 96)) (BTree.node (BTree.leaf 83) (BTree.leaf 112))) (BTree.node (BTree.node (BTree.leaf 4) (BTree.leaf 231)) (BTree.node (BTree.leaf 81) (BTree.leaf 140))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 48) (BTree.leaf 196)) (BTree.node (BTree.leaf 82) (BTree.leaf 232))) (BTree.node (BTree.node (BTree.leaf 52) (BTree.leaf 194)) (BTree.node (BTree.leaf 69) (BTree.leaf 155)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 173) (BTree.leaf 70)) (BTree.node (BTree.leaf 106) (BTree.leaf 97))) (BTree.node (BTree.node (BTree.leaf 7) (BTree.leaf 108)) (BTree.node (BTree.leaf 188) (BTree.leaf 65)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 242) (BTree.leaf 95)) (BTree.node (BTree.leaf 27) (BTree.leaf 28))) (BTree.node (BTree.node (BTree.leaf 54) (BTree.leaf 73)) (BTree.node (BTree.leaf 67) (BTree.leaf 105)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 250) (BTree.leaf 34)) (BTree.node (BTree.leaf 32) (BTree.leaf 72))) (BTree.node (BTree.node (BTree.leaf 24) (BTree.leaf 141)) (BTree.node (BTree.leaf 146) (BTree.leaf 191))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 254) (BTree.leaf 100)) (BTree.node (BTree.leaf 41) (BTree.leaf 75))) (BTree.node (BTree.node (BTree.leaf 113) (BTree.leaf 145)) (BTree.node (BTree.leaf 80) (BTree.leaf 206)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 156) (BTree.leaf 222)) (BTree.node (BTree.leaf 74) (BTree.leaf 134))) (BTree.node (BTree.node (BTree.leaf 235) (BTree.leaf 101)) (BTree.node (BTree.leaf 16) (BTree.leaf 176))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 119) (BTree.leaf 19)) (BTree.node (BTree.leaf 44) (BTree.leaf 37))) (BTree.node (BTree.node (BTree.leaf 147) (BTree.leaf 58)) (BTree.node (BTree.leaf 170) (BTree.leaf 152)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 201) (BTree.leaf 79)) (BTree.node (BTree.leaf 0) (BTree.leaf 181))) (BTree.node (BTree.node (BTree.leaf 35) (BTree.leaf 55)) (BTree.node (BTree.leaf 64) (BTree.leaf 137))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 103) (BTree.leaf 126)) (BTree.node (BTree.leaf 214) (BTree.leaf 116))) (BTree.node (BTree.node (BTree.leaf 229) (BTree.leaf 172)) (BTree.node (BTree.leaf 2) (BTree.leaf 135)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 162) (BTree.leaf 184)) (BTree.node (BTree.leaf 190) (BTree.leaf 87))) (BTree.node (BTree.node (BTree.leaf 128) (BTree.leaf 244)) (BTree.node (BTree.leaf 218) (BTree.leaf 45)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 111) (BTree.leaf 68)) (BTree.node (BTree.leaf 90) (BTree.leaf 180))) (BTree.node (BTree.node (BTree.leaf 247) (BTree.leaf 36)) (BTree.node (BTree.leaf 51) (BTree.leaf 142)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 71) (BTree.leaf 144)) (BTree.node (BTree.leaf 177) (BTree.leaf 246))) (BTree.node (BTree.node (BTree.leaf 5) (BTree.leaf 78)) (BTree.node (BTree.leaf 56) (BTree.leaf 66))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 171) (BTree.leaf 25)) (BTree.node (BTree.leaf 47) (BTree.leaf 139))) (BTree.node (BTree.node (BTree.leaf 49) (BTree.leaf 228)) (BTree.node (BTree.leaf 159) (BTree.leaf 40)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 114) (BTree.leaf 11)) (BTree.node (BTree.leaf 88) (BTree.leaf 29))) (BTree.node (BTree.node (BTree.leaf 178) (BTree.leaf 174)) (BTree.node (BTree.leaf 243) (BTree.leaf 187)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 124) (BTree.leaf 12)) (BTree.node (BTree.leaf 131) (BTree.leaf 120))) (BTree.node (BTree.node (BTree.leaf 253) (BTree.leaf 50)) (BTree.node (BTree.leaf 239) (BTree.leaf 248)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 130) (BTree.leaf 129)) (BTree.node (BTree.leaf 209) (BTree.leaf 62))) (BTree.node (BTree.node (BTree.leaf 199) (BTree.leaf 200)) (BTree.node (BTree.leaf 163) (BTree.leaf 161))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 167)) (BTree.node (BTree.leaf 59) (BTree.leaf 221))) (BTree.node (BTree.node (BTree.leaf 165) (BTree.leaf 211)) (BTree.node (BTree.leaf 249) (BTree.leaf 30)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 212) (BTree.leaf 238)) (BTree.node (BTree.leaf 203) (BTree.leaf 53))) (BTree.node (BTree.node (BTree.leaf 18) (BTree.leaf 86)) (BTree.node (BTree.leaf 182) (BTree.leaf 153)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 107) (BTree.leaf 151)) (BTree.node (BTree.leaf 110) (BTree.leaf 166))) (BTree.node (BTree.node (BTree.leaf 63) (BTree.leaf 6)) (BTree.node (BTree.leaf 77) (BTree.leaf 217)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 89) (BTree.leaf 42)) (BTree.node (BTree.leaf 252) (BTree.leaf 3))) (BTree.node (BTree.node (BTree.leaf 150) (BTree.leaf 213)) (BTree.node (BTree.leaf 157) (BTree.leaf 230))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 215) (BTree.leaf 93)) (BTree.node (BTree.leaf 227) (BTree.leaf 189))) (BTree.node (BTree.node (BTree.leaf 216) (BTree.leaf 149)) (BTree.node (BTree.leaf 60) (BTree.leaf 85)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 164) (BTree.leaf 94)) (BTree.node (BTree.leaf 76) (BTree.leaf 193))) (BTree.node (BTree.node (BTree.leaf 39) (BTree.leaf 122)) (BTree.node (BTree.leaf 255) (BTree.leaf 84))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 123) (BTree.leaf 236)) (BTree.node (BTree.leaf 26) (BTree.leaf 46))) (BTree.node (BTree.node (BTree.leaf 38) (BTree.leaf 10)) (BTree.node (BTree.leaf 251) (BTree.leaf 17)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 125) (BTree.leaf 220)) (BTree.node (BTree.leaf 237) (BTree.leaf 102))) (BTree.node (BTree.node (BTree.leaf 195) (BTree.leaf 109)) (BTree.node (BTree.leaf 143) (BTree.leaf 13))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 43) (BTree.leaf 61)) (BTree.node (BTree.leaf 179) (BTree.leaf 31))) (BTree.node (BTree.node (BTree.leaf 241) (BTree.leaf 98)) (BTree.node (BTree.leaf 127) (BTree.leaf 233)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 175) (BTree.leaf 20)) (BTree.node (BTree.leaf 57) (BTree.leaf 185))) (BTree.node (BTree.node (BTree.leaf 226) (BTree.leaf 234)) (BTree.node (BTree.leaf 33) (BTree.leaf 15)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 197) (BTree.leaf 23)) (BTree.node (BTree.leaf 160) (BTree.leaf 198))) (BTree.node (BTree.node (BTree.leaf 204) (BTree.leaf 92)) (BTree.node (BTree.leaf 133) (BTree.leaf 148)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 240) (BTree.leaf 136)) (BTree.node (BTree.leaf 91) (BTree.leaf 14))) (BTree.node (BTree.node (BTree.leaf 154) (BTree.leaf 169)) (BTree.node (BTree.leaf 245) (BTree.leaf 104))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 118) (BTree.leaf 115)) (BTree.node (BTree.leaf 132) (BTree.leaf 138))) (BTree.node (BTree.node (BTree.leaf 21) (BTree.leaf 121)) (BTree.node (BTree.leaf 168) (BTree.leaf 223)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 192) (BTree.leaf 219)) (BTree.node (BTree.leaf 207) (BTree.leaf 158))) (BTree.node (BTree.node (BTree.leaf 117) (BTree.leaf 8)) (BTree.node (BTree.leaf 210) (BTree.leaf 22)))))))))
def aesSboxFast (x : Nat) : Nat := btreeGet 8 aesSboxTree x

theorem aesSboxFast_exact_256 : allRange 256 (fun x => aesSboxFast x == aesSbox x) = true := by
  decide

def rotl32 (x s : Nat) : Nat :=
  let x := x &&& 0xFFFFFFFF
  (((x <<< s) ||| (x >>> (32 - s))) &&& 0xFFFFFFFF)

def rotl64 (x s : Nat) : Nat :=
  let x := x &&& 0xFFFFFFFFFFFFFFFF
  (((x <<< s) ||| (x >>> (64 - s))) &&& 0xFFFFFFFFFFFFFFFF)

def rotr64 (x s : Nat) : Nat :=
  let x := x &&& 0xFFFFFFFFFFFFFFFF
  (((x >>> s) ||| (x <<< (64 - s))) &&& 0xFFFFFFFFFFFFFFFF)

end TR17
