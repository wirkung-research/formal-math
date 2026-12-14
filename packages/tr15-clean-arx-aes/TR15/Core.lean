/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import Init

namespace TR15

set_option maxRecDepth 8192
set_option maxHeartbeats 0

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

/-- Exact binomial C(w, 2) defined constructively via Pascal recurrence. -/
def choose2 : Nat → Nat
  | 0 => 0
  | k + 1 => choose2 k + k

/-- Exact binomial C(w, 3) defined constructively via Pascal recurrence. -/
def choose3 : Nat → Nat
  | 0 => 0
  | k + 1 => choose3 k + choose2 k

/-- Verify Pascal recurrence equals closed-form `2 * choose2 w = w * (w - 1)`. -/
theorem two_mul_choose2 (w : Nat) : 2 * choose2 w = w * (w - 1) := by
  induction w with
  | zero => rfl
  | succ k ih =>
    simp only [choose2, Nat.mul_add, ih, Nat.add_sub_cancel]
    cases k with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have e1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
        rw [Nat.mul_comm (m + 1 + 1) (m + 1), Nat.mul_add (m + 1) m 2, Nat.mul_comm (m + 1) 2]
      rw [e1]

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

/-- Universal constructive mod-8 parity binomial expansion:
    for EVERY natural number `w`,
      w % 2 = (w + 6 * C(w, 2) + 4 * C(w, 3)) % 8. -/
theorem mod8_parity_binomial (w : Nat) :
    w % 2 = (w + 6 * choose2 w + 4 * choose3 w) % 8 :=
  (mod8_parity_aux w).1

/-- Exact bit-extraction from `Nat`. -/
def bitAt (x i : Nat) : Nat := (x >>> i) &&& 1

/-- Exact GF(2^8) multiplication modulo AES polynomial x^8 + x^4 + x^3 + x + 1 (0x11b). -/
def gf256MulStep (i : Nat) (a b r : Nat) : Nat :=
  match i with
  | 0 => r
  | k + 1 =>
    let r' := if b &&& 1 = 1 then r ^^^ a else r
    let hi := a &&& 0x80
    let a1 := (a <<< 1) &&& 0xFF
    let a' := if hi ≠ 0 then a1 ^^^ 0x1B else a1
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

/-- Constructive structural equality on `Int`. -/
def intEq : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => a == b
  | Int.negSucc a, Int.negSucc b => a == b
  | _, _ => false

end TR15
