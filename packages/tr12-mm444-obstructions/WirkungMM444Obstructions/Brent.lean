-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungMM444Obstructions.Tensor
namespace Wirkung.MM444Obstructions.Brent
/-- Each packed bit is one matrix-unit coordinate, c + 16*b + 256*a. -/
def mask (v : Form) := (List.range 16).foldl (fun m i =>
  if v.getD i 0 % 2 = 1 then m ||| (1 <<< i) else m) 0
def spread (m x stride : Nat) := (List.range 16).foldl (fun y i =>
  if m.testBit i then y ||| (x <<< (i*stride)) else y) 0
def outer (u v w : Nat) := spread u (spread v w 16) 256
def cols (t : Term) :=
  let u := mask t.u; let v := mask t.v; let w := mask t.w
  (List.range 16).map (fun i => outer (1 <<< i) v w) ++
  (List.range 16).map (fun i => outer u (1 <<< i) w) ++
  (List.range 16).map (fun i => outer u v (1 <<< i))
/-- Accumulate the low and high bit of every coefficient modulo four.
A target coefficient is zero or one, hence its high bit vanishes. -/
def planes (ts : List Term) : Nat × Nat :=
  ts.foldl (fun (s : Nat × Nat) t =>
    let z := outer (mask t.u) (mask t.v) (mask t.w)
    (s.1 ^^^ z, s.2 ^^^ (s.1 &&& z))) (0,0)
def foldBits : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => foldBits n (x ^^^ (x >>> (1 <<< n)))
def pair (p x : Nat) := (foldBits 12 (p &&& x)).testBit 0
theorem shiftXor (a b k : Nat) : (a ^^^ b) >>> k = (a >>> k) ^^^ (b >>> k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftRight, Nat.testBit_xor]
theorem foldXor (a b n : Nat) : foldBits n (a ^^^ b) = foldBits n a ^^^ foldBits n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [foldBits, shiftXor]
    rw [show (a ^^^ b ^^^ (a >>> (1 <<< n) ^^^ b >>> (1 <<< n))) =
       ((a ^^^ a >>> (1 <<< n)) ^^^ (b ^^^ b >>> (1 <<< n))) from by ac_rfl, ih]
theorem pairXor (p a b : Nat) : pair p (a ^^^ b) = (pair p a ^^ pair p b) := by
  simp only [pair,Nat.and_xor_distrib_left,foldXor,Nat.testBit_xor]

/-- Every binary assignment to the factor increments acts by XOR of its
selected Jacobian columns on the high plane. -/
def correction : List Nat → List Bool → Nat
  | c::cs,b::bs => (if b then c else 0) ^^^ correction cs bs
  | _,_ => 0
theorem orthogonal (p : Nat) (cs : List Nat) (bs : List Bool)
    (h : cs.all (fun c => !(pair p c)) = true) : pair p (correction cs bs) = false := by
  have zero : pair p 0 = false := by simp only [pair,Nat.and_zero]; decide
  induction cs generalizing bs with
  | nil => exact zero
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    cases bs with
    | nil => exact zero
    | cons b bs =>
      cases b <;> simp only [correction, Bool.false_eq_true, ↓reduceIte, pairXor, ih bs h.2, zero, h.1, Bool.false_xor]
theorem excludes (ts : List Term) (p : Nat)
    (h : (ts.flatMap cols).all (fun c => !(pair p c)) = true)
    (r : pair p (planes ts).2 = true) (bits : List Bool) :
    correction (ts.flatMap cols) bits ≠ (planes ts).2 := by
  intro eq
  have both := orthogonal p (ts.flatMap cols) bits h
  rw [eq,r] at both
  contradiction
end Wirkung.MM444Obstructions.Brent
