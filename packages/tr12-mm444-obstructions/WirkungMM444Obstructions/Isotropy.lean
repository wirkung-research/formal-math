-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungMM444Obstructions.Dyadic48
namespace Wirkung.MM444Obstructions.Isotropy
abbrev I := Fin 4
abbrev M := I → I → Int
def sum4 (f : I → Int) := f 0 + f 1 + f 2 + f 3
def mul (a b : M) : M := fun i j => sum4 (fun k => a i k * b k j)
def tr (a : M) := sum4 fun i => a i i
def scale (s : Int) (a : M) : M := fun i j => s * a i j
def eye : M := fun i j => if i = j then 1 else 0
theorem assoc (a b c : M) : mul (mul a b) c = mul a (mul b c) := by
  funext i j
  simp only [mul, sum4, Int.add_mul, Int.mul_add, Int.mul_assoc]
  ac_rfl
theorem cyclic (a b : M) : tr (mul a b) = tr (mul b a) := by
  simp only [tr,mul,sum4]
  ac_rfl
theorem leftScale (s : Int) (a b : M) : mul (scale s a) b = scale s (mul a b) := by
  funext i j
  simp only [mul, sum4, scale, Int.mul_add, Int.mul_assoc]
theorem rightScale (s : Int) (a b : M) : mul a (scale s b) = scale s (mul a b) := by
  funext i j
  simp only [mul, sum4, scale, Int.mul_add, Int.mul_left_comm]
theorem trScale (s : Int) (a : M) : tr (scale s a) = s * tr a := by
  simp only [tr, scale, sum4, Int.mul_add]
theorem leftId (a : M) : mul eye a = a := by
  funext ⟨i,hi⟩ j
  have cases4 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases cases4 with h|h|h|h <;> subst i <;> simp +decide [mul, eye, sum4]

def block (t : Wirkung.MM444Obstructions.Term) : M :=
  let m := fun (f : Wirkung.MM444Obstructions.Form) (i j : I) => f.getD (4*i.val+j.val) 0
  mul (mul (m t.u) (m t.v)) (fun i j => m t.w j i)
def blocks := Dyadic48.scheme.map block
def a := blocks.getD 0 (fun _ _ => 0)
def b := blocks.getD 11 (fun _ _ => 0)
theorem pairTrace : tr (mul a b) = 32 := by decide

/-- No rational change of basis integralizes both scaled term products.
P and Q are denominator-cleared inverse matrices, with QP = dI.
The term matrices below have the common scale eight. -/
theorem incompatible (P Q A B : M) (d : Int) (nz : d ≠ 0)
    (inv : mul Q P = scale d eye)
    (ha : mul (mul P a) Q = scale (8*d) A)
    (hb : mul (mul P b) Q = scale (8*d) B) : False := by
  have step (X : M) : tr (mul (mul P X) Q) = d * tr X := by
    rw [cyclic, ←assoc, inv, leftScale, leftId, trScale]
  have slide : mul (mul (mul P a) Q) (mul (mul P b) Q) =
       scale d (mul (mul P (mul a b)) Q) := by
    rw [assoc (mul P a) Q, ←assoc Q (mul P b), ←assoc Q P b, inv, leftScale, leftId,
        leftScale, rightScale, ←assoc (mul P a) b Q, assoc P a b]
  have h := congrArg tr slide
  rw [ha,hb,leftScale,rightScale,trScale,trScale,trScale,step,pairTrace] at h
  have rearr : d*d*(64*tr (mul A B)) = d*d*32 := by
    calc
      _ = 8*d*(8*d*tr (mul A B)) := by change d*d*((8*8)*_) = _; ac_rfl
      _ = _ := by rw [h]; ac_rfl
  have nonzero : d*d ≠ 0 := Int.mul_ne_zero nz nz
  have impossible := Int.eq_of_mul_eq_mul_left nonzero rearr
  omega
/-- Clearing a common odd denominator still leaves even = odd. -/
theorem incompatibleOdd (P Q A B : M) (d k : Int) (nz : d ≠ 0)
    (inv : mul Q P = scale d eye)
    (ha : mul (mul P (scale (2*k+1) a)) Q = scale (8*d) A)
    (hb : mul (mul P (scale (2*k+1) b)) Q = scale (8*d) B) : False := by
  let x := scale (2*k+1) a
  let y := scale (2*k+1) b
  have step (X : M) : tr (mul (mul P X) Q) = d * tr X := by
    rw [cyclic, ←assoc, inv, leftScale, leftId, trScale]
  have slide : mul (mul (mul P x) Q) (mul (mul P y) Q) =
       scale d (mul (mul P (mul x y)) Q) := by
    rw [assoc (mul P x) Q, ←assoc Q (mul P y), ←assoc Q P y, inv, leftScale, leftId,
        leftScale, rightScale, ←assoc (mul P x) y Q, assoc P x y]
  have h := congrArg tr slide
  change _ = _ at h
  change mul (mul P x) Q = _ at ha
  change mul (mul P y) Q = _ at hb
  rw [ha,hb,leftScale,rightScale,trScale,trScale,trScale,step] at h
  dsimp only [x,y] at h
  rw [leftScale,rightScale,trScale,trScale,pairTrace] at h
  have z : (d*d*32) * (2*tr (mul A B)) = (d*d*32)*((2*k+1)*(2*k+1)) := by
    calc
      _ = 8*d*(8*d*tr (mul A B)) := by
        change (d*d*(4*8))*(2*_) = (2*4)*d*(8*d*_); ac_rfl
      _ = _ := by rw [h]; ac_rfl
  have nonzero : d*d*32 ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero nz nz) (by decide)
  have parity := Int.eq_of_mul_eq_mul_left nonzero z
  rw [Int.add_mul,Int.mul_add,Int.mul_assoc,Int.one_mul,Int.mul_one] at parity
  omega
end Wirkung.MM444Obstructions.Isotropy
