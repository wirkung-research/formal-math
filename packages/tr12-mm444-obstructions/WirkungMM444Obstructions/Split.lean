-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungMM444Obstructions.Brent
namespace Wirkung.MM444Obstructions.Split
/-- Coordinate identity for a lifted split. The two first factors have sum
u+2*d. Their second and third factors have common reductions v and w.
The two cross corrections can therefore be overapproximated by arbitrary
integer matrices on their two axes. No inverse of 2 occurs. -/
private theorem twice (z : Int) : 2*z = z+z := by omega
private theorem fourfold (z : Int) : 4*z = (z+z)+(z+z) := by omega
theorem splitEntry (u v w d x y b c e f : Int) (sum : x+y = u+2*d) :
    y*(v+2*b)*(w+2*c)+x*(v+2*(b+e))*(w+2*(c+f)) =
    u*v*w + 2*(d*v*w+u*b*w+u*v*c+x*e*w+x*v*f) +
    4*((u+2*d)*b*c+d*(v*c+b*w)+x*(e*c+b*f+e*f)) := by
  have regroup : y*(v+2*b)*(w+2*c)+x*(v+2*(b+e))*(w+2*(c+f)) =
      (x+y)*(v+2*b)*(w+2*c) + 2*(x*e*w+x*v*f) + 4*(x*e*c+x*b*f+x*e*f) := by
    simp only [twice,fourfold,Int.mul_add,Int.add_mul]
    ac_rfl
  rw [regroup,sum]
  simp only [twice,fourfold,Int.mul_add,Int.add_mul]
  ac_rfl
end Wirkung.MM444Obstructions.Split

namespace Wirkung.MM444Obstructions.Split
open Wirkung.MM444Obstructions.Brent
abbrev Grid := Nat → Nat
def cell (g : Grid) (i : Nat) := g i
def image (g : Grid) : List Nat → Nat
  | [] => 0
  | i::s => (if i < 4096 then cell g i else 0) ^^^ image g s
def packet (g : Grid) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x => (if x.testBit n then cell g n else 0) ^^^ packet g n x
theorem packetXor (g : Grid) (n a b : Nat) :
    packet g n (a ^^^ b) = packet g n a ^^^ packet g n b := by
  induction n with
  | zero => simp [packet]
  | succ n ih =>
    simp only [packet, Nat.testBit_xor, ih]
    cases a.testBit n <;> cases b.testBit n <;> simp <;>
      first | ac_rfl | (rw [show (cell g n ^^^ packet g n a) ^^^ (cell g n ^^^ packet g n b) =
        (cell g n ^^^ cell g n) ^^^ (packet g n a ^^^ packet g n b) by ac_rfl]; simp)
theorem packetZero (g : Grid) (n : Nat) : packet g n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [packet,ih]
theorem packetSingle (g : Grid) (i n : Nat) :
    packet g n (2^i) = if i < n then cell g i else 0 := by
  induction n with
  | zero => simp [packet]
  | succ n ih =>
    simp only [packet, Nat.testBit_two_pow, ih]
    by_cases h : i = n
    · subst i; simp
    · by_cases k : i < n
      · simp [h, k, Nat.lt_trans k (Nat.lt_succ_self n)]
      · have hk : ¬ i < n+1 := by omega
        simp [h, k,hk]

def pack : List Nat → Nat
  | [] => 0
  | i::s => 2^i ^^^ pack s
theorem imagePack (g : Grid) (s : List Nat) : packet g 4096 (pack s) = image g s := by
  induction s with
  | nil => exact packetZero g 4096
  | cons i s ih => simp only [pack, image,packetXor,packetSingle,ih]
theorem correctionPacket (g : Grid) (cs : List (List Nat)) (xs : List Bool) :
    packet g 4096 (correction (cs.map pack) xs) = correction (cs.map (image g)) xs := by
  induction cs generalizing xs with
  | nil => exact packetZero g 4096
  | cons c cs ih =>
    cases xs with
    | nil => exact packetZero g 4096
    | cons x xs =>
      cases x <;> simp only [List.map,correction,Bool.false_eq_true,↓reduceIte,
        packetXor, imagePack, packetZero, ih]

def coords (u v w : List Nat) : List Nat :=
  u.flatMap fun i => v.flatMap fun j => w.map fun k => i*256+j*16+k
def support (a : Form) := (List.range 16).filter fun i => decide (a.getD i 0 % 2 = 1)
def columns (t : Term) : List (List Nat) :=
  let u := support t.u; let v := support t.v; let w := support t.w
  (List.range 16).map (fun i => coords [i] v w) ++
  (List.range 16).map (fun i => coords u [i] w) ++
  (List.range 16).map (fun i => coords u v [i])
/-- For a split on axis a, leave the two-factor cross corrections arbitrary.
For example a U-split has generators e_i⊗e_j⊗w and e_i⊗v⊗e_k. -/
def extras (t : Term) (a : Fin 3) : List (List Nat) :=
  let u := support t.u; let v := support t.v; let w := support t.w
  (List.range 16).flatMap fun i => (List.range 16).flatMap fun j =>
    match a.val with
    | 0 => [coords [i] [j] w, coords [i] v [j]]
    | 1 => [coords [i] [j] w, coords u [i] [j]]
    | _ => [coords [i] v [j], coords u [i] [j]]
def zero (g : Grid) (t : Term) := (columns t).all fun c => image g c == 0
def extraZero (g : Grid) (t : Term) (a : Fin 3) (lane : Nat) :=
  (extras t a).all fun c => !(image g c).testBit lane
theorem correctionBit (cs : List Nat) (xs : List Bool) (k : Nat)
    (h : cs.all (fun c => !(c.testBit k)) = true) : (correction cs xs).testBit k = false := by
  induction cs generalizing xs with
  | nil => simp [correction]
  | cons c cs ih =>
    simp only [List.all_cons,Bool.and_eq_true,Bool.not_eq_true'] at h
    cases xs with
    | nil => simp [correction]
    | cons x xs =>
      cases x <;> simp [correction, Nat.testBit_xor,ih xs h.2,h.1]
theorem impossible (g : Grid) (ts : List Term) (t : Term) (a : Fin 3) (k : Nat) (xs : List Bool)
    (base : ts.all (zero g) = true) (extra : extraZero g t a k = true)
    (odd : (packet g 4096 (planes ts).2).testBit k = true) :
    correction (((ts.flatMap columns) ++ extras t a).map pack) xs ≠ (planes ts).2 := by
  intro eq
  have hh : (((ts.flatMap columns ++ extras t a).map (image g)).all fun c => !(c.testBit k)) = true := by
    simp only [List.map_append,List.all_append,Bool.and_eq_true,List.all_map]
    refine ⟨?_,extra⟩
    rw [List.all_eq_true] at base ⊢
    intro c hc
    obtain ⟨term, hterm, hin⟩ := List.mem_flatMap.mp hc
    have hz := base term hterm
    change (columns term).all _ = true at hz
    have z := List.all_eq_true.mp hz c hin
    change (image g c == 0) = true at z
    have hz0 := Nat.eq_of_beq_eq_true z
    simp [hz0]
  have h := correctionBit _ xs k hh
  rw [← correctionPacket,eq,odd] at h
  contradiction
end Wirkung.MM444Obstructions.Split

namespace Wirkung.MM444Obstructions.Split
def block (g : Grid) (offset x initial : Nat) : Nat → Nat
  | 0 => initial
  | k+1 => (if x.testBit (offset+k) then cell g (offset+k) else 0) ^^^ block g offset x initial k
theorem packetBlock {g : Grid} {offset x s : Nat} (h : packet g offset x = s) (k : Nat) :
    packet g (offset+k) x = block g offset x s k := by
  induction k with
  | zero => exact h
  | succ k ih => exact congrArg (fun z => (if x.testBit (offset+k) then cell g (offset+k) else 0) ^^^ z) ih
end Wirkung.MM444Obstructions.Split

namespace Wirkung.MM444Obstructions.Split
/-- Each standard coefficient is one at (A_ij,B_jk,C_ik). -/
def target : Nat := pack ((List.range 4).flatMap fun i => (List.range 4).flatMap fun j =>
  (List.range 4).map fun k => (4*i+j)*256+(4*j+k)*16+4*i+k)
end Wirkung.MM444Obstructions.Split
