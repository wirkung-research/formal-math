-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungMM444Obstructions.Split
namespace Wirkung.MM444Obstructions.Packed
open Wirkung.MM444Obstructions.Split
/-- Each tensor coordinate stores 141 linear functionals in a 144-bit word. -/
def gridOf (p : Nat) : Grid := fun i => (p >>> (i*144)) % (2^144)
def project (p stride : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (p >>> (x * stride * 144)) ^^^ project p stride xs
theorem line (p stride off k : Nat) (hk : k < 144) (xs : List Nat)
    (bounds : ∀ x ∈ xs, off+x*stride < 4096) :
    (image (gridOf p) (xs.map fun x => off+x*stride)).testBit k =
    (project p stride xs).testBit (off*144+k) := by
  induction xs with
  | nil => simp [image,project]
  | cons x xs ih =>
    have h := bounds x (by simp)
    simp only [List.map_cons,image,if_pos h,cell,gridOf,Nat.testBit_xor,
      Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and,Nat.testBit_shiftRight,
      project,ih (fun y hy => bounds y (by simp [hy]))]
    congr 2 <;> omega
def stride (a : Nat) := if a=0 then 256 else if a=1 then 16 else 1
def offset (a i j : Nat) := if a=0 then 16*i+j else if a=1 then 256*i+j else 256*i+16*j
def pts (a i j : Nat) (s : List Nat) := s.map fun x => offset a i j+x*stride a
theorem ptsU (s : List Nat) (i j : Nat) : coords s [i] [j] = pts 0 i j s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    change (x*256+i*16+j) :: coords s [i] [j] = (16*i+j+x*256)::pts 0 i j s
    rw [ih];congr 1 <;> omega
theorem ptsV (s : List Nat) (i j : Nat) : coords [i] s [j] = pts 1 i j s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    simp [coords,pts,offset,stride] at ih ⊢
    exact ⟨by omega, ih⟩
theorem ptsW (s : List Nat) (i j : Nat) : coords [i] [j] s = pts 2 i j s := by
  simp [coords,pts,offset,stride]
  intro x hx; omega
def repeat16 (gap : Nat) : Nat :=
  let two := 1 ||| (1 <<< gap)
  let four := two ||| (two <<< (2*gap))
  let eight := four ||| (four <<< (4*gap))
  eight ||| (eight <<< (8*gap))
def keep (a : Nat) := if a=0 then repeat16 2304 * repeat16 144 else
  if a=1 then repeat16 36864 * repeat16 144 else repeat16 36864 * repeat16 2304
def hasOffsets (a : Nat) :=
  (List.range 16).all fun i => (List.range 16).all fun j => (keep a).testBit (offset a i j * 144)
theorem mask0 : hasOffsets 0 = true := by rfl
theorem mask1 : hasOffsets 1 = true := by rfl
theorem mask2 : hasOffsets 2 = true := by rfl
def check (p a k : Nat) (s : List Nat) := project p (stride a) s &&& (keep a <<< k) = 0
theorem clear (p a i j k : Nat) (s : List Nat) (ha : a<3) (hi : i ∈ List.range 16) (hj : j ∈ List.range 16)
    (hk : k<144) (hs : ∀ x ∈ s, x<16) (h : check p a k s) :
    (image (gridOf p) (pts a i j s)).testBit k = false := by
  have hoff : hasOffsets a = true := by
    rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with e|e|e <;> subst a
    exact mask0
    exact mask1
    exact mask2
  have yes := List.all_eq_true.mp (List.all_eq_true.mp hoff i hi) j hj
  rw [pts,line p _ _ _ hk s]
  · have zz := congrArg (fun x : Nat => x.testBit (offset a i j*144+k)) h
    change ((project p (stride a) s &&& (keep a <<< k)).testBit _) = _ at zz
    simpa [Nat.testBit_and,Nat.testBit_shiftLeft,yes] using zz
  · intro x hx
    have := hs x hx
    have := List.mem_range.mp hi
    have := List.mem_range.mp hj
    rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with e|e|e <;> subst a <;> simp [offset,stride] <;> omega
theorem supported (f : Form) (i : Nat) (h : i ∈ support f) : i<16 :=
  List.mem_range.mp (List.mem_filter.mp h).1
theorem extraU (p k : Nat) (t : Term) (hk : k<144)
    (v : check p 1 k (support t.v)) (w : check p 2 k (support t.w)) :
    extraZero (gridOf p) t 0 k = true := by
  simp only [extraZero,extras,List.all_flatMap]
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  change ([coords [i] [j] (support t.w),coords [i] (support t.v) [j]].all fun c => !(image (gridOf p) c).testBit k) = true
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,Bool.not_eq_true',ptsW,ptsV]
  exact ⟨clear _ 2 _ _ _ _ (by decide) hi hj hk (supported _) w, clear _ 1 _ _ _ _ (by decide) hi hj hk (supported _) v⟩
theorem extraV (p k : Nat) (t : Term) (hk : k<144)
    (u : check p 0 k (support t.u)) (w : check p 2 k (support t.w)) :
    extraZero (gridOf p) t 1 k = true := by
  simp only [extraZero,extras,List.all_flatMap]
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  change ([coords [i] [j] (support t.w),coords (support t.u) [i] [j]].all fun c => !(image (gridOf p) c).testBit k) = true
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,Bool.not_eq_true',ptsW,ptsU]
  exact ⟨clear _ 2 _ _ _ _ (by decide) hi hj hk (supported _) w, clear _ 0 _ _ _ _ (by decide) hi hj hk (supported _) u⟩
theorem extraW (p k : Nat) (t : Term) (hk : k<144)
    (u : check p 0 k (support t.u)) (v : check p 1 k (support t.v)) :
    extraZero (gridOf p) t 2 k = true := by
  simp only [extraZero,extras,List.all_flatMap]
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  change ([coords [i] (support t.v) [j],coords (support t.u) [i] [j]].all fun c => !(image (gridOf p) c).testBit k) = true
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,Bool.not_eq_true',ptsV,ptsU]
  exact ⟨clear _ 1 _ _ _ _ (by decide) hi hj hk (supported _) v, clear _ 0 _ _ _ _ (by decide) hi hj hk (supported _) u⟩
end Wirkung.MM444Obstructions.Packed
