-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungMM444Obstructions.Split
namespace Wirkung.MM444Obstructions.Profile
open Wirkung.MM444Obstructions.Split
abbrev Table := Nat → Array (List Nat)
def column (tbl : Table) (j : Nat) := (tbl (j/48)).getD (j%48) []
def combine (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i::s => f i ^^^ combine f s
theorem combineImage (g : Grid) (tbl : Table) (l : List Nat) :
    packet g 4096 (combine (fun i => pack (column tbl i)) l) =
    combine (fun i => image g (column tbl i)) l := by
  induction l with
  | nil => exact packetZero g 4096
  | cons i l ih => simp only [combine, packetXor, imagePack, ih]
theorem clearBit (i : Nat) (l : List Nat) (h : i ∉ l) :
    (combine (fun j => 2^j) l).testBit i = false := by
  induction l with
  | nil => simp [combine]
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at h
    simp [combine, Nat.testBit_xor, Nat.testBit_two_pow, h.1, Ne.symm h.1, ih h.2]
theorem distinctNonzero {l : List Nat} (h : l.Nodup) (hn : l ≠ []) :
    combine (fun j => 2^j) l ≠ 0 := by
  cases l with
  | nil => contradiction
  | cons i s =>
    intro he
    have test := congrArg (fun (x : Nat) => x.testBit i) he
    simp only [List.nodup_cons] at h
    simp [combine,Nat.testBit_xor,Nat.testBit_two_pow,clearBit i s h.1] at test
theorem sameCombine (f h : Nat → Nat) (l : List Nat) (agree : ∀ i ∈ l, f i = h i) :
    combine f l = combine h l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [combine]; rw [agree i (by simp), ih (fun j hj => agree j (by simp [hj]))]
/-- A rank-r basis is an independent list of r original columns which
spans every column. Coefficients in a binary dependence are 0 or 1. -/
structure Basis (tbl : Table) (n r : Nat) where
  indices : List Nat
  count : indices.length = r
  valid : ∀ i ∈ indices, i < n
  unique : indices.Nodup
  independent : ∀ l : List Nat, l.Nodup → l ≠ [] → (∀ i ∈ l, i ∈ indices) →
    combine (fun j => pack (column tbl j)) l ≠ 0
  spans : ∀ i < n, ∃ l : List Nat, (∀ j ∈ l, j ∈ indices) ∧
    combine (fun j => pack (column tbl j)) l = pack (column tbl i)
theorem separated (g : Grid) (tbl : Table) (selected : Nat → Prop)
    (left : ∀ i, selected i → image g (column tbl i) = 2^i) (l : List Nat)
    (h : l.Nodup) (hn : l ≠ []) (hs : ∀ i ∈ l, selected i) :
    combine (fun j => pack (column tbl j)) l ≠ 0 := by
  intro zero
  have eq := congrArg (packet g 4096) zero
  rw [combineImage, packetZero, sameCombine _ _ l (fun i hi => left i (hs i hi))] at eq
  exact distinctNonzero h hn eq
end Wirkung.MM444Obstructions.Profile

namespace Wirkung.MM444Obstructions.Profile
open Wirkung.MM444Obstructions.Split
def chosen (mask n : Nat) := (List.range n).filter fun i => mask.testBit i
theorem memChosen (mask n i : Nat) : i ∈ chosen mask n ↔ i<n ∧ mask.testBit i = true := by
  simp [chosen]
def covers (g : Grid) (tbl : Table) (deps : Nat → List Nat) (m i : Nat) : Bool :=
  if m.testBit i then decide (image g (column tbl i) = 2^i)
  else (deps i).all (fun j => decide (j<i) && m.testBit j) &&
       decide (combine (fun j => pack (column tbl j)) (deps i) = pack (column tbl i))
/-- Evaluate long dependency lists against already checked packed columns. -/
def coversWords (g : Grid) (tbl : Table) (w : Nat → Nat) (deps : Nat → List Nat)
    (m i : Nat) : Bool :=
  if m.testBit i then decide (image g (column tbl i) = 2^i)
  else (deps i).all (fun j => decide (j<i) && m.testBit j) &&
       decide (combine w (deps i) = w i)
theorem coversFromWords {g tbl w deps m i} (n : Nat) (hi : i < n)
    (ok : ∀ j < n, w j = pack (column tbl j))
    (h : coversWords g tbl w deps m i = true) : covers g tbl deps m i = true := by
  cases bit : m.testBit i with
  | true => simpa [covers, coversWords, bit] using h
  | false =>
    simp only [coversWords, bit, Bool.false_eq_true, ↓reduceIte,
               Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [covers, bit, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨h.1, ?_⟩
    have conv := sameCombine w (fun j => pack (column tbl j)) (deps i) (by
      intro j hj
      have a := List.all_eq_true.mp h.1 j hj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at a
      exact ok j (Nat.lt_trans a.1 hi))
    exact conv.symm.trans (h.2.trans (ok i hi))
private theorem rangeUnique (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.range_succ,List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro i hi j hj
    have e : j = n := by simpa using hj
    subst j
    exact Nat.ne_of_lt (List.mem_range.mp hi)
def fromChecks (g : Grid) (tbl : Table) (deps : Nat → List Nat) (m n r : Nat)
    (cnt : (chosen m n).length = r) (chk : ∀ i < n, covers g tbl deps m i = true) : Basis tbl n r where
  indices := chosen m n
  count := cnt
  valid i h := ((memChosen m n i).mp h).1
  unique := List.Pairwise.filter _ (rangeUnique n)
  independent l h hn hs := separated g tbl (fun i => i ∈ chosen m n) (by
    intro i hi
    obtain ⟨le,bit⟩ := (memChosen m n i).mp hi
    simpa [covers,bit] using chk i le) l h hn hs
  spans i le := by
    have h := chk i le
    cases b : m.testBit i with
    | true =>
      refine ⟨[i], ?_, ?_⟩
      · intro j hj; have eq : j=i := by simpa using hj
        subst j; exact (memChosen m n i).mpr ⟨le,b⟩
      · simp [combine]
    | false =>
      simp only [covers,b,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at h
      refine ⟨deps i,?_,h.2⟩
      intro j hj
      have hh := List.all_eq_true.mp h.1 j hj
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
      exact (memChosen m n j).mpr ⟨Nat.lt_trans hh.1 le, hh.2⟩
end Wirkung.MM444Obstructions.Profile
namespace Wirkung.MM444Obstructions.Profile
theorem chosenSucc (m n : Nat) :
    (chosen m (n+1)).length = (chosen m n).length + (if m.testBit n then 1 else 0) := by
  simp only [chosen,List.range_succ,List.filter_append,List.length_append,List.filter_cons,List.filter_nil]
  cases m.testBit n <;> simp
def addCount (m offset initial : Nat) : Nat → Nat
 | 0 => initial
 | k+1 => addCount m offset initial k + (if m.testBit (offset+k) then 1 else 0)
theorem countBlock {m offset n : Nat} (h : (chosen m offset).length = n) (k : Nat) :
    (chosen m (offset+k)).length = addCount m offset n k := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Nat.add_succ,chosenSucc,ih];rfl
end Wirkung.MM444Obstructions.Profile
