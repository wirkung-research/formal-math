/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code30.Coverage
import WirkungQutritQECCRecords.Code30.Representation

namespace Wirkung.QutritQECCRecords.Code30

open Wirkung.QutritQECCRecords
open F

local instance (priority := 2000) : LawfulBEq Nat where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem det_row (p j b : Nat) (hp : p < 30) (hj : j < 30) :
    detector p b j = encode H (fun u => readF (coef p u) b) 26 j := by
  have t := all_sites _ 30 j (allRep p hp) hj
  have eq : sums H (coef p) j 26 = checks[offset 30 p j]! := of_decide_eq_true t
  exact (congrArg (fun z => unpack z b) eq).symm.trans (unpackSums ..)

def used (j : Nat) :=
  let v := checks[j]!
  v.1.pos ||| v.1.minus ||| v.2.pos ||| v.2.minus

theorem no_overlap_masks : (List.range 29).all
    (fun i => (zeroMasks[i]! &&& used (i + 1)) == 0) = true := by decide

theorem absent (i b : Nat) (hi : i < 29) (ok : zeroMasks[i]!.testBit b = true) :
    unpack checks[i + 1]! b = pzero := by
  have h : (zeroMasks[i]! &&& used (i + 1)) = 0 :=
    beq_iff_eq.mp (all_sites _ 29 i no_overlap_masks hi)
  have := congrArg (fun x : Nat => x.testBit b) h
  simp only [Nat.testBit_and, Nat.zero_testBit, ok, Bool.true_and] at this
  simp only [used, Nat.testBit_or, Bool.or_eq_false_iff] at this
  simp [unpack, pzero, readF, this.1.1.1, this.1.1.2, this.1.2, this.2]

theorem origin_data : checks[0]! = (⟨axis0, 0⟩, ⟨axis1, 0⟩) ∧ (axis0 &&& axis1) = 0 := by decide

theorem origin0 (b : Nat) (h : axis0.testBit b = true) : unpack checks[0]! b = (p, z) := by
  have t := congrArg (fun x : Nat => x.testBit b) origin_data.2
  simp only [Nat.testBit_and, Nat.zero_testBit, h, Bool.true_and] at t
  simp [origin_data.1, unpack, readF, t, h]

theorem origin1 (b : Nat) (h : axis1.testBit b = true) : unpack checks[0]! b = (z, p) := by
  have t := congrArg (fun x : Nat => x.testBit b) origin_data.2
  simp only [Nat.testBit_and, Nat.zero_testBit, h, Bool.and_true] at t
  simp [origin_data.1, unpack, readF, t, h]

theorem distance_lower (a : Atom) (tail : List Atom) (ha : a.site < 30)
    (ht : ∀ e ∈ tail, e.site < 30 ∧ e.site ≠ a.site) (hn : tail.length ≤ 8)
    (nonzero : a.value ≠ pzero) : ¬ normal H 26 (a :: tail) := by
  intro normality
  let rel := fun e : Atom => offset 30 a.site e.site - 1
  have index (e) (he : e ∈ tail) : rel e < 29 ∧ rel e + 1 = offset 30 a.site e.site := by
    obtain ⟨hb, ne⟩ := ht e he
    dsimp [rel, offset]
    constructor <;> omega
  let ids := tail.map rel
  have bounds : ∀ i ∈ ids, i < 29 := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
    exact (index _ he).1
  have count : ids.length ≤ 8 := by simpa [ids] using hn
  have detect (b : Nat) (rest : ∀ i ∈ ids, zeroMasks[i]!.testBit b = true)
      (hit : bracket (unpack checks[0]! b) a.value ≠ z) : False := by
    let row := detector a.site b
    have zeroes : ∀ e ∈ tail, row e.site = pzero := by
      intro e he
      have mem : rel e ∈ ids := List.mem_map.mpr ⟨e, he, rfl⟩
      change unpack checks[offset 30 a.site e.site]! b = pzero
      rw [← (index e he).2]
      exact absent _ _ (index e he).1 (rest _ mem)
    have agree := synAgree row (encode H (fun u => readF (coef a.site u) b) 26) (a :: tail)
       (by intro e he; rcases List.mem_cons.mp he with h | h
           · subst e; exact det_row _ _ _ ha ha
           · exact det_row _ _ _ ha (ht _ h).1)
    have zero := agree.trans (synSpan _ _ _ _ normality)
    have lead : row a.site = unpack checks[0]! b := by
      simp [row, detector, offsetAt]
    rw [syndrome, synRest row tail zeroes, lead, addz] at zero
    exact hit zero
  by_cases hz : a.value.2 = z
  · obtain ⟨b, hb, rest⟩ := cover_sound zeroMasks 29 8 axis1 coversAxis1 ids bounds count
    apply detect b rest; rw [origin1 b hb]
    have hx : a.value.1 ≠ z := fun eq => nonzero (Prod.ext eq hz)
    cases h : a.value.1 <;> simp_all [bracket, add, mul, neg]
  · obtain ⟨b, hb, rest⟩ := cover_sound zeroMasks 29 8 axis0 coversAxis0 ids bounds count
    apply detect b rest; rw [origin0 b hb]
    cases h : a.value.2 <;> simp_all [bracket, add, mul, neg]

def kronecker (i j : Nat) : F := if i = j then p else z

theorem systematic_minor : (List.range 26).all (fun i => (List.range 26).all
    (fun j => decide ((H i pivots[j]!).1 = kronecker i j))) = true := by decide

theorem recoverCoeff (c : Nat → F) (j s : Nat) (hj : j < 26) (hs : s ≤ 26) :
    (encode H c s pivots[j]!).1 = if j < s then c j else z := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hrow : (H s pivots[j]!).1 = kronecker s j := of_decide_eq_true
        (all_sites _ 26 j (all_sites _ 26 s systematic_minor (by omega)) hj)
    change add (mul (c s) (H s pivots[j]!).1) _ = _
    rw [hrow, ih (by omega)]
    by_cases h : s = j
    · subst j; simp [kronecker]; cases c s <;> rfl
    · have h' : (j < s + 1) = (j < s) := propext (by constructor <;> intro h0 <;> omega)
      simp [h', kronecker, h]
      cases c s <;> rfl

theorem independent (c d : Nat → F) (eq : ∀ s, s < 30 → encode H c 26 s = encode H d 26 s) :
    ∀ i, i < 26 → c i = d i := by
  intro i hi
  have h : (List.range 26).all (fun j => decide (pivots[j]! < 30)) = true := by decide
  have same := congrArg Prod.fst (eq (pivots[i]!) (of_decide_eq_true (all_sites _ 26 i h hi)))
  rw [recoverCoeff c i 26 hi (by omega), recoverCoeff d i 26 hi (by omega),
      ite_eq_left (by omega), ite_eq_left (by omega)] at same
  exact same

theorem commuting_data : (List.range 26).all (fun i => (List.range 26).all
    (fun j => decide (syndrome (H i) (rowError j) = z))) = true := by decide

theorem symplectic (i j : Nat) (hi : i < 26) (hj : j < 26) :
    syndrome (H i) (rowError j) = z := of_decide_eq_true
      (all_sites _ 26 j (all_sites _ 26 i commuting_data hi) hj)

theorem upper_data : upper.length = 10 ∧ (upper.map Atom.site).Nodup ∧
    upper.all (fun e => decide (e.site < 30 ∧ e.value ≠ pzero)) = true ∧
    (List.range 26).all (fun i => decide (syndrome (H i) upper = z)) = true ∧
    (List.range 26).all (fun i => decide (syndrome (H i) dual = z)) = true ∧
    dual.all (fun e => decide (e.site < 30)) = true ∧ syndrome (unpack upperPacked) dual ≠ z := by decide

theorem upper_normal : normal H 26 upper := fun i hi =>
  of_decide_eq_true (all_sites _ 26 i upper_data.2.2.2.1 hi)

theorem upper_outside : ¬ ∃ c, ∀ j, j < 30 → encode H c 26 j = unpack upperPacked j := by
  rintro ⟨c, h⟩
  have ok : normal H 26 dual := fun i hi =>
    of_decide_eq_true (all_sites _ 26 i upper_data.2.2.2.2.1 hi)
  have same := synAgree _ _ dual (fun e he =>
    h e.site (of_decide_eq_true (List.all_eq_true.mp upper_data.2.2.2.2.2.1 _ he)))
  exact upper_data.2.2.2.2.2.2 (same.symm.trans (synSpan H c 26 dual ok))

def physical (e : List Atom) : Prop :=
  (e.map Atom.site).Nodup ∧ ∀ a ∈ e, a.site < 30 ∧ a.value ≠ pzero

def logical (e : List Atom) : Prop :=
  normal H 26 e ∧ ¬ ∃ c, ∀ j, j < 30 → encode H c 26 j = asRow e j

/-- Pure-code distance lower bound: every nonempty physical Pauli in the centralizer
(whether stabilizer or logical) has weight at least 10. -/
theorem pure_lower (e : List Atom) (phys : physical e) (hne : e ≠ []) (norm : normal H 26 e) :
    10 ≤ e.length := by
  cases e with
  | nil => exact False.elim (hne rfl)
  | cons a t =>
    apply Nat.le_of_not_gt
    intro small
    have parts := List.nodup_cons.mp phys.1
    have ha := phys.2 _ List.mem_cons_self
    apply distance_lower a t ha.1 _ (by simp only [List.length_cons] at small; omega) ha.2 norm
    intro u hu
    refine ⟨(phys.2 _ (List.mem_cons_of_mem _ hu)).1, ?_⟩
    exact fun eq => parts.1 (List.mem_map.mpr ⟨u, hu, eq⟩)

theorem lower (e : List Atom) (phys : physical e) (log : logical e) : 10 ≤ e.length := by
  cases e with
  | nil => exact False.elim (log.2 ⟨fun _ => z, fun j _ => zeroEncode H 26 j⟩)
  | cons a t => exact pure_lower (a :: t) phys (by simp) log.1

theorem upper_logical : logical upper := by
  refine ⟨upper_normal, ?_⟩
  have data : (List.range 30).all (fun j => decide (asRow upper j = unpack upperPacked j)) = true := by decide
  rintro ⟨c, h⟩
  exact upper_outside ⟨c, fun j hj => (h j hj).trans (of_decide_eq_true (all_sites _ 30 j data hj))⟩

theorem code_30_4_10 :
    (∀ i j, i < 26 → j < 26 → syndrome (H i) (rowError j) = z) ∧
    (∀ c d, (∀ j, j < 30 → encode H c 26 j = encode H d 26 j) → ∀ i, i < 26 → c i = d i) ∧
    (30 - 26 = 4) ∧
    (∀ e, physical e → e ≠ [] → normal H 26 e → 10 ≤ e.length) ∧
    (∀ e, physical e → logical e → 10 ≤ e.length) ∧
    (∃ e, physical e ∧ logical e ∧ e.length = 10) :=
  ⟨symplectic, independent, rfl, pure_lower, lower, upper,
   ⟨upper_data.2.1, fun a ha => of_decide_eq_true (List.all_eq_true.mp upper_data.2.2.1 a ha)⟩,
   upper_logical, upper_data.1⟩

end Wirkung.QutritQECCRecords.Code30
