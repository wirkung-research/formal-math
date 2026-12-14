/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code30.Record

namespace Wirkung.QutritQECCRecords.Code30.Subcode

open Wirkung.QutritQECCRecords
open Wirkung.QutritQECCRecords.Code30
open F

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- 27th stabilizer generator: period-6 pure-X weight-10 operator
`X_0 X_1 X_6 X_7 X_12 X_13 X_18 X_19 X_24 X_25` in the centralizer of `Code30.H`. -/
def extraPacked : Packed := (⟨51130563, 0⟩, ⟨0, 0⟩)

def extraRow : Row := fun j => unpack extraPacked j

def H27 : Matrix := fun i j => if i = 26 then extraRow j else H i j

def rowError27 (r : Nat) : List Atom := (List.range 30).map (fun i => ⟨i, H27 r i⟩)

/-- Dual witness commuting with all 26 rows of `Code30.H` and anti-commuting with `extraRow`. -/
def extraDual : List Atom := [⟨0, (.p, .p)⟩, ⟨1, (.m, .z)⟩, ⟨2, (.p, .m)⟩, ⟨3, (.p, .z)⟩, ⟨4, (.m, .z)⟩, ⟨5, (.p, .z)⟩, ⟨6, (.m, .z)⟩, ⟨7, (.p, .z)⟩, ⟨8, (.p, .z)⟩, ⟨10, (.p, .z)⟩, ⟨11, (.m, .z)⟩, ⟨12, (.p, .z)⟩, ⟨13, (.m, .z)⟩, ⟨16, (.p, .z)⟩, ⟨17, (.p, .z)⟩, ⟨18, (.m, .z)⟩, ⟨19, (.m, .z)⟩, ⟨20, (.p, .z)⟩, ⟨21, (.m, .z)⟩, ⟨22, (.p, .z)⟩, ⟨23, (.p, .z)⟩, ⟨24, (.p, .z)⟩]

theorem encode27_eq (c : Nat → F) (j : Nat) :
    encode H27 c 27 j = padd (scale (c 26) (extraRow j)) (encode H c 26 j) := by
  have eq26 : ∀ k, k ≤ 26 → encode H27 c k j = encode H c k j := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [encode, H27, show k ≠ 26 by omega, ↓reduceIte, ih (by omega)]
  change padd (scale (c 26) (H27 26 j)) (encode H27 c 26 j) = _
  simp only [H27, ↓reduceIte, eq26 26 (by omega)]

theorem subcode_data :
    (List.range 26).all (fun i => decide (syndrome (H i) (rowError27 26) = z)) = true ∧
    (List.range 26).all (fun j => decide (syndrome extraRow (rowError j) = z)) = true ∧
    syndrome extraRow (rowError27 26) = z ∧
    (List.range 26).all (fun i => decide (syndrome (H i) extraDual = z)) = true ∧
    extraDual.all (fun e => decide (e.site < 30)) = true ∧
    syndrome extraRow extraDual ≠ z ∧
    syndrome extraRow upper = z ∧
    syndrome extraRow dual = z := by decide

theorem symplectic27 (i j : Nat) (hi : i < 27) (hj : j < 27) :
    syndrome (H27 i) (rowError27 j) = z := by
  by_cases a : i = 26 <;> by_cases b : j = 26
  · subst a; subst b
    have hEq : H27 26 = extraRow := by funext x; simp [H27]
    rw [hEq]; exact subcode_data.2.2.1
  · subst a
    have hj' : j < 26 := by omega
    have hEq : H27 26 = extraRow := by funext x; simp [H27]
    have hRow : rowError27 j = rowError j := by
      simp only [rowError27, rowError, H27, b, ↓reduceIte]
    rw [hEq, hRow]
    exact of_decide_eq_true (all_sites _ 26 j subcode_data.2.1 hj')
  · subst b
    have hi' : i < 26 := by omega
    have hEq : H27 i = H i := by funext x; simp [H27, a]
    rw [hEq]
    exact of_decide_eq_true (all_sites _ 26 i subcode_data.1 hi')
  · have hi' : i < 26 := by omega
    have hj' : j < 26 := by omega
    have hEq : H27 i = H i := by funext x; simp [H27, a]
    have hRow : rowError27 j = rowError j := by
      simp only [rowError27, rowError, H27, b, ↓reduceIte]
    rw [hEq, hRow]
    exact symplectic i j hi' hj'

theorem independent27 (c d : Nat → F) (eq : ∀ j, j < 30 → encode H27 c 27 j = encode H27 d 27 j) :
    ∀ i, i < 27 → c i = d i := by
  have hd_norm : normal H 26 extraDual := fun i hi =>
    of_decide_eq_true (all_sites _ 26 i subcode_data.2.2.2.1 hi)
  have hsyn_c : syndrome (encode H27 c 27) extraDual = mul (c 26) (syndrome extraRow extraDual) := by
    have ha : syndrome (encode H27 c 27) extraDual =
        syndrome (fun j => padd (scale (c 26) (extraRow j)) (encode H c 26 j)) extraDual :=
      synAgree _ _ extraDual (fun t _ => encode27_eq c t.site)
    rw [ha, synAdd, synScale, synSpan H c 26 extraDual hd_norm, addz]
  have hsyn_d : syndrome (encode H27 d 27) extraDual = mul (d 26) (syndrome extraRow extraDual) := by
    have ha : syndrome (encode H27 d 27) extraDual =
        syndrome (fun j => padd (scale (d 26) (extraRow j)) (encode H d 26 j)) extraDual :=
      synAgree _ _ extraDual (fun t _ => encode27_eq d t.site)
    rw [ha, synAdd, synScale, synSpan H d 26 extraDual hd_norm, addz]
  have hsyn_eq : mul (c 26) (syndrome extraRow extraDual) = mul (d 26) (syndrome extraRow extraDual) := by
    rw [← hsyn_c, ← hsyn_d]
    exact synAgree _ _ extraDual (fun t ht =>
      eq t.site (of_decide_eq_true (List.all_eq_true.mp subcode_data.2.2.2.2.1 t ht)))
  have hc26 : c 26 = d 26 := by
    have hne := subcode_data.2.2.2.2.2.1
    cases hc : c 26 <;> cases hd : d 26 <;> cases hs : syndrome extraRow extraDual <;>
      simp_all [mul, neg]
  intro i hi
  by_cases h26 : i = 26
  · subst h26; exact hc26
  · refine independent c d (fun j hj => ?_) i (by omega)
    have hstep := eq j hj
    rw [encode27_eq c j, encode27_eq d j, hc26] at hstep
    exact padd_cancel_left _ _ _ hstep

def logical27 (e : List Atom) : Prop :=
  normal H27 27 e ∧ ¬ ∃ c, ∀ j, j < 30 → encode H27 c 27 j = asRow e j

theorem lower27 (e : List Atom) (phys : physical e) (log : logical27 e) : 10 ≤ e.length := by
  have hnorm26 : normal H 26 e := by
    intro i hi
    have h := log.1 i (by omega)
    have hEq : H27 i = H i := by funext x; simp [H27, show i ≠ 26 by omega]
    rwa [hEq] at h
  have hne : e ≠ [] := by
    intro hnil; subst hnil
    exact log.2 ⟨fun _ => z, fun j _ => zeroEncode H27 27 j⟩
  exact pure_lower e phys hne hnorm26

theorem upper27_logical : logical27 upper := by
  constructor
  · intro i hi
    by_cases h26 : i = 26
    · subst h26
      have hEq : H27 26 = extraRow := by funext x; simp [H27]
      rw [hEq]; exact subcode_data.2.2.2.2.2.2.1
    · have hEq : H27 i = H i := by funext x; simp [H27, h26]
      rw [hEq]; exact upper_normal i (by omega)
  · rintro ⟨c, hc⟩
    have hdual27 : normal H27 27 dual := by
      intro i hi
      by_cases h26 : i = 26
      · subst h26
        have hEq : H27 26 = extraRow := by funext x; simp [H27]
        rw [hEq]; exact subcode_data.2.2.2.2.2.2.2
      · have hEq : H27 i = H i := by funext x; simp [H27, h26]
        rw [hEq]; exact of_decide_eq_true (all_sites _ 26 i upper_data.2.2.2.2.1 (by omega))
    have data : (List.range 30).all (fun j => decide (asRow upper j = unpack upperPacked j)) = true := by decide
    have hEq : ∀ j, j < 30 → encode H27 c 27 j = unpack upperPacked j := fun j hj =>
      (hc j hj).trans (of_decide_eq_true (all_sites _ 30 j data hj))
    have same := synAgree _ _ dual (fun e he =>
      hEq e.site (of_decide_eq_true (List.all_eq_true.mp upper_data.2.2.2.2.2.1 _ he)))
    exact upper_data.2.2.2.2.2.2 (same.symm.trans (synSpan H27 c 27 dual hdual27))

theorem code_30_3_10 :
    (∀ i j, i < 27 → j < 27 → syndrome (H27 i) (rowError27 j) = z) ∧
    (∀ c d, (∀ j, j < 30 → encode H27 c 27 j = encode H27 d 27 j) → ∀ i, i < 27 → c i = d i) ∧
    (30 - 27 = 3) ∧
    (∀ e, physical e → logical27 e → 10 ≤ e.length) ∧
    (∃ e, physical e ∧ logical27 e ∧ e.length = 10) :=
  ⟨symplectic27, independent27, rfl, lower27, upper,
   ⟨upper_data.2.1, fun a ha => of_decide_eq_true (List.all_eq_true.mp upper_data.2.2.1 a ha)⟩,
   upper27_logical, upper_data.1⟩

end Wirkung.QutritQECCRecords.Code30.Subcode
