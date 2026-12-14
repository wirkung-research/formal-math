/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import TR14.GF2
namespace TR14.Rec_ea_q2_n12_k5_c1_d4
open TR14 TR14.GF2
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def HArr : Array (Array Pair) :=
#[
  #[(true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, true)],
  #[(false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, false)],
  #[(true, true), (false, true), (true, false), (true, false), (false, false), (false, true), (true, false), (false, true), (false, true), (false, true), (false, false), (false, false)],
  #[(true, true), (true, true), (true, true), (true, false), (false, false), (false, false), (false, false), (true, true), (false, true), (false, false), (false, true), (false, true)],
  #[(true, false), (true, true), (false, true), (true, true), (false, false), (false, false), (false, true), (false, true), (true, true), (false, false), (false, false), (false, false)],
  #[(true, false), (true, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (true, false), (false, false), (false, true)],
  #[(false, false), (true, false), (true, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (true, false), (false, false)],
  #[(false, true), (false, false), (true, false), (true, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (true, false)]
]
def H : Matrix := fun i j => (HArr[i]!.getD j pzero)

private def PHArr : Array (Array Pair) :=
#[
  #[(true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true)],
  #[(true, false), (true, false), (true, true), (false, false), (true, false), (false, true), (true, false), (true, true), (false, false), (false, false), (false, true), (false, false)],
  #[(false, true), (true, false), (true, true), (false, true), (false, false), (false, true), (true, true), (false, false), (true, false), (false, true), (false, false), (false, false)],
  #[(true, true), (true, true), (false, true), (true, true), (true, true), (false, true), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false)],
  #[(false, true), (true, true), (true, false), (true, true), (true, true), (false, false), (true, true), (false, false), (false, true), (false, true), (true, false), (false, true)],
  #[(false, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true), (false, true), (false, false), (false, true), (true, true)],
  #[(true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, true)],
  #[(true, true), (false, true), (true, false), (true, false), (false, false), (false, true), (true, false), (false, true), (false, true), (false, true), (false, false), (false, false)]
]
def PH : Matrix := fun i j => (PHArr[i]!.getD j pzero)

private def PmatArr : Array (Array Bool) := #[
  #[true, true, false, false, false, false, false, false],
  #[true, false, true, true, false, false, false, false],
  #[false, false, true, false, true, false, false, false],
  #[true, false, true, false, false, true, false, false],
  #[true, false, true, false, false, false, true, false],
  #[true, false, true, false, false, false, false, true],
  #[true, false, false, false, false, false, false, false],
  #[false, false, true, false, false, false, false, false]
]
private def Pmat (i j : Nat) : Bool := (PmatArr[i]!.getD j false)

private def PinvArr : Array (Array Bool) := #[
  #[false, false, false, false, false, false, true, false],
  #[true, false, false, false, false, false, true, false],
  #[false, false, false, false, false, false, false, true],
  #[false, true, false, false, false, false, true, true],
  #[false, false, true, false, false, false, false, true],
  #[false, false, false, true, false, false, true, true],
  #[false, false, false, false, true, false, true, true],
  #[false, false, false, false, false, true, true, true]
]
private def Pinv (i j : Nat) : Bool := (PinvArr[i]!.getD j false)

private def RinvArr : Array (Array Pair) :=
#[
  #[(true, false), (false, true), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, true), (true, true), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, true), (false, true), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, true), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, true), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, true), (true, true), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, true), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (true, true), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false)]
]
def Rinv : Matrix := fun i j => (RinvArr[i]!.getD j pzero)

private def AautArr : Array (Array Bool) := #[
  #[false, true, false, false, false, false, false, false],
  #[true, false, false, false, false, false, false, false],
  #[false, true, false, false, false, false, false, true],
  #[false, true, true, false, false, false, false, false],
  #[false, true, false, true, false, false, false, false],
  #[false, true, false, false, true, false, false, false],
  #[false, false, false, false, false, true, false, false],
  #[false, false, false, false, false, false, true, false]
]
private def Aaut (i j : Nat) : Bool := (AautArr[i]!.getD j false)

def witness : List Atom := [⟨0, (false, true)⟩, ⟨1, (false, true)⟩, ⟨2, (false, true)⟩, ⟨10, (true, false)⟩]
def dualWitness : List Atom := [⟨1, (true, false)⟩, ⟨3, (true, false)⟩, ⟨6, (true, false)⟩, ⟨8, (true, false)⟩]

theorem rank_ok : checkFullRank H Rinv 8 12 = true := by decide
private theorem pinv_ok : isIdent (matMulBool Pmat Pinv 8) 8 = true := by decide
private theorem ph_ok : (List.range 8).all (fun i => (List.range 12).all (fun j => PH i j == matMulH Pmat H 8 i j)) = true := by decide
private theorem gcanon_ok : (List.range 8).all (fun i => (List.range 8).all (fun j => rowBracket (PH i) (PH j) 12 == canonGram 6 i j)) = true := by decide
theorem gram_ok : checkGramCanon H PH Pmat Pinv 8 12 1 = true := by
  simp only [checkGramCanon, pinv_ok, ph_ok, gcanon_ok, Bool.true_and]
theorem witness_len : witness.length = 4 := by decide
theorem witness_nodup : siteNodup witness := by unfold siteNodup; decide
theorem witness_valid : validSites 12 witness := by
  intro a ha; simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> decide
theorem witness_normal : normal H 8 witness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) witness = false)) 8 i (by decide) hi)
theorem dual_normal : normal H 8 dualWitness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) dualWitness = false)) 8 i (by decide) hi)
theorem witness_nontrivial : ¬ ∃ c, ∀ j, encode H c 8 j = rowOfAtoms witness j :=
  witness_not_in_span H 8 witness dualWitness dual_normal (by decide)

def perm (j : Nat) : Nat := if j < 6 then (j + 1) % 6 else 6 + (j - 6 + 1) % 6
def stepsToAnchor (j : Nat) : Nat := if j < 6 then (6 - j) % 6 else (6 - (j - 6)) % 6
private theorem perm_range : ∀ j < 12, perm j < 12 := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (perm u < 12)) 12 j (by decide) hj)
private theorem perm_inj : ∀ a < 12, ∀ b < 12, perm a = perm b → a = b := by
  intro a ha b hb h; exact of_decide_eq_true (all_range (fun u => (List.range 12).all (fun v => decide (perm u = perm v → u = v))) 12 a (by decide) ha |> fun h1 => all_range (fun v => decide (perm a = perm v → a = v)) 12 b h1 hb) h
private theorem aut_r0 : (List.range 12).all (fun v => decide (H 0 (perm v) = encode H (Aaut 0) 8 v)) = true := by decide
private theorem aut_r1 : (List.range 12).all (fun v => decide (H 1 (perm v) = encode H (Aaut 1) 8 v)) = true := by decide
private theorem aut_r2 : (List.range 12).all (fun v => decide (H 2 (perm v) = encode H (Aaut 2) 8 v)) = true := by decide
private theorem aut_r3 : (List.range 12).all (fun v => decide (H 3 (perm v) = encode H (Aaut 3) 8 v)) = true := by decide
private theorem aut_r4 : (List.range 12).all (fun v => decide (H 4 (perm v) = encode H (Aaut 4) 8 v)) = true := by decide
private theorem aut_r5 : (List.range 12).all (fun v => decide (H 5 (perm v) = encode H (Aaut 5) 8 v)) = true := by decide
private theorem aut_r6 : (List.range 12).all (fun v => decide (H 6 (perm v) = encode H (Aaut 6) 8 v)) = true := by decide
private theorem aut_r7 : (List.range 12).all (fun v => decide (H 7 (perm v) = encode H (Aaut 7) 8 v)) = true := by decide
private theorem aut_eq : ∀ i < 8, ∀ j < 12, H i (perm j) = encode H (Aaut i) 8 j := by
  intro i hi j hj
  have hrow : (List.range 12).all (fun v => decide (H i (perm v) = encode H (Aaut i) 8 v)) = true := by
    match i, hi with
    | 0, _ => exact aut_r0
    | 1, _ => exact aut_r1
    | 2, _ => exact aut_r2
    | 3, _ => exact aut_r3
    | 4, _ => exact aut_r4
    | 5, _ => exact aut_r5
    | 6, _ => exact aut_r6
    | 7, _ => exact aut_r7
    | k_rem + 8, h => omega
  exact of_decide_eq_true (all_range (fun v => decide (H i (perm v) = encode H (Aaut i) 8 v)) 12 j hrow hj)

-- Anchor p=0 (M=27, M0=13, M1=14)
private def a0_axis0 : Nat := 0x1fff
private def a0_axis1 : Nat := 0x7ffe000
private def a0_coefArr : Array Nat := #[0x20e03b4, 0x2667b68, 0x18b1ad1, 0x51c7090, 0x1c9cb03, 0x750bd09, 0x425a0a8, 0x3688a41]
private def a0_coef (i : Nat) : Nat := a0_coefArr.getD i 0
private def a0_checks : Array Packed := #[(0x1fff, 0x7ffe000), (0x5c6dd5a, 0x55ea142), (0x1d4431c, 0x385069a), (0x450506b, 0x2bcd6a2), (0x20e03b4, 0x1d97e0), (0x2667b68, 0x6c63038), (0x18b1ad1, 0x78a10c3), (0x51c7090, 0x43828b7), (0x1c9cb03, 0x686723), (0x750bd09, 0x7a0b9cd), (0x425a0a8, 0x41281b9), (0x3688a41, 0x42ce2d)]
private def a0_zmasks : Array Nat := #[0x22102a5, 0x42ab861, 0x1032914, 0x5e0680b, 0x1198487, 0x74e52c, 0x2c38748, 0x61610dc, 0xf4232, 0x3c85e46, 0x4953192]
private def a0_siteOf (u : Nat) : Nat := if u < 0 then u else u + 1
private def a0_idxOf (j : Nat) : Nat := if j < 0 then j else j - 1
private theorem a0_rep : ∀ j < 12, sums H a0_coef j 8 = a0_checks[j]! := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (sums H a0_coef u 8 = a0_checks[u]!)) 12 j (by decide) hj)
private theorem a0_idx : ∀ j < 12, j ≠ 0 → a0_idxOf j < 11 ∧ a0_siteOf (a0_idxOf j) = j := by
  intro j hj hne; exact of_decide_eq_true (all_range (fun u => decide (u ≠ 0 → a0_idxOf u < 11 ∧ a0_siteOf (a0_idxOf u) = u)) 12 j (by decide) hj) hne
private theorem a0_zero : ∀ u < 11, (a0_zmasks[u]! &&& usedBits a0_checks[a0_siteOf u]!) = 0 := by
  intro u hu; exact of_decide_eq_true (all_range (fun t => decide ((a0_zmasks[t]! &&& usedBits a0_checks[a0_siteOf t]!) = 0)) 11 u (by decide) hu)
private theorem a0_ax0 : a0_checks[0]!.1 = a0_axis0 ∧ (a0_axis0 &&& a0_checks[0]!.2) = 0 := by decide
private theorem a0_ax1 : a0_checks[0]!.2 = a0_axis1 ∧ (a0_axis1 &&& a0_checks[0]!.1) = 0 := by decide
private theorem a0_ax0_cov : cover a0_zmasks 11 2 a0_axis0 = true := by decide
private theorem a0_ax1_cov : cover a0_zmasks 11 2 a0_axis1 = true := by decide
private theorem a0_refute (e : List Atom) (hv : validSites 12 e) (hnd : siteNodup e) (hn : normal H 8 e) (hLen : e.length < 4) (hMem : ∃ v, ⟨0, v⟩ ∈ e) : False :=
  pure_anchor_refute H 8 12 4 0 a0_coef a0_checks a0_axis0 a0_axis1 a0_siteOf a0_idxOf a0_zmasks a0_rep a0_idx a0_zero a0_ax0 a0_ax1 a0_ax0_cov a0_ax1_cov e hv hnd hn hLen hMem

-- Anchor p=6 (M=29, M0=15, M1=14)
private def a6_axis0 : Nat := 0x7fff
private def a6_axis1 : Nat := 0x1fff8000
private def a6_coefArr : Array Nat := #[0x151c06b5, 0x107a4526, 0x7fff, 0x9835638, 0x809a556, 0x11b4482e, 0x78c6070, 0x15a12a0f]
private def a6_coef (i : Nat) : Nat := a6_coefArr.getD i 0
private def a6_checks : Array Packed := #[(0x522c20a, 0x1c2203c8), (0x7c89e16, 0x18a8c91), (0xeb2650d, 0x103ebb40), (0x451e3b8, 0x1e318d08), (0x151c06b5, 0x3990251), (0x107a4526, 0x122d3580), (0x7fff, 0x1fff8000), (0x9835638, 0x137a02b), (0x809a556, 0x448199), (0x11b4482e, 0x1290193a), (0x78c6070, 0xc583911), (0x15a12a0f, 0xd2b18a3)]
private def a6_zmasks : Array Nat := #[0x2dd3c35, 0x18356168, 0x14100b2, 0x18e1047, 0x862f90a, 0xd808a59, 0x164809c4, 0x17b25a20, 0xc4ba6c1, 0x1023868e, 0x254c550]
private def a6_siteOf (u : Nat) : Nat := if u < 6 then u else u + 1
private def a6_idxOf (j : Nat) : Nat := if j < 6 then j else j - 1
private theorem a6_rep : ∀ j < 12, sums H a6_coef j 8 = a6_checks[j]! := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (sums H a6_coef u 8 = a6_checks[u]!)) 12 j (by decide) hj)
private theorem a6_idx : ∀ j < 12, j ≠ 6 → a6_idxOf j < 11 ∧ a6_siteOf (a6_idxOf j) = j := by
  intro j hj hne; exact of_decide_eq_true (all_range (fun u => decide (u ≠ 6 → a6_idxOf u < 11 ∧ a6_siteOf (a6_idxOf u) = u)) 12 j (by decide) hj) hne
private theorem a6_zero : ∀ u < 11, (a6_zmasks[u]! &&& usedBits a6_checks[a6_siteOf u]!) = 0 := by
  intro u hu; exact of_decide_eq_true (all_range (fun t => decide ((a6_zmasks[t]! &&& usedBits a6_checks[a6_siteOf t]!) = 0)) 11 u (by decide) hu)
private theorem a6_ax0 : a6_checks[6]!.1 = a6_axis0 ∧ (a6_axis0 &&& a6_checks[6]!.2) = 0 := by decide
private theorem a6_ax1 : a6_checks[6]!.2 = a6_axis1 ∧ (a6_axis1 &&& a6_checks[6]!.1) = 0 := by decide
private theorem a6_ax0_cov : cover a6_zmasks 11 2 a6_axis0 = true := by decide
private theorem a6_ax1_cov : cover a6_zmasks 11 2 a6_axis1 = true := by decide
private theorem a6_refute (e : List Atom) (hv : validSites 12 e) (hnd : siteNodup e) (hn : normal H 8 e) (hLen : e.length < 4) (hMem : ∃ v, ⟨6, v⟩ ∈ e) : False :=
  pure_anchor_refute H 8 12 4 6 a6_coef a6_checks a6_axis0 a6_axis1 a6_siteOf a6_idxOf a6_zmasks a6_rep a6_idx a6_zero a6_ax0 a6_ax1 a6_ax0_cov a6_ax1_cov e hv hnd hn hLen hMem

private theorem shifts_to_anchor : ∀ j < 12, iterPerm perm (stepsToAnchor j) j = 0 ∨ iterPerm perm (stepsToAnchor j) j = 6 := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (iterPerm perm (stepsToAnchor u) u = 0 ∨ iterPerm perm (stepsToAnchor u) u = 6)) 12 j (by decide) hj)

theorem lower_bound (e : List Atom) (hv : validSites 12 e) (hnd : siteNodup e)
    (hn : normal H 8 e) (hne : e ≠ []) (hLen : e.length < 4) : False := by
  cases e with
  | nil => exact absurd rfl hne
  | cons u t =>
    let st := stepsToAnchor u.site
    obtain ⟨hv', hnd', hn', hlen', hmem'⟩ := iterError_props H 8 12 perm Aaut perm_range perm_inj aut_eq st (u :: t) hv hnd hn
    have hU := hmem' u List.mem_cons_self
    have hAnc := shifts_to_anchor u.site (hv u List.mem_cons_self).1
    rcases hAnc with h0 | h1
    · rw [h0] at hU
      exact a0_refute _ hv' hnd' hn' (by omega) ⟨u.value, hU⟩
    · rw [h1] at hU
      exact a6_refute _ hv' hnd' hn' (by omega) ⟨u.value, hU⟩

/-- Certified TR #14 Code-Table Improvement Theorem: [[12, 5, 4; 1]]_2 --/
theorem record_ea_q2_n12_k5_c1_d4 :
    checkFullRank H Rinv 8 12 = true ∧
    checkGramCanon H PH Pmat Pinv 8 12 1 = true ∧
    (witness.length = 4 ∧ siteNodup witness ∧ validSites 12 witness ∧ normal H 8 witness ∧ ¬ ∃ c, ∀ j, encode H c 8 j = rowOfAtoms witness j) ∧
    (∀ e, validSites 12 e → siteNodup e → normal H 8 e → e ≠ [] → e.length < 4 → False) :=
  ⟨rank_ok, gram_ok, ⟨witness_len, witness_nodup, witness_valid, witness_normal, witness_nontrivial⟩, lower_bound⟩

end TR14.Rec_ea_q2_n12_k5_c1_d4
