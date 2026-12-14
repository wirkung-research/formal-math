/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import TR14.GF2
namespace TR14.Rec_ea_q2_n14_k4_c4_d6
open TR14 TR14.GF2
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def HArr : Array (Array Pair) :=
#[
  #[(true, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false)],
  #[(false, false), (true, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true)],
  #[(false, true), (false, false), (true, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true)],
  #[(false, false), (false, true), (false, false), (true, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true)],
  #[(false, false), (false, false), (false, true), (false, false), (true, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true)],
  #[(false, true), (false, false), (false, false), (false, true), (false, false), (true, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false)],
  #[(false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (true, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true)],
  #[(false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (true, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false)],
  #[(false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (true, false), (false, false), (false, true), (false, false), (false, false), (false, true)],
  #[(false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (true, false), (false, false), (false, true), (false, false), (false, false)],
  #[(false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (true, false), (false, false), (false, true), (false, false)],
  #[(false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (true, false), (false, false), (false, true)],
  #[(false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (true, false), (false, false)],
  #[(false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (true, false)]
]
def H : Matrix := fun i j => (HArr[i]!.getD j pzero)

private def PHArr : Array (Array Pair) :=
#[
  #[(true, true), (true, false), (true, false), (false, true), (true, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true)],
  #[(false, false), (true, true), (true, false), (true, false), (false, true), (true, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true)],
  #[(true, false), (true, false), (false, true), (true, true), (false, true), (false, false), (true, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true)],
  #[(false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (true, true), (false, true), (true, false), (true, false), (true, true), (false, false), (false, true)],
  #[(false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (true, false), (true, false), (true, true), (false, false), (false, true), (true, true), (false, true)],
  #[(false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (true, false), (true, false), (true, true), (false, false), (false, true), (true, true)],
  #[(true, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false)],
  #[(false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (true, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false)],
  #[(false, false), (true, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true)],
  #[(false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (true, false), (true, false), (false, true), (false, true), (false, false), (false, true), (false, true)],
  #[(false, true), (false, false), (true, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true)],
  #[(false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (true, true), (true, false), (true, true), (false, true), (false, true), (false, true), (false, true)],
  #[(false, false), (false, true), (false, false), (true, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true)],
  #[(false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (true, true), (true, false), (true, true), (false, true), (false, true), (false, true)]
]
def PH : Matrix := fun i j => (PHArr[i]!.getD j pzero)

private def PmatArr : Array (Array Bool) := #[
  #[true, true, true, false, true, false, false, false, false, false, false, false, false, false],
  #[false, true, true, true, false, true, false, false, false, false, false, false, false, false],
  #[true, true, false, true, false, false, true, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, true, false, true, true, true, false, false],
  #[false, false, false, false, false, false, false, true, true, true, false, false, true, false],
  #[false, false, false, false, false, false, false, false, true, true, true, false, false, true],
  #[true, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, true, false, false, false, false, false, false],
  #[false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, true, true, false, false, false, false, false],
  #[false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, true, true, true, false, false, false, false],
  #[false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, true, true, true, false, false, false]
]
private def Pmat (i j : Nat) : Bool := (PmatArr[i]!.getD j false)

private def PinvArr : Array (Array Bool) := #[
  #[false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, true, false],
  #[true, false, false, false, false, false, true, false, true, false, true, false, false, false],
  #[false, true, false, false, false, false, false, false, true, false, true, false, true, false],
  #[false, false, true, false, false, false, true, false, true, false, false, false, true, false],
  #[false, false, false, false, false, false, false, true, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, true, false, true, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, true, false, true, false, false],
  #[false, false, false, false, false, false, false, true, false, false, false, true, false, true],
  #[false, false, false, true, false, false, false, false, false, true, false, false, false, true],
  #[false, false, false, false, true, false, false, false, false, false, false, true, false, false],
  #[false, false, false, false, false, true, false, false, false, false, false, false, false, true]
]
private def Pinv (i j : Nat) : Bool := (PinvArr[i]!.getD j false)

private def RinvArr : Array (Array Pair) :=
#[
  #[(false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false)],
  #[(true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false)],
  #[(true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false)],
  #[(false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false)],
  #[(false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false)],
  #[(true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false)],
  #[(true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false)],
  #[(false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, true), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false)],
  #[(true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false)],
  #[(true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, true), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false)],
  #[(true, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, true), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false)],
  #[(false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, true), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false)]
]
def Rinv : Matrix := fun i j => (RinvArr[i]!.getD j pzero)

private def AautArr : Array (Array Bool) := #[
  #[false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  #[true, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, true, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, true, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, true],
  #[false, false, false, false, false, false, false, true, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, true, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, true, false]
]
private def Aaut (i j : Nat) : Bool := (AautArr[i]!.getD j false)

def witness : List Atom := [⟨0, (true, true)⟩, ⟨1, (true, false)⟩, ⟨2, (true, false)⟩, ⟨9, (true, true)⟩, ⟨11, (true, false)⟩, ⟨13, (true, true)⟩]
def dualWitness : List Atom := [⟨0, (true, false)⟩, ⟨1, (true, false)⟩, ⟨2, (true, false)⟩, ⟨3, (true, false)⟩, ⟨4, (true, false)⟩, ⟨5, (true, false)⟩, ⟨6, (true, false)⟩]

theorem rank_ok : checkFullRank H Rinv 14 14 = true := by decide
private theorem pinv_ok : isIdent (matMulBool Pmat Pinv 14) 14 = true := by decide
private theorem ph_ok : (List.range 14).all (fun i => (List.range 14).all (fun j => PH i j == matMulH Pmat H 14 i j)) = true := by decide
private theorem gcanon_ok : (List.range 14).all (fun i => (List.range 14).all (fun j => rowBracket (PH i) (PH j) 14 == canonGram 6 i j)) = true := by decide
theorem gram_ok : checkGramCanon H PH Pmat Pinv 14 14 4 = true := by
  simp only [checkGramCanon, pinv_ok, ph_ok, gcanon_ok, Bool.true_and]
theorem witness_len : witness.length = 6 := by decide
theorem witness_nodup : siteNodup witness := by unfold siteNodup; decide
theorem witness_valid : validSites 14 witness := by
  intro a ha; simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem witness_normal : normal H 14 witness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) witness = false)) 14 i (by decide) hi)
theorem dual_normal : normal H 14 dualWitness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) dualWitness = false)) 14 i (by decide) hi)
theorem witness_nontrivial : ¬ ∃ c, ∀ j, encode H c 14 j = rowOfAtoms witness j :=
  witness_not_in_span H 14 witness dualWitness dual_normal (by decide)

def perm (j : Nat) : Nat := if j < 7 then (j + 1) % 7 else 7 + (j - 7 + 1) % 7
def stepsToAnchor (j : Nat) : Nat := if j < 7 then (7 - j) % 7 else (7 - (j - 7)) % 7
private theorem perm_range : ∀ j < 14, perm j < 14 := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (perm u < 14)) 14 j (by decide) hj)
private theorem perm_inj : ∀ a < 14, ∀ b < 14, perm a = perm b → a = b := by
  intro a ha b hb h; exact of_decide_eq_true (all_range (fun u => (List.range 14).all (fun v => decide (perm u = perm v → u = v))) 14 a (by decide) ha |> fun h1 => all_range (fun v => decide (perm a = perm v → a = v)) 14 b h1 hb) h
private theorem aut_r0 : (List.range 14).all (fun v => decide (H 0 (perm v) = encode H (Aaut 0) 14 v)) = true := by decide
private theorem aut_r1 : (List.range 14).all (fun v => decide (H 1 (perm v) = encode H (Aaut 1) 14 v)) = true := by decide
private theorem aut_r2 : (List.range 14).all (fun v => decide (H 2 (perm v) = encode H (Aaut 2) 14 v)) = true := by decide
private theorem aut_r3 : (List.range 14).all (fun v => decide (H 3 (perm v) = encode H (Aaut 3) 14 v)) = true := by decide
private theorem aut_r4 : (List.range 14).all (fun v => decide (H 4 (perm v) = encode H (Aaut 4) 14 v)) = true := by decide
private theorem aut_r5 : (List.range 14).all (fun v => decide (H 5 (perm v) = encode H (Aaut 5) 14 v)) = true := by decide
private theorem aut_r6 : (List.range 14).all (fun v => decide (H 6 (perm v) = encode H (Aaut 6) 14 v)) = true := by decide
private theorem aut_r7 : (List.range 14).all (fun v => decide (H 7 (perm v) = encode H (Aaut 7) 14 v)) = true := by decide
private theorem aut_r8 : (List.range 14).all (fun v => decide (H 8 (perm v) = encode H (Aaut 8) 14 v)) = true := by decide
private theorem aut_r9 : (List.range 14).all (fun v => decide (H 9 (perm v) = encode H (Aaut 9) 14 v)) = true := by decide
private theorem aut_r10 : (List.range 14).all (fun v => decide (H 10 (perm v) = encode H (Aaut 10) 14 v)) = true := by decide
private theorem aut_r11 : (List.range 14).all (fun v => decide (H 11 (perm v) = encode H (Aaut 11) 14 v)) = true := by decide
private theorem aut_r12 : (List.range 14).all (fun v => decide (H 12 (perm v) = encode H (Aaut 12) 14 v)) = true := by decide
private theorem aut_r13 : (List.range 14).all (fun v => decide (H 13 (perm v) = encode H (Aaut 13) 14 v)) = true := by decide
private theorem aut_eq : ∀ i < 14, ∀ j < 14, H i (perm j) = encode H (Aaut i) 14 j := by
  intro i hi j hj
  have hrow : (List.range 14).all (fun v => decide (H i (perm v) = encode H (Aaut i) 14 v)) = true := by
    match i, hi with
    | 0, _ => exact aut_r0
    | 1, _ => exact aut_r1
    | 2, _ => exact aut_r2
    | 3, _ => exact aut_r3
    | 4, _ => exact aut_r4
    | 5, _ => exact aut_r5
    | 6, _ => exact aut_r6
    | 7, _ => exact aut_r7
    | 8, _ => exact aut_r8
    | 9, _ => exact aut_r9
    | 10, _ => exact aut_r10
    | 11, _ => exact aut_r11
    | 12, _ => exact aut_r12
    | 13, _ => exact aut_r13
    | k_rem + 14, h => omega
  exact of_decide_eq_true (all_range (fun v => decide (H i (perm v) = encode H (Aaut i) 14 v)) 14 j hrow hj)

-- Anchor p=0 (M=90, M0=43, M1=47)
private def a0_axis0 : Nat := 0x7ffffffffff
private def a0_axis1 : Nat := 0x3fffffffffff80000000000
private def a0_coefArr : Array Nat := #[0x7ffffffffff, 0x28c601810208500014003d4, 0x30c080082c86a888022020b, 0x4cc020440438700112700c, 0x1016aa5240100148a04980, 0x105302995022802e4980843, 0x4223040033125223f42022, 0x20829c54000590500021416, 0x18408143808015d66015002, 0x716002611b7e94807084c0, 0x201911728d880008c110221, 0x38440103344c390420843, 0x2b80a11581801289d6c9, 0x3238b8a8c59032170e0002]
private def a0_coef (i : Nat) : Nat := a0_coefArr.getD i 0
private def a0_checks : Array Packed := #[(0x7ffffffffff, 0x3fffffffffff80000000000), (0x28c601810208500014003d4, 0x24c01090424c5042b000004), (0x30c080082c86a888022020b, 0x281280826e1a0abc00a809), (0x4cc020440438700112700c, 0x6de204c0c301901109109), (0x1016aa5240100148a04980, 0x289502ad23816a140202020), (0x105302995022802e4980843, 0x62048e502082ce5801d06), (0x4223040033125223f42022, 0x31242340283099a33b00422), (0x20829c54000590500021416, 0x224a521c1809210400e9e32), (0x18408143808015d66015002, 0x1a40c10134887131481101a), (0x716002611b7e94807084c0, 0x50a002158a5ae060518040), (0x201911728d880008c110221, 0x2039081580800024c49228d), (0x38440103344c390420843, 0x191050c0945048282b71340), (0x2b80a11581801289d6c9, 0xc020c32b36210017049058), (0x3238b8a8c59032170e0002, 0x1911c2aca490351d674030)]
private def a0_zmasks : Array Nat := #[0x1339ee6ebdb3afbd4bffc2b, 0xd3e57f7d11857543dd55f4, 0x3b121dfb3f3c786feed0ef2, 0x166a9552d87e95eb75f965f, 0x2f8cf960afdd7d11a67e2b8, 0xad9ccbfd4ce425cc0bdbdd, 0x1d3521a3e7f24eabff161c9, 0x25bf3ebc4b778a0897eafe5, 0x38e1ffd8a64810b1f8e7b3f, 0x1fc6e6887277ffd33a6dd52, 0x26c7ab3e688bb3c6d08e4bc, 0x33fd43c54c85e7fe8722926, 0x3c4c605531a6fc8e090bfcd]
private def a0_siteOf (u : Nat) : Nat := if u < 0 then u else u + 1
private def a0_idxOf (j : Nat) : Nat := if j < 0 then j else j - 1
private theorem a0_rep : ∀ j < 14, sums H a0_coef j 14 = a0_checks[j]! := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (sums H a0_coef u 14 = a0_checks[u]!)) 14 j (by decide) hj)
private theorem a0_idx : ∀ j < 14, j ≠ 0 → a0_idxOf j < 13 ∧ a0_siteOf (a0_idxOf j) = j := by
  intro j hj hne; exact of_decide_eq_true (all_range (fun u => decide (u ≠ 0 → a0_idxOf u < 13 ∧ a0_siteOf (a0_idxOf u) = u)) 14 j (by decide) hj) hne
private theorem a0_zero : ∀ u < 13, (a0_zmasks[u]! &&& usedBits a0_checks[a0_siteOf u]!) = 0 := by
  intro u hu; exact of_decide_eq_true (all_range (fun t => decide ((a0_zmasks[t]! &&& usedBits a0_checks[a0_siteOf t]!) = 0)) 13 u (by decide) hu)
private theorem a0_ax0 : a0_checks[0]!.1 = a0_axis0 ∧ (a0_axis0 &&& a0_checks[0]!.2) = 0 := by decide
private theorem a0_ax1 : a0_checks[0]!.2 = a0_axis1 ∧ (a0_axis1 &&& a0_checks[0]!.1) = 0 := by decide
private theorem a0_ax0_cov : cover a0_zmasks 13 4 a0_axis0 = true := by decide
private theorem a0_ax1_cov : cover a0_zmasks 13 4 a0_axis1 = true := by decide
private theorem a0_refute (e : List Atom) (hv : validSites 14 e) (hnd : siteNodup e) (hn : normal H 14 e) (hLen : e.length < 6) (hMem : ∃ v, ⟨0, v⟩ ∈ e) : False :=
  pure_anchor_refute H 14 14 6 0 a0_coef a0_checks a0_axis0 a0_axis1 a0_siteOf a0_idxOf a0_zmasks a0_rep a0_idx a0_zero a0_ax0 a0_ax1 a0_ax0_cov a0_ax1_cov e hv hnd hn hLen hMem

-- Anchor p=7 (M=97, M0=46, M1=51)
private def a7_axis0 : Nat := 0x3fffffffffff
private def a7_axis1 : Nat := 0x1ffffffffffffc00000000000
private def a7_coefArr : Array Nat := #[0x93744860200d632c66108002, 0x9204924e8400f20c00286008, 0xfc44140200d03509c0040444, 0xa447e30006200a1929588040, 0x122c23c11ab7101731090c82d, 0x8720080a418454a2100c698, 0x1012100200937e4021220b15d, 0x3fffffffffff, 0xa04861166c2629646802180c, 0xa02e40c94494080a8160a31, 0x190f409005e65400041a1ca1, 0x488009d80e800160015fc061, 0x143a98004222988516ca0082, 0x550d38909a00080cba4705]
private def a7_coef (i : Nat) : Nat := a7_coefArr.getD i 0
private def a7_checks : Array Packed := #[(0x93744860200d632c66108002, 0x2c600401005804236851002), (0x9204924e8400f20c00286008, 0x1a204d2844c0062168d04600a), (0xfc44140200d03509c0040444, 0x1e06c3001108008c880802c15), (0xa447e30006200a1929588040, 0x66846200009c3838a1408180), (0x122c23c11ab7101731090c82d, 0x143400400233020620840e0a3), (0x8720080a418454a2100c698, 0x246b02c4271842421001ae28), (0x1012100200937e4021220b15d, 0x1410186014831b08482009316), (0x3fffffffffff, 0x1ffffffffffffc00000000000), (0xa04861166c2629646802180c, 0x488005711020c2602600404), (0xa02e40c94494080a8160a31, 0xc21690b2803c8817b040430), (0x190f409005e65400041a1ca1, 0x11816c09821068b9002880f01), (0x488009d80e800160015fc061, 0xd4801b29024801d00020d00a), (0x143a98004222988516ca0082, 0x480e6d3c03038085558141c8), (0x550d38909a00080cba4705, 0x12c31b34210006982994511)]
private def a7_zmasks : Array Nat := #[0x16c09b79fcff21c91896a6ffd, 0x4dfb2d3133ff0de172d39ff5, 0x393cbfcef2fc2363f7bd3aa, 0x119381cfff943c5c656a77e3f, 0x9c3dc3ee548ede8ce72f1750, 0x1d384fd3b58e7b8b5cefe1147, 0xbede79deb6c80b796ddf4ca0, 0x15b379ea882d9d299959de3f3, 0x1f1dc12f043b4377e04e9f1ce, 0xe6e03f67da19206ff965e05e, 0x1237fe406f137fe0ffe802f94, 0x1a3c102c3bcdc677aa834be35, 0x1fe82c2442d65ff967144b8ea]
private def a7_siteOf (u : Nat) : Nat := if u < 7 then u else u + 1
private def a7_idxOf (j : Nat) : Nat := if j < 7 then j else j - 1
private theorem a7_rep : ∀ j < 14, sums H a7_coef j 14 = a7_checks[j]! := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (sums H a7_coef u 14 = a7_checks[u]!)) 14 j (by decide) hj)
private theorem a7_idx : ∀ j < 14, j ≠ 7 → a7_idxOf j < 13 ∧ a7_siteOf (a7_idxOf j) = j := by
  intro j hj hne; exact of_decide_eq_true (all_range (fun u => decide (u ≠ 7 → a7_idxOf u < 13 ∧ a7_siteOf (a7_idxOf u) = u)) 14 j (by decide) hj) hne
private theorem a7_zero : ∀ u < 13, (a7_zmasks[u]! &&& usedBits a7_checks[a7_siteOf u]!) = 0 := by
  intro u hu; exact of_decide_eq_true (all_range (fun t => decide ((a7_zmasks[t]! &&& usedBits a7_checks[a7_siteOf t]!) = 0)) 13 u (by decide) hu)
private theorem a7_ax0 : a7_checks[7]!.1 = a7_axis0 ∧ (a7_axis0 &&& a7_checks[7]!.2) = 0 := by decide
private theorem a7_ax1 : a7_checks[7]!.2 = a7_axis1 ∧ (a7_axis1 &&& a7_checks[7]!.1) = 0 := by decide
private theorem a7_ax0_cov : cover a7_zmasks 13 4 a7_axis0 = true := by decide
private theorem a7_ax1_cov : cover a7_zmasks 13 4 a7_axis1 = true := by decide
private theorem a7_refute (e : List Atom) (hv : validSites 14 e) (hnd : siteNodup e) (hn : normal H 14 e) (hLen : e.length < 6) (hMem : ∃ v, ⟨7, v⟩ ∈ e) : False :=
  pure_anchor_refute H 14 14 6 7 a7_coef a7_checks a7_axis0 a7_axis1 a7_siteOf a7_idxOf a7_zmasks a7_rep a7_idx a7_zero a7_ax0 a7_ax1 a7_ax0_cov a7_ax1_cov e hv hnd hn hLen hMem

private theorem shifts_to_anchor : ∀ j < 14, iterPerm perm (stepsToAnchor j) j = 0 ∨ iterPerm perm (stepsToAnchor j) j = 7 := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (iterPerm perm (stepsToAnchor u) u = 0 ∨ iterPerm perm (stepsToAnchor u) u = 7)) 14 j (by decide) hj)

theorem lower_bound (e : List Atom) (hv : validSites 14 e) (hnd : siteNodup e)
    (hn : normal H 14 e) (hne : e ≠ []) (hLen : e.length < 6) : False := by
  cases e with
  | nil => exact absurd rfl hne
  | cons u t =>
    let st := stepsToAnchor u.site
    obtain ⟨hv', hnd', hn', hlen', hmem'⟩ := iterError_props H 14 14 perm Aaut perm_range perm_inj aut_eq st (u :: t) hv hnd hn
    have hU := hmem' u List.mem_cons_self
    have hAnc := shifts_to_anchor u.site (hv u List.mem_cons_self).1
    rcases hAnc with h0 | h1
    · rw [h0] at hU
      exact a0_refute _ hv' hnd' hn' (by omega) ⟨u.value, hU⟩
    · rw [h1] at hU
      exact a7_refute _ hv' hnd' hn' (by omega) ⟨u.value, hU⟩

/-- Certified TR #14 Code-Table Improvement Theorem: [[14, 4, 6; 4]]_2 --/
theorem record_ea_q2_n14_k4_c4_d6 :
    checkFullRank H Rinv 14 14 = true ∧
    checkGramCanon H PH Pmat Pinv 14 14 4 = true ∧
    (witness.length = 6 ∧ siteNodup witness ∧ validSites 14 witness ∧ normal H 14 witness ∧ ¬ ∃ c, ∀ j, encode H c 14 j = rowOfAtoms witness j) ∧
    (∀ e, validSites 14 e → siteNodup e → normal H 14 e → e ≠ [] → e.length < 6 → False) :=
  ⟨rank_ok, gram_ok, ⟨witness_len, witness_nodup, witness_valid, witness_normal, witness_nontrivial⟩, lower_bound⟩

end TR14.Rec_ea_q2_n14_k4_c4_d6
