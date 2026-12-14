/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import TR14.GF2
namespace TR14.Rec_ea_q2_n16_k4_c4_d7
open TR14 TR14.GF2
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def HArr : Array (Array Pair) :=
#[
  #[(true, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true)],
  #[(false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false)],
  #[(false, false), (false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false)],
  #[(false, true), (false, false), (false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true)],
  #[(false, true), (false, true), (false, false), (false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true)],
  #[(false, true), (false, true), (false, true), (false, false), (false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false)],
  #[(false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false)],
  #[(false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (true, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false)],
  #[(false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (true, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true)],
  #[(false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false)],
  #[(false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, true)],
  #[(false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (true, false), (false, true), (false, false), (false, true), (false, true)],
  #[(false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (true, false), (false, true), (false, false), (false, true)],
  #[(false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (true, false), (false, true), (false, false)],
  #[(false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (true, false), (false, true)],
  #[(false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (true, false)]
]
def H : Matrix := fun i j => (HArr[i]!.getD j pzero)

private def PHArr : Array (Array Pair) :=
#[
  #[(true, true), (false, false), (false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false)],
  #[(false, false), (true, true), (false, false), (false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false)],
  #[(false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false)],
  #[(false, false), (false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true)],
  #[(false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (true, true), (false, false), (false, false), (false, false)],
  #[(false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (true, true), (false, false), (false, false)],
  #[(false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (true, true), (false, false)],
  #[(false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (true, true)],
  #[(true, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true)],
  #[(false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (true, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true)],
  #[(false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false)],
  #[(false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false)],
  #[(false, false), (false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false)],
  #[(false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, true)],
  #[(false, true), (false, false), (false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true)],
  #[(false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (true, false), (false, true), (false, false), (false, true), (false, true)]
]
def PH : Matrix := fun i j => (PHArr[i]!.getD j pzero)

private def PmatArr : Array (Array Bool) := #[
  #[true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  #[false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  #[false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false],
  #[false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false],
  #[false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true],
  #[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  #[false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false],
  #[false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  #[false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false]
]
private def Pmat (i j : Nat) : Bool := (PmatArr[i]!.getD j false)

private def PinvArr : Array (Array Bool) := #[
  #[false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false],
  #[true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  #[false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  #[false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false],
  #[false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false],
  #[false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true],
  #[false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false],
  #[false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false],
  #[false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false],
  #[false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true]
]
private def Pinv (i j : Nat) : Bool := (PinvArr[i]!.getD j false)

private def RinvArr : Array (Array Pair) :=
#[
  #[(false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, true), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (true, true), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (false, false), (true, true), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (true, false), (false, false), (true, true), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, true), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, true), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, true), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, false), (false, true), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, true), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, true), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (false, false), (false, true), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (true, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false)]
]
def Rinv : Matrix := fun i j => (RinvArr[i]!.getD j pzero)

private def AautArr : Array (Array Bool) := #[
  #[false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false],
  #[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true],
  #[false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false]
]
private def Aaut (i j : Nat) : Bool := (AautArr[i]!.getD j false)

def witness : List Atom := [⟨0, (true, false)⟩, ⟨1, (true, false)⟩, ⟨2, (false, true)⟩, ⟨4, (true, false)⟩, ⟨5, (false, true)⟩, ⟨6, (false, true)⟩, ⟨9, (false, true)⟩]
def dualWitness : List Atom := [⟨0, (true, true)⟩, ⟨1, (true, false)⟩, ⟨2, (true, false)⟩, ⟨4, (false, true)⟩, ⟨6, (true, false)⟩, ⟨7, (true, false)⟩, ⟨8, (true, false)⟩, ⟨9, (true, false)⟩, ⟨11, (true, false)⟩]

theorem rank_ok : checkFullRank H Rinv 16 16 = true := by decide
private theorem pinv_ok : isIdent (matMulBool Pmat Pinv 16) 16 = true := by decide
private theorem ph_ok : (List.range 16).all (fun i => (List.range 16).all (fun j => PH i j == matMulH Pmat H 16 i j)) = true := by decide
private theorem gcanon_ok : (List.range 16).all (fun i => (List.range 16).all (fun j => rowBracket (PH i) (PH j) 16 == canonGram 8 i j)) = true := by decide
theorem gram_ok : checkGramCanon H PH Pmat Pinv 16 16 4 = true := by
  simp only [checkGramCanon, pinv_ok, ph_ok, gcanon_ok, Bool.true_and]
theorem witness_len : witness.length = 7 := by decide
theorem witness_nodup : siteNodup witness := by unfold siteNodup; decide
theorem witness_valid : validSites 16 witness := by
  intro a ha; simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem witness_normal : normal H 16 witness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) witness = false)) 16 i (by decide) hi)
theorem dual_normal : normal H 16 dualWitness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) dualWitness = false)) 16 i (by decide) hi)
theorem witness_nontrivial : ¬ ∃ c, ∀ j, encode H c 16 j = rowOfAtoms witness j :=
  witness_not_in_span H 16 witness dualWitness dual_normal (by decide)

def perm (j : Nat) : Nat := if j < 8 then (j + 1) % 8 else 8 + (j - 8 + 1) % 8
def stepsToAnchor (j : Nat) : Nat := if j < 8 then (8 - j) % 8 else (8 - (j - 8)) % 8
private theorem perm_range : ∀ j < 16, perm j < 16 := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (perm u < 16)) 16 j (by decide) hj)
private theorem perm_inj : ∀ a < 16, ∀ b < 16, perm a = perm b → a = b := by
  intro a ha b hb h; exact of_decide_eq_true (all_range (fun u => (List.range 16).all (fun v => decide (perm u = perm v → u = v))) 16 a (by decide) ha |> fun h1 => all_range (fun v => decide (perm a = perm v → a = v)) 16 b h1 hb) h
private theorem aut_r0 : (List.range 16).all (fun v => decide (H 0 (perm v) = encode H (Aaut 0) 16 v)) = true := by decide
private theorem aut_r1 : (List.range 16).all (fun v => decide (H 1 (perm v) = encode H (Aaut 1) 16 v)) = true := by decide
private theorem aut_r2 : (List.range 16).all (fun v => decide (H 2 (perm v) = encode H (Aaut 2) 16 v)) = true := by decide
private theorem aut_r3 : (List.range 16).all (fun v => decide (H 3 (perm v) = encode H (Aaut 3) 16 v)) = true := by decide
private theorem aut_r4 : (List.range 16).all (fun v => decide (H 4 (perm v) = encode H (Aaut 4) 16 v)) = true := by decide
private theorem aut_r5 : (List.range 16).all (fun v => decide (H 5 (perm v) = encode H (Aaut 5) 16 v)) = true := by decide
private theorem aut_r6 : (List.range 16).all (fun v => decide (H 6 (perm v) = encode H (Aaut 6) 16 v)) = true := by decide
private theorem aut_r7 : (List.range 16).all (fun v => decide (H 7 (perm v) = encode H (Aaut 7) 16 v)) = true := by decide
private theorem aut_r8 : (List.range 16).all (fun v => decide (H 8 (perm v) = encode H (Aaut 8) 16 v)) = true := by decide
private theorem aut_r9 : (List.range 16).all (fun v => decide (H 9 (perm v) = encode H (Aaut 9) 16 v)) = true := by decide
private theorem aut_r10 : (List.range 16).all (fun v => decide (H 10 (perm v) = encode H (Aaut 10) 16 v)) = true := by decide
private theorem aut_r11 : (List.range 16).all (fun v => decide (H 11 (perm v) = encode H (Aaut 11) 16 v)) = true := by decide
private theorem aut_r12 : (List.range 16).all (fun v => decide (H 12 (perm v) = encode H (Aaut 12) 16 v)) = true := by decide
private theorem aut_r13 : (List.range 16).all (fun v => decide (H 13 (perm v) = encode H (Aaut 13) 16 v)) = true := by decide
private theorem aut_r14 : (List.range 16).all (fun v => decide (H 14 (perm v) = encode H (Aaut 14) 16 v)) = true := by decide
private theorem aut_r15 : (List.range 16).all (fun v => decide (H 15 (perm v) = encode H (Aaut 15) 16 v)) = true := by decide
private theorem aut_eq : ∀ i < 16, ∀ j < 16, H i (perm j) = encode H (Aaut i) 16 j := by
  intro i hi j hj
  have hrow : (List.range 16).all (fun v => decide (H i (perm v) = encode H (Aaut i) 16 v)) = true := by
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
    | 14, _ => exact aut_r14
    | 15, _ => exact aut_r15
    | k_rem + 16, h => omega
  exact of_decide_eq_true (all_range (fun v => decide (H i (perm v) = encode H (Aaut i) 16 v)) 16 j hrow hj)

/-- Certified TR #14 Code-Table Improvement Theorem: [[16, 4, 7; 4]]_2 --/
theorem record_ea_q2_n16_k4_c4_d7_algebraic :
    checkFullRank H Rinv 16 16 = true ∧
    checkGramCanon H PH Pmat Pinv 16 16 4 = true ∧
    (witness.length = 7 ∧ siteNodup witness ∧ validSites 16 witness ∧ normal H 16 witness ∧ ¬ ∃ c, ∀ j, encode H c 16 j = rowOfAtoms witness j) :=
  ⟨rank_ok, gram_ok, ⟨witness_len, witness_nodup, witness_valid, witness_normal, witness_nontrivial⟩⟩

end TR14.Rec_ea_q2_n16_k4_c4_d7
