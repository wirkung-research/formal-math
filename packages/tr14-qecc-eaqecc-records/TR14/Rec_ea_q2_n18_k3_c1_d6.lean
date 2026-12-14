/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import TR14.GF2
namespace TR14.Rec_ea_q2_n18_k3_c1_d6
open TR14 TR14.GF2
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def HArr : Array (Array Pair) :=
#[
  #[(true, true), (true, false), (true, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false)],
  #[(true, true), (false, true), (false, true), (true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false)],
  #[(false, true), (true, true), (false, true), (false, true), (true, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true)],
  #[(true, true), (true, true), (false, false), (false, true), (false, false), (true, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true)],
  #[(true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (true, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false)],
  #[(false, true), (true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (true, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true)],
  #[(true, false), (true, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (true, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false)],
  #[(true, false), (true, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (true, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true)],
  #[(true, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (true, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false)],
  #[(false, true), (true, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (true, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false)],
  #[(true, true), (true, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, true)],
  #[(true, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (true, false), (false, false), (false, true), (false, false), (false, false)],
  #[(false, true), (true, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (true, false), (false, false), (false, true), (false, false)],
  #[(true, false), (true, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (true, true), (false, false), (false, true)],
  #[(true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (true, true), (false, false)],
  #[(false, true), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (true, true)]
]
def H : Matrix := fun i j => (HArr[i]!.getD j pzero)

private def PHArr : Array (Array Pair) :=
#[
  #[(true, true), (false, true), (false, true), (true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false)],
  #[(false, true), (true, true), (false, true), (false, true), (true, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true)],
  #[(false, false), (false, true), (true, true), (false, true), (false, true), (true, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true)],
  #[(true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (true, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false)],
  #[(false, true), (true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (true, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true)],
  #[(false, true), (false, true), (true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (true, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false)],
  #[(true, false), (false, true), (true, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (true, false), (true, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true)],
  #[(false, false), (true, false), (true, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (true, true), (false, true), (true, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true)],
  #[(false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (true, true), (false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (false, false), (true, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (true, false), (false, true), (false, true), (false, true), (true, false), (false, false), (false, false), (false, false), (false, true)],
  #[(false, false), (true, false), (true, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (true, true), (false, true), (false, false), (false, true), (false, false), (true, false), (false, true), (false, true), (false, true)],
  #[(false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (true, true), (false, false), (false, false), (false, false), (false, false), (false, false), (true, true), (false, false), (false, false)],
  #[(true, true), (false, true), (true, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (true, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (true, true), (false, true)],
  #[(false, false), (true, true), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (true, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (true, false)],
  #[(true, true), (true, false), (true, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false)],
  #[(true, false), (true, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (true, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true)]
]
def PH : Matrix := fun i j => (PHArr[i]!.getD j pzero)

private def PmatArr : Array (Array Bool) := #[
  #[false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  #[true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
  #[true, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false],
  #[true, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false],
  #[true, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false],
  #[true, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false],
  #[false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false],
  #[true, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false],
  #[true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true],
  #[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false]
]
private def Pmat (i j : Nat) : Bool := (PmatArr[i]!.getD j false)

private def PinvArr : Array (Array Bool) := #[
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false],
  #[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false],
  #[false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true],
  #[false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true],
  #[false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, true],
  #[false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true],
  #[false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, true],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, true],
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true],
  #[false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, true],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true]
]
private def Pinv (i j : Nat) : Bool := (PinvArr[i]!.getD j false)

private def RinvArr : Array (Array Pair) :=
#[
  #[(true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false)],
  #[(true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false)],
  #[(true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false)],
  #[(false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, true), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false)],
  #[(false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, true), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false)],
  #[(true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, true), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false)],
  #[(false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, true), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false)]
]
def Rinv : Matrix := fun i j => (RinvArr[i]!.getD j pzero)

private def AautArr : Array (Array Bool) := #[
  #[false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
  #[true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
  #[false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false],
  #[false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true],
  #[false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false],
  #[false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false],
  #[false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false],
  #[false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false]
]
private def Aaut (i j : Nat) : Bool := (AautArr[i]!.getD j false)

def witness : List Atom := [⟨2, (true, false)⟩, ⟨4, (false, true)⟩, ⟨8, (true, true)⟩, ⟨12, (true, false)⟩, ⟨15, (true, true)⟩, ⟨17, (false, true)⟩]
def dualWitness : List Atom := [⟨0, (true, false)⟩, ⟨1, (true, true)⟩, ⟨2, (true, false)⟩, ⟨4, (true, false)⟩, ⟨7, (true, false)⟩, ⟨9, (true, false)⟩, ⟨10, (true, false)⟩, ⟨12, (true, false)⟩, ⟨13, (true, false)⟩, ⟨14, (true, false)⟩]

theorem rank_ok : checkFullRank H Rinv 16 18 = true := by decide
private theorem pinv_ok : isIdent (matMulBool Pmat Pinv 16) 16 = true := by decide
private theorem ph_ok : (List.range 16).all (fun i => (List.range 18).all (fun j => PH i j == matMulH Pmat H 16 i j)) = true := by decide
private theorem gcanon_ok : (List.range 16).all (fun i => (List.range 16).all (fun j => rowBracket (PH i) (PH j) 18 == canonGram 14 i j)) = true := by decide
theorem gram_ok : checkGramCanon H PH Pmat Pinv 16 18 1 = true := by
  simp only [checkGramCanon, pinv_ok, ph_ok, gcanon_ok, Bool.true_and]
theorem witness_len : witness.length = 6 := by decide
theorem witness_nodup : siteNodup witness := by unfold siteNodup; decide
theorem witness_valid : validSites 18 witness := by
  intro a ha; simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem witness_normal : normal H 16 witness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) witness = false)) 16 i (by decide) hi)
theorem dual_normal : normal H 16 dualWitness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) dualWitness = false)) 16 i (by decide) hi)
theorem witness_nontrivial : ¬ ∃ c, ∀ j, encode H c 16 j = rowOfAtoms witness j :=
  witness_not_in_span H 16 witness dualWitness dual_normal (by decide)

def perm (j : Nat) : Nat := if j < 9 then (j + 1) % 9 else 9 + (j - 9 + 1) % 9
def stepsToAnchor (j : Nat) : Nat := if j < 9 then (9 - j) % 9 else (9 - (j - 9)) % 9
private theorem perm_range : ∀ j < 18, perm j < 18 := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (perm u < 18)) 18 j (by decide) hj)
private theorem perm_inj : ∀ a < 18, ∀ b < 18, perm a = perm b → a = b := by
  intro a ha b hb h; exact of_decide_eq_true (all_range (fun u => (List.range 18).all (fun v => decide (perm u = perm v → u = v))) 18 a (by decide) ha |> fun h1 => all_range (fun v => decide (perm a = perm v → a = v)) 18 b h1 hb) h
private theorem aut_r0 : (List.range 18).all (fun v => decide (H 0 (perm v) = encode H (Aaut 0) 16 v)) = true := by decide
private theorem aut_r1 : (List.range 18).all (fun v => decide (H 1 (perm v) = encode H (Aaut 1) 16 v)) = true := by decide
private theorem aut_r2 : (List.range 18).all (fun v => decide (H 2 (perm v) = encode H (Aaut 2) 16 v)) = true := by decide
private theorem aut_r3 : (List.range 18).all (fun v => decide (H 3 (perm v) = encode H (Aaut 3) 16 v)) = true := by decide
private theorem aut_r4 : (List.range 18).all (fun v => decide (H 4 (perm v) = encode H (Aaut 4) 16 v)) = true := by decide
private theorem aut_r5 : (List.range 18).all (fun v => decide (H 5 (perm v) = encode H (Aaut 5) 16 v)) = true := by decide
private theorem aut_r6 : (List.range 18).all (fun v => decide (H 6 (perm v) = encode H (Aaut 6) 16 v)) = true := by decide
private theorem aut_r7 : (List.range 18).all (fun v => decide (H 7 (perm v) = encode H (Aaut 7) 16 v)) = true := by decide
private theorem aut_r8 : (List.range 18).all (fun v => decide (H 8 (perm v) = encode H (Aaut 8) 16 v)) = true := by decide
private theorem aut_r9 : (List.range 18).all (fun v => decide (H 9 (perm v) = encode H (Aaut 9) 16 v)) = true := by decide
private theorem aut_r10 : (List.range 18).all (fun v => decide (H 10 (perm v) = encode H (Aaut 10) 16 v)) = true := by decide
private theorem aut_r11 : (List.range 18).all (fun v => decide (H 11 (perm v) = encode H (Aaut 11) 16 v)) = true := by decide
private theorem aut_r12 : (List.range 18).all (fun v => decide (H 12 (perm v) = encode H (Aaut 12) 16 v)) = true := by decide
private theorem aut_r13 : (List.range 18).all (fun v => decide (H 13 (perm v) = encode H (Aaut 13) 16 v)) = true := by decide
private theorem aut_r14 : (List.range 18).all (fun v => decide (H 14 (perm v) = encode H (Aaut 14) 16 v)) = true := by decide
private theorem aut_r15 : (List.range 18).all (fun v => decide (H 15 (perm v) = encode H (Aaut 15) 16 v)) = true := by decide
private theorem aut_eq : ∀ i < 16, ∀ j < 18, H i (perm j) = encode H (Aaut i) 16 j := by
  intro i hi j hj
  have hrow : (List.range 18).all (fun v => decide (H i (perm v) = encode H (Aaut i) 16 v)) = true := by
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
  exact of_decide_eq_true (all_range (fun v => decide (H i (perm v) = encode H (Aaut i) 16 v)) 18 j hrow hj)

-- Anchor p=0 (M=113, M0=66, M1=47)
private def a0_axis0 : Nat := 0x3ffffffffffffffff
private def a0_axis1 : Nat := 0x1fffffffffffc0000000000000000
private def a0_coefArr : Array Nat := #[0x130003e80111c2e19092812c0094, 0x11a81026022823e1387000028a321, 0xed268e000410080c0ec060412904, 0x10664208860858ad45a6314284d18, 0x880602411064822a40e32408211, 0x72c34820b5003430d18880101d20, 0x89ad028a2008005820a00a450104, 0x14ec44109c03b2ad442a0121c400, 0x202210228942e0005544140600d9, 0x2880208a3d108302434198251036, 0x8dcd18b9200204003c08005a3afb, 0x3083550280384405908220180224, 0xc30b11480a8020a00c3270445120, 0xcbe01cf10030801472600e6c1, 0x744e4260870d0038a0341b38880, 0x1119814a00214019f800a9b182188]
private def a0_coef (i : Nat) : Nat := a0_coefArr.getD i 0
private def a0_checks : Array Packed := #[(0x3ffffffffffffffff, 0x1fffffffffffc0000000000000000), (0x60122000b61963c983052b120008, 0x4008000e06a09283201123560200), (0x130003e80111c2e19092812c0094, 0x1418392f0040052c380c2103002b1), (0x11a81026022823e1387000028a321, 0x58400041204d5f9ba7004c022021), (0xed268e000410080c0ec060412904, 0x1cc060a0040f06604c61060408144), (0x10664208860858ad45a6314284d18, 0x80602495508c909010e21628c952), (0x880602411064822a40e32408211, 0xc481387499244803111c18005885), (0x72c34820b5003430d18880101d20, 0x102c649a0344b3524d0a111c01103), (0x89ad028a2008005820a00a450104, 0x2c15320160021468109c00cc2100), (0x14ec44109c03b2ad442a0121c400, 0x18440a730cc820405d52258a18070), (0x202210228942e0005544140600d9, 0x1a0721d4418c3c1d010442ad00089), (0x2880208a3d108302434198251036, 0x2ad1a8886d10610648091e191420), (0x8dcd18b9200204003c08005a3afb, 0x85b8dd00124d403c0001614ee9), (0x3083550280384405908220180224, 0xb00352002124441da40187a43e6c), (0xc30b11480a8020a00c3270445120, 0xc4125e08ca893c2168009d406082), (0xcbe01cf10030801472600e6c1, 0x180c3e078d0c01280373c6818211), (0x744e4260870d0038a0341b38880, 0x2702d000a600c0368b460e3e02a), (0x1119814a00214019f800a9b182188, 0x113410a0a09002d27c44481a408e)]
private def a0_zmasks : Array Nat := #[0x19fe5dff149460c345cead4a9fdf7, 0xac7c6c07faee2d1c6f2d6ec3fd4a, 0xa53efd9edd30806458ffb3d55cde, 0x12d971ffbb0f91f3312f9fbe56bb, 0x799bdb628f72652ba51ce9d732a5, 0x1337e878b66d9b7dc4ae1c5bf256a, 0x8d38b65f4ab4cacb2e566e2fe2dc, 0x15242cd749ff5eb87cf43f532defb, 0x6b1318cf237c49522ad5a65e3b8f, 0x5f8de299663c1e2faabbc129ff26, 0x1d52e577582ef1cf9b4b661c2ebc9, 0x172324702dfedb2bfc3f7fe848104, 0x14f7ca8fd5ec3bbe24b7c5843c193, 0x138e4a0b73576c35e93cd02bb8e5d, 0x1e7f341f830e3fcd7fc88197e192e, 0x1f88b12d9f58f23fc15489e0c1755, 0xee43eb5f5d6bfc2003b124e59e71]
private def a0_siteOf (u : Nat) : Nat := if u < 0 then u else u + 1
private def a0_idxOf (j : Nat) : Nat := if j < 0 then j else j - 1
private theorem a0_rep : ∀ j < 18, sums H a0_coef j 16 = a0_checks[j]! := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (sums H a0_coef u 16 = a0_checks[u]!)) 18 j (by decide) hj)
private theorem a0_idx : ∀ j < 18, j ≠ 0 → a0_idxOf j < 17 ∧ a0_siteOf (a0_idxOf j) = j := by
  intro j hj hne; exact of_decide_eq_true (all_range (fun u => decide (u ≠ 0 → a0_idxOf u < 17 ∧ a0_siteOf (a0_idxOf u) = u)) 18 j (by decide) hj) hne
private theorem a0_zero : ∀ u < 17, (a0_zmasks[u]! &&& usedBits a0_checks[a0_siteOf u]!) = 0 := by
  intro u hu; exact of_decide_eq_true (all_range (fun t => decide ((a0_zmasks[t]! &&& usedBits a0_checks[a0_siteOf t]!) = 0)) 17 u (by decide) hu)
private theorem a0_ax0 : a0_checks[0]!.1 = a0_axis0 ∧ (a0_axis0 &&& a0_checks[0]!.2) = 0 := by decide
private theorem a0_ax1 : a0_checks[0]!.2 = a0_axis1 ∧ (a0_axis1 &&& a0_checks[0]!.1) = 0 := by decide
private theorem a0_ax0_cov : cover a0_zmasks 17 4 a0_axis0 = true := by decide
private theorem a0_ax1_cov : cover a0_zmasks 17 4 a0_axis1 = true := by decide
private theorem a0_refute (e : List Atom) (hv : validSites 18 e) (hnd : siteNodup e) (hn : normal H 16 e) (hLen : e.length < 6) (hMem : ∃ v, ⟨0, v⟩ ∈ e) : False :=
  pure_anchor_refute H 16 18 6 0 a0_coef a0_checks a0_axis0 a0_axis1 a0_siteOf a0_idxOf a0_zmasks a0_rep a0_idx a0_zero a0_ax0 a0_ax1 a0_ax0_cov a0_ax1_cov e hv hnd hn hLen hMem

-- Anchor p=9 (M=120, M0=58, M1=62)
private def a9_axis0 : Nat := 0x3ffffffffffffff
private def a9_axis1 : Nat := 0xfffffffffffffffc00000000000000
private def a9_coefArr : Array Nat := #[0x4650a15109220a4200302a42048108, 0x7841086202809d0100058831252446, 0x21940bcac4ac004c32454c00c3150, 0x20c90d83d19891900918f504008060, 0xd22e05a04300a26314af0418521099, 0xa8aa612880080d740ae318881002cf, 0xc30130931ca21d632044030d8a20, 0x3ffffffffffffff, 0x1980686078592a044010e234004084, 0xa000e203ca0ae21924fb4002611400, 0x82481000024838278420b0b1b24200, 0x405948918b205204620092a80a780, 0xa000b629f1485226042082c8482e, 0x2060649961740c0880516c2014100, 0x105e0a059e9041358758a1fe200222, 0x8208ed8100114005022a800f05812]
private def a9_coef (i : Nat) : Nat := a9_coefArr.getD i 0
private def a9_checks : Array Packed := #[(0x41a04085600210580c10040092a64e, 0x510800002421c08804888c0804a710), (0xe427f6520041321002c84601004014, 0x43d40904050161000504140030a51), (0x4650a15109220a4200302a42048108, 0x940288110e111262100931460a2100), (0x7841086202809d0100058831252446, 0x41d42a440200044c610c9900251ed2), (0x21940bcac4ac004c32454c00c3150, 0x100e01c0a4a4083712040208d11c5), (0x20c90d83d19891900918f504008060, 0x34020181009820b0c19eb72400c830), (0xd22e05a04300a26314af0418521099, 0x381250604184026bc4838404344101), (0xa8aa612880080d740ae318881002cf, 0x88a84029203e406603c2120c62024d), (0xc30130931ca21d632044030d8a20, 0x55b13110308e28802220402f3082a), (0x3ffffffffffffff, 0xfffffffffffffffc00000000000000), (0x1980686078592a044010e234004084, 0x8a24200028a92b000091322489f0a0), (0xa000e203ca0ae21924fb4002611400, 0x6c0062004d000784bc2a0304302004), (0x82481000024838278420b0b1b24200, 0x88a00608060fee316a489010890a40), (0x405948918b205204620092a80a780, 0x71434651898b04221a200b9a6e61a0), (0xa000b629f1485226042082c8482e, 0x208001401887c8e01402418d8c449d), (0x2060649961740c0880516c2014100, 0x11055415b256280200400b55808108), (0x105e0a059e9041358758a1fe200222, 0x10a82b1680a00018020bb197020391), (0x8208ed8100114005022a800f05812, 0x214b48679843004632748c0a01712)]
private def a9_zmasks : Array Nat := #[0xae57bf7a9bdc2f27f36773f76958a1, 0x1bc0092dbfaec9effd27b8befcb5aa, 0x29ad56aef0cce59defc6c4b9f15ef7, 0x862ad599fd7f62b29ef266cedac129, 0xfce61f4351b53f780cdbab1f72ce2a, 0xcb34f27c2e674e4f366108dbff378f, 0x5c1aa1fbc7b5d942b507be389ae66, 0x57559ed65fc1b289f41ce5738dfd30, 0xfa24ecce6ce31d629cddbbfc0075d5, 0x645b979f8706d4fbbf6e0dcb760f5b, 0x13ff1dfc30f518624304bcf98ecbfb, 0x7517e9f7f9b001c811974f4e44b5bf, 0x8ab829266644fadda1dff44511185f, 0xdf5ffe09c608370dc9f99e7033b340, 0xecf8a9a249a8973d77bae0287e3ef7, 0xef01d4e8614fbec278a44e00ddfc4c, 0xf5cb4121867acbfb8cd8173f0fa0ed]
private def a9_siteOf (u : Nat) : Nat := if u < 9 then u else u + 1
private def a9_idxOf (j : Nat) : Nat := if j < 9 then j else j - 1
private theorem a9_rep : ∀ j < 18, sums H a9_coef j 16 = a9_checks[j]! := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (sums H a9_coef u 16 = a9_checks[u]!)) 18 j (by decide) hj)
private theorem a9_idx : ∀ j < 18, j ≠ 9 → a9_idxOf j < 17 ∧ a9_siteOf (a9_idxOf j) = j := by
  intro j hj hne; exact of_decide_eq_true (all_range (fun u => decide (u ≠ 9 → a9_idxOf u < 17 ∧ a9_siteOf (a9_idxOf u) = u)) 18 j (by decide) hj) hne
private theorem a9_zero : ∀ u < 17, (a9_zmasks[u]! &&& usedBits a9_checks[a9_siteOf u]!) = 0 := by
  intro u hu; exact of_decide_eq_true (all_range (fun t => decide ((a9_zmasks[t]! &&& usedBits a9_checks[a9_siteOf t]!) = 0)) 17 u (by decide) hu)
private theorem a9_ax0 : a9_checks[9]!.1 = a9_axis0 ∧ (a9_axis0 &&& a9_checks[9]!.2) = 0 := by decide
private theorem a9_ax1 : a9_checks[9]!.2 = a9_axis1 ∧ (a9_axis1 &&& a9_checks[9]!.1) = 0 := by decide
private theorem a9_ax0_cov : cover a9_zmasks 17 4 a9_axis0 = true := by decide
private theorem a9_ax1_cov : cover a9_zmasks 17 4 a9_axis1 = true := by decide
private theorem a9_refute (e : List Atom) (hv : validSites 18 e) (hnd : siteNodup e) (hn : normal H 16 e) (hLen : e.length < 6) (hMem : ∃ v, ⟨9, v⟩ ∈ e) : False :=
  pure_anchor_refute H 16 18 6 9 a9_coef a9_checks a9_axis0 a9_axis1 a9_siteOf a9_idxOf a9_zmasks a9_rep a9_idx a9_zero a9_ax0 a9_ax1 a9_ax0_cov a9_ax1_cov e hv hnd hn hLen hMem

private theorem shifts_to_anchor : ∀ j < 18, iterPerm perm (stepsToAnchor j) j = 0 ∨ iterPerm perm (stepsToAnchor j) j = 9 := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (iterPerm perm (stepsToAnchor u) u = 0 ∨ iterPerm perm (stepsToAnchor u) u = 9)) 18 j (by decide) hj)

theorem lower_bound (e : List Atom) (hv : validSites 18 e) (hnd : siteNodup e)
    (hn : normal H 16 e) (hne : e ≠ []) (hLen : e.length < 6) : False := by
  cases e with
  | nil => exact absurd rfl hne
  | cons u t =>
    let st := stepsToAnchor u.site
    obtain ⟨hv', hnd', hn', hlen', hmem'⟩ := iterError_props H 16 18 perm Aaut perm_range perm_inj aut_eq st (u :: t) hv hnd hn
    have hU := hmem' u List.mem_cons_self
    have hAnc := shifts_to_anchor u.site (hv u List.mem_cons_self).1
    rcases hAnc with h0 | h1
    · rw [h0] at hU
      exact a0_refute _ hv' hnd' hn' (by omega) ⟨u.value, hU⟩
    · rw [h1] at hU
      exact a9_refute _ hv' hnd' hn' (by omega) ⟨u.value, hU⟩

/-- Certified TR #14 Code-Table Improvement Theorem: [[18, 3, 6; 1]]_2 --/
theorem record_ea_q2_n18_k3_c1_d6 :
    checkFullRank H Rinv 16 18 = true ∧
    checkGramCanon H PH Pmat Pinv 16 18 1 = true ∧
    (witness.length = 6 ∧ siteNodup witness ∧ validSites 18 witness ∧ normal H 16 witness ∧ ¬ ∃ c, ∀ j, encode H c 16 j = rowOfAtoms witness j) ∧
    (∀ e, validSites 18 e → siteNodup e → normal H 16 e → e ≠ [] → e.length < 6 → False) :=
  ⟨rank_ok, gram_ok, ⟨witness_len, witness_nodup, witness_valid, witness_normal, witness_nontrivial⟩, lower_bound⟩

end TR14.Rec_ea_q2_n18_k3_c1_d6
