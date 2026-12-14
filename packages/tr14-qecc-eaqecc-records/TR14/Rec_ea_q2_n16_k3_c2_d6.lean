/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import TR14.GF2
namespace TR14.Rec_ea_q2_n16_k3_c2_d6
open TR14 TR14.GF2
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def HArr : Array (Array Pair) :=
#[
  #[(true, false), (true, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true)],
  #[(true, true), (false, false), (true, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false)],
  #[(true, false), (false, true), (false, true), (true, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false)],
  #[(true, true), (false, false), (false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true)],
  #[(true, false), (false, true), (false, true), (false, true), (false, true), (true, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true)],
  #[(true, true), (false, false), (false, false), (false, false), (false, false), (false, false), (true, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false)],
  #[(true, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (true, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true)],
  #[(true, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, false), (true, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true)],
  #[(true, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (true, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false)],
  #[(true, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (true, false), (false, false), (false, false), (false, true), (false, false), (false, true)],
  #[(true, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (true, false), (false, true), (false, false), (false, false), (false, true)],
  #[(true, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (true, true), (false, true), (false, true), (false, true)],
  #[(true, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (true, true), (false, false), (false, false)],
  #[(true, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (true, false), (false, true)],
  #[(true, true), (false, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (true, true)]
]
def H : Matrix := fun i j => (HArr[i]!.getD j pzero)

private def PHArr : Array (Array Pair) :=
#[
  #[(true, true), (true, true), (true, true), (true, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true)],
  #[(true, true), (false, false), (false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true)],
  #[(false, false), (true, true), (false, false), (false, false), (false, false), (true, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false)],
  #[(false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (true, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false)],
  #[(true, true), (true, true), (true, true), (false, false), (false, false), (false, false), (false, false), (true, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false)],
  #[(true, false), (false, true), (true, false), (false, true), (false, false), (false, false), (false, false), (false, false), (true, true), (false, false), (true, true), (false, true), (false, false), (false, true), (false, false), (false, false)],
  #[(true, true), (false, true), (true, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (true, true), (false, false), (true, false), (false, true), (false, false), (false, true), (false, true)],
  #[(false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false)],
  #[(true, false), (false, true), (true, true), (false, false), (false, false), (false, false), (false, true), (false, true), (true, true), (false, false), (false, true), (false, true), (false, false), (false, true), (true, false), (false, false)],
  #[(true, false), (false, true), (true, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (true, true), (false, false), (false, false), (false, true), (false, false), (false, true), (true, true)],
  #[(true, false), (true, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true)],
  #[(true, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, false), (true, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true)],
  #[(false, true), (true, false), (true, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true)],
  #[(true, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (true, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false)]
]
def PH : Matrix := fun i j => (PHArr[i]!.getD j pzero)

private def PmatArr : Array (Array Bool) := #[
  #[true, true, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  #[true, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  #[false, true, false, false, false, true, false, false, false, false, false, false, false, false, false],
  #[true, true, false, false, false, false, true, false, false, false, false, false, false, false, false],
  #[false, true, false, false, false, false, false, true, false, true, false, false, false, false, false],
  #[false, true, false, false, false, false, false, false, true, false, true, false, false, false, false],
  #[false, false, false, false, false, false, false, true, false, false, false, true, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, false, true, false, false],
  #[false, true, false, false, false, false, false, true, false, false, false, false, false, true, false],
  #[false, true, false, false, false, false, false, false, true, false, false, false, false, false, true],
  #[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  #[true, true, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, false, false, false, false]
]
private def Pmat (i j : Nat) : Bool := (PmatArr[i]!.getD j false)

private def PinvArr : Array (Array Bool) := #[
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, true, false],
  #[true, false, false, false, false, false, false, false, false, false, false, false, false, true, false],
  #[false, true, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, true, false, false, false, false, false, false, false, false, true, false, false, false],
  #[false, false, false, true, false, false, false, false, false, false, false, true, false, true, false],
  #[false, false, false, false, true, false, false, false, false, false, false, false, false, true, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, true, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, true],
  #[false, false, false, false, false, true, false, false, false, false, false, true, true, true, false],
  #[false, false, false, false, false, false, true, false, false, false, false, true, false, true, true],
  #[false, false, false, false, false, false, false, true, false, false, false, false, true, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, false, false, false, true],
  #[false, false, false, false, false, false, false, false, false, true, false, true, true, true, false],
  #[false, false, false, false, false, false, false, false, false, false, true, true, false, true, true]
]
private def Pinv (i j : Nat) : Bool := (PinvArr[i]!.getD j false)

private def RinvArr : Array (Array Pair) :=
#[
  #[(true, true), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false)],
  #[(true, true), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false)],
  #[(true, true), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false)],
  #[(true, true), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, true), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, true), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false)],
  #[(true, true), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, true), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, true), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false)],
  #[(true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, true), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, true), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, true), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false)],
  #[(false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, true), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false)],
  #[(true, true), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, true), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false)],
  #[(true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, true), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)]
]
def Rinv : Matrix := fun i j => (RinvArr[i]!.getD j pzero)

private def AautArr : Array (Array Bool) := #[
  #[false, false, false, false, false, false, true, false, false, false, false, false, false, false, false],
  #[true, false, false, false, false, false, true, false, false, false, false, false, false, false, false],
  #[false, true, false, false, false, false, true, false, false, false, false, false, false, false, false],
  #[false, false, true, false, false, false, true, false, false, false, false, false, false, false, false],
  #[false, false, false, true, false, false, true, false, false, false, false, false, false, false, false],
  #[false, false, false, false, true, false, true, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, true, true, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, true, false, false, false, false, false, false, false, true],
  #[false, false, false, false, false, false, true, true, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, true, false, true, false, false, false, false, false, false],
  #[false, false, false, false, false, false, true, false, false, true, false, false, false, false, false],
  #[false, false, false, false, false, false, true, false, false, false, true, false, false, false, false],
  #[false, false, false, false, false, false, true, false, false, false, false, true, false, false, false],
  #[false, false, false, false, false, false, true, false, false, false, false, false, true, false, false],
  #[false, false, false, false, false, false, true, false, false, false, false, false, false, true, false]
]
private def Aaut (i j : Nat) : Bool := (AautArr[i]!.getD j false)

def witness : List Atom := [⟨0, (false, true)⟩, ⟨3, (true, false)⟩, ⟨6, (false, true)⟩, ⟨7, (true, false)⟩, ⟨8, (true, false)⟩, ⟨13, (true, false)⟩]
def dualWitness : List Atom := [⟨0, (false, true)⟩, ⟨2, (true, false)⟩, ⟨3, (true, false)⟩, ⟨4, (true, false)⟩, ⟨8, (false, true)⟩, ⟨9, (true, true)⟩, ⟨11, (true, false)⟩, ⟨12, (true, false)⟩]

theorem rank_ok : checkFullRank H Rinv 15 16 = true := by decide
private theorem pinv_ok : isIdent (matMulBool Pmat Pinv 15) 15 = true := by decide
private theorem ph_ok : (List.range 15).all (fun i => (List.range 16).all (fun j => PH i j == matMulH Pmat H 15 i j)) = true := by decide
private theorem gcanon_ok : (List.range 15).all (fun i => (List.range 15).all (fun j => rowBracket (PH i) (PH j) 16 == canonGram 11 i j)) = true := by decide
theorem gram_ok : checkGramCanon H PH Pmat Pinv 15 16 2 = true := by
  simp only [checkGramCanon, pinv_ok, ph_ok, gcanon_ok, Bool.true_and]
theorem witness_len : witness.length = 6 := by decide
theorem witness_nodup : siteNodup witness := by unfold siteNodup; decide
theorem witness_valid : validSites 16 witness := by
  intro a ha; simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem witness_normal : normal H 15 witness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) witness = false)) 15 i (by decide) hi)
theorem dual_normal : normal H 15 dualWitness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) dualWitness = false)) 15 i (by decide) hi)
theorem witness_nontrivial : ¬ ∃ c, ∀ j, encode H c 15 j = rowOfAtoms witness j :=
  witness_not_in_span H 15 witness dualWitness dual_normal (by decide)

def perm (j : Nat) : Nat := if j < 8 then (j + 1) % 8 else 8 + (j - 8 + 1) % 8
def stepsToAnchor (j : Nat) : Nat := if j < 8 then (8 - j) % 8 else (8 - (j - 8)) % 8
private theorem perm_range : ∀ j < 16, perm j < 16 := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (perm u < 16)) 16 j (by decide) hj)
private theorem perm_inj : ∀ a < 16, ∀ b < 16, perm a = perm b → a = b := by
  intro a ha b hb h; exact of_decide_eq_true (all_range (fun u => (List.range 16).all (fun v => decide (perm u = perm v → u = v))) 16 a (by decide) ha |> fun h1 => all_range (fun v => decide (perm a = perm v → a = v)) 16 b h1 hb) h
private theorem aut_r0 : (List.range 16).all (fun v => decide (H 0 (perm v) = encode H (Aaut 0) 15 v)) = true := by decide
private theorem aut_r1 : (List.range 16).all (fun v => decide (H 1 (perm v) = encode H (Aaut 1) 15 v)) = true := by decide
private theorem aut_r2 : (List.range 16).all (fun v => decide (H 2 (perm v) = encode H (Aaut 2) 15 v)) = true := by decide
private theorem aut_r3 : (List.range 16).all (fun v => decide (H 3 (perm v) = encode H (Aaut 3) 15 v)) = true := by decide
private theorem aut_r4 : (List.range 16).all (fun v => decide (H 4 (perm v) = encode H (Aaut 4) 15 v)) = true := by decide
private theorem aut_r5 : (List.range 16).all (fun v => decide (H 5 (perm v) = encode H (Aaut 5) 15 v)) = true := by decide
private theorem aut_r6 : (List.range 16).all (fun v => decide (H 6 (perm v) = encode H (Aaut 6) 15 v)) = true := by decide
private theorem aut_r7 : (List.range 16).all (fun v => decide (H 7 (perm v) = encode H (Aaut 7) 15 v)) = true := by decide
private theorem aut_r8 : (List.range 16).all (fun v => decide (H 8 (perm v) = encode H (Aaut 8) 15 v)) = true := by decide
private theorem aut_r9 : (List.range 16).all (fun v => decide (H 9 (perm v) = encode H (Aaut 9) 15 v)) = true := by decide
private theorem aut_r10 : (List.range 16).all (fun v => decide (H 10 (perm v) = encode H (Aaut 10) 15 v)) = true := by decide
private theorem aut_r11 : (List.range 16).all (fun v => decide (H 11 (perm v) = encode H (Aaut 11) 15 v)) = true := by decide
private theorem aut_r12 : (List.range 16).all (fun v => decide (H 12 (perm v) = encode H (Aaut 12) 15 v)) = true := by decide
private theorem aut_r13 : (List.range 16).all (fun v => decide (H 13 (perm v) = encode H (Aaut 13) 15 v)) = true := by decide
private theorem aut_r14 : (List.range 16).all (fun v => decide (H 14 (perm v) = encode H (Aaut 14) 15 v)) = true := by decide
private theorem aut_eq : ∀ i < 15, ∀ j < 16, H i (perm j) = encode H (Aaut i) 15 j := by
  intro i hi j hj
  have hrow : (List.range 16).all (fun v => decide (H i (perm v) = encode H (Aaut i) 15 v)) = true := by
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
    | k_rem + 15, h => omega
  exact of_decide_eq_true (all_range (fun v => decide (H i (perm v) = encode H (Aaut i) 15 v)) 16 j hrow hj)

-- Anchor p=0 (M=104, M0=54, M1=50)
private def a0_axis0 : Nat := 0x3fffffffffffff
private def a0_axis1 : Nat := 0xffffffffffffc0000000000000
private def a0_coefArr : Array Nat := #[0x40a801444b2291bd9181424960, 0x41a24042450b4090062207aa9b, 0x10442020fa0039034331422308, 0x81b0244108880c331108118235, 0xcc0cc202030040608110057a0a, 0x3420001881300440089440858c, 0xde2094802856649c0912041040, 0x2c12086314c88c15a125a8d00, 0x20005424a00e122c90411a8d02, 0x849070b504142410708231104f, 0xc4100b73c8c121132821f01060, 0x10c1c3680453500641664800a0, 0x4c02a4879c2310000ac5685200, 0x817cc01491202494260c052050, 0x90cbb620200002245ac0c2022]
private def a0_coef (i : Nat) : Nat := a0_coefArr.getD i 0
private def a0_checks : Array Packed := #[(0x3fffffffffffff, 0xffffffffffffc0000000000000), (0x40a801444b2291bd9181424960, 0x20a90200401487120160034940), (0x41a24042450b4090062207aa9b, 0x110000c82da201b006a085650b), (0x10442020fa0039034331422308, 0x12042c00aca1b0424120822305), (0x81b0244108880c331108118235, 0xa153884108a90a3a980e00c028), (0xcc0cc202030040608110057a0a, 0xd20fd20b01048c249001242888), (0x3420001881300440089440858c, 0xd6c0090408047c8c41c84a501), (0xde2094802856649c0912041040, 0x149098102102cc6830000c1010), (0x2c12086314c88c15a125a8d00, 0xa90210404c8c0959c2421c802), (0x20005424a00e122c90411a8d02, 0xc10216108442120d0448109d19), (0x849070b504142410708231104f, 0xbac00090060d3459404057184e), (0xc4100b73c8c121132821f01060, 0x46100038d8c82e538c28206260), (0x10c1c3680453500641664800a0, 0x784c6034462228462428886a2), (0x4c02a4879c2310000ac5685200, 0x3824950c085b87001a6f108164), (0x817cc01491202494260c052050, 0x126f46a10602d1604d5560411), (0x90cbb620200002245ac0c2022, 0x9c490d90216400028fc882ce2)]
private def a0_zmasks : Array Nat := #[0x9f56fcbbb4c968406e1ebcb69f, 0xae5dbf359254be4ff95d781064, 0xedbbd3df015e46bcbcce3ddcf2, 0x5e0c53bef756f1c466f1ee3dc2, 0x21f02df4fcfb339b6eeeda8575, 0xc293ff673e4fb83733633b5a72, 0x214f636fd6a91303c6edf3efaf, 0xf52ede79ca33372a21c98432fd, 0x1efda9cb5bb1edd26bb6e562e4, 0x412f8f4af9e2cba68f3d88e7b0, 0x39eff4842736d0ac53d60f8d9f, 0xe83a3894bb8c8d799c9937795d, 0x83d94a70638468ffe510872c9b, 0x7e810b816e9fd269d922a8dbae, 0xf6334404fde9bfdd920373d31d]
private def a0_siteOf (u : Nat) : Nat := if u < 0 then u else u + 1
private def a0_idxOf (j : Nat) : Nat := if j < 0 then j else j - 1
private theorem a0_rep : ∀ j < 16, sums H a0_coef j 15 = a0_checks[j]! := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (sums H a0_coef u 15 = a0_checks[u]!)) 16 j (by decide) hj)
private theorem a0_idx : ∀ j < 16, j ≠ 0 → a0_idxOf j < 15 ∧ a0_siteOf (a0_idxOf j) = j := by
  intro j hj hne; exact of_decide_eq_true (all_range (fun u => decide (u ≠ 0 → a0_idxOf u < 15 ∧ a0_siteOf (a0_idxOf u) = u)) 16 j (by decide) hj) hne
private theorem a0_zero : ∀ u < 15, (a0_zmasks[u]! &&& usedBits a0_checks[a0_siteOf u]!) = 0 := by
  intro u hu; exact of_decide_eq_true (all_range (fun t => decide ((a0_zmasks[t]! &&& usedBits a0_checks[a0_siteOf t]!) = 0)) 15 u (by decide) hu)
private theorem a0_ax0 : a0_checks[0]!.1 = a0_axis0 ∧ (a0_axis0 &&& a0_checks[0]!.2) = 0 := by decide
private theorem a0_ax1 : a0_checks[0]!.2 = a0_axis1 ∧ (a0_axis1 &&& a0_checks[0]!.1) = 0 := by decide
private theorem a0_ax0_cov : cover a0_zmasks 15 4 a0_axis0 = true := by decide
private theorem a0_ax1_cov : cover a0_zmasks 15 4 a0_axis1 = true := by decide
private theorem a0_refute (e : List Atom) (hv : validSites 16 e) (hnd : siteNodup e) (hn : normal H 15 e) (hLen : e.length < 6) (hMem : ∃ v, ⟨0, v⟩ ∈ e) : False :=
  pure_anchor_refute H 15 16 6 0 a0_coef a0_checks a0_axis0 a0_axis1 a0_siteOf a0_idxOf a0_zmasks a0_rep a0_idx a0_zero a0_ax0 a0_ax1 a0_ax0_cov a0_ax1_cov e hv hnd hn hLen hMem

-- Anchor p=8 (M=99, M0=53, M1=46)
private def a8_axis0 : Nat := 0x1fffffffffffff
private def a8_axis1 : Nat := 0x7ffffffffffe0000000000000
private def a8_coefArr : Array Nat := #[0x8833481e090050000023630, 0x85b1839c124f0008049d0179, 0x328106aec2c198a5690010000, 0x6960810c8284698526a3c1a48, 0x444a2714223b00002503471, 0x4015956101714040a000f8916, 0x5885564400a25c3a40212c801, 0x1fffffffffffff, 0x66001880c448006800bbc028f, 0x4450285121800d0c0b8a5a078, 0x3c1903c429084206838c42a0a, 0x7008221049181c423d5223004, 0x1b804190a1104d01447625e29, 0x384335008090a046040884401, 0xb6cc048d00313291490540]
private def a8_coef (i : Nat) : Nat := a8_coefArr.getD i 0
private def a8_checks : Array Packed := #[(0x66f2c84661064810c94c0009, 0x212560940a002529d00186898), (0x8833481e090050000023630, 0xc40024d12080008d64000100), (0x85b1839c124f0008049d0179, 0xd4a0838002d40208106631a0), (0x328106aec2c198a5690010000, 0x200004be02012860c80214032), (0x6960810c8284698526a3c1a48, 0x2308008c6558a85920389268), (0x444a2714223b00002503471, 0x10400223462958c50051901c), (0x4015956101714040a000f8916, 0x4497c12104301043ea0070110), (0x5885564400a25c3a40212c801, 0xa05260100aa00a0443924300), (0x1fffffffffffff, 0x7ffffffffffe0000000000000), (0x66001880c448006800bbc028f, 0x5b029092504a871100c300003), (0x4450285121800d0c0b8a5a078, 0x250c8b0808200080b88144ac), (0x3c1903c429084206838c42a0a, 0x42b0300272bc896020620680), (0x7008221049181c423d5223004, 0x103c2b18114136542a1221800), (0x1b804190a1104d01447625e29, 0x138064a59a340c0120af08a2d), (0x384335008090a046040884401, 0x201a150282b474d702e0004c2), (0xb6cc048d00313291490540, 0x120fe6201dc010d01101d4c0)]
private def a8_zmasks : Array Nat := #[0x5890936b91ef9a56236a39766, 0x7337ccb2e1f6ffa729bfdc8cf, 0x72a4e7c63ed20fdf7eb00ce06, 0x4d7ef9413d3e471a16fdebfcd, 0x148f7ef3392a147a495c36597, 0x7ebbb5d8cb9d4073afdae4b82, 0x3b682a9efa8eafbc15ff076e9, 0x257a89baff55a345bbc6d34fe, 0xfd676d2bb57886ff043fd70, 0x39af170e5e7df2f3f475a1b03, 0x43c4fc3bd0d435697c719d175, 0xfc3d4e7a6a6c1a9c0addc7fb, 0x647f9a4a44cbb2fe9b00d21d2, 0x47a4cafd7d4b0b28f9177bb3c, 0x7ed4011db623fce0d6eb62a3f]
private def a8_siteOf (u : Nat) : Nat := if u < 8 then u else u + 1
private def a8_idxOf (j : Nat) : Nat := if j < 8 then j else j - 1
private theorem a8_rep : ∀ j < 16, sums H a8_coef j 15 = a8_checks[j]! := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (sums H a8_coef u 15 = a8_checks[u]!)) 16 j (by decide) hj)
private theorem a8_idx : ∀ j < 16, j ≠ 8 → a8_idxOf j < 15 ∧ a8_siteOf (a8_idxOf j) = j := by
  intro j hj hne; exact of_decide_eq_true (all_range (fun u => decide (u ≠ 8 → a8_idxOf u < 15 ∧ a8_siteOf (a8_idxOf u) = u)) 16 j (by decide) hj) hne
private theorem a8_zero : ∀ u < 15, (a8_zmasks[u]! &&& usedBits a8_checks[a8_siteOf u]!) = 0 := by
  intro u hu; exact of_decide_eq_true (all_range (fun t => decide ((a8_zmasks[t]! &&& usedBits a8_checks[a8_siteOf t]!) = 0)) 15 u (by decide) hu)
private theorem a8_ax0 : a8_checks[8]!.1 = a8_axis0 ∧ (a8_axis0 &&& a8_checks[8]!.2) = 0 := by decide
private theorem a8_ax1 : a8_checks[8]!.2 = a8_axis1 ∧ (a8_axis1 &&& a8_checks[8]!.1) = 0 := by decide
private theorem a8_ax0_cov : cover a8_zmasks 15 4 a8_axis0 = true := by decide
private theorem a8_ax1_cov : cover a8_zmasks 15 4 a8_axis1 = true := by decide
private theorem a8_refute (e : List Atom) (hv : validSites 16 e) (hnd : siteNodup e) (hn : normal H 15 e) (hLen : e.length < 6) (hMem : ∃ v, ⟨8, v⟩ ∈ e) : False :=
  pure_anchor_refute H 15 16 6 8 a8_coef a8_checks a8_axis0 a8_axis1 a8_siteOf a8_idxOf a8_zmasks a8_rep a8_idx a8_zero a8_ax0 a8_ax1 a8_ax0_cov a8_ax1_cov e hv hnd hn hLen hMem

private theorem shifts_to_anchor : ∀ j < 16, iterPerm perm (stepsToAnchor j) j = 0 ∨ iterPerm perm (stepsToAnchor j) j = 8 := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (iterPerm perm (stepsToAnchor u) u = 0 ∨ iterPerm perm (stepsToAnchor u) u = 8)) 16 j (by decide) hj)

theorem lower_bound (e : List Atom) (hv : validSites 16 e) (hnd : siteNodup e)
    (hn : normal H 15 e) (hne : e ≠ []) (hLen : e.length < 6) : False := by
  cases e with
  | nil => exact absurd rfl hne
  | cons u t =>
    let st := stepsToAnchor u.site
    obtain ⟨hv', hnd', hn', hlen', hmem'⟩ := iterError_props H 15 16 perm Aaut perm_range perm_inj aut_eq st (u :: t) hv hnd hn
    have hU := hmem' u List.mem_cons_self
    have hAnc := shifts_to_anchor u.site (hv u List.mem_cons_self).1
    rcases hAnc with h0 | h1
    · rw [h0] at hU
      exact a0_refute _ hv' hnd' hn' (by omega) ⟨u.value, hU⟩
    · rw [h1] at hU
      exact a8_refute _ hv' hnd' hn' (by omega) ⟨u.value, hU⟩

/-- Certified TR #14 Code-Table Improvement Theorem: [[16, 3, 6; 2]]_2 --/
theorem record_ea_q2_n16_k3_c2_d6 :
    checkFullRank H Rinv 15 16 = true ∧
    checkGramCanon H PH Pmat Pinv 15 16 2 = true ∧
    (witness.length = 6 ∧ siteNodup witness ∧ validSites 16 witness ∧ normal H 15 witness ∧ ¬ ∃ c, ∀ j, encode H c 15 j = rowOfAtoms witness j) ∧
    (∀ e, validSites 16 e → siteNodup e → normal H 15 e → e ≠ [] → e.length < 6 → False) :=
  ⟨rank_ok, gram_ok, ⟨witness_len, witness_nodup, witness_valid, witness_normal, witness_nontrivial⟩, lower_bound⟩

end TR14.Rec_ea_q2_n16_k3_c2_d6
