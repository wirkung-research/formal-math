/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import TR14.GF2
namespace TR14.Rec_ea_q2_n14_k3_c3_d6
open TR14 TR14.GF2
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def HArr : Array (Array Pair) :=
#[
  #[(true, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false)],
  #[(false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false)],
  #[(false, false), (false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true)],
  #[(false, true), (false, false), (false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, true), (false, true), (false, false), (false, true), (true, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, true), (false, true), (false, false), (false, true), (true, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false)],
  #[(false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (true, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false)],
  #[(false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (true, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false)],
  #[(false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (true, false), (false, false), (false, true), (false, true), (false, true), (false, true)],
  #[(false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (true, false), (false, false), (false, true), (false, true), (false, true)],
  #[(false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (true, false), (false, false), (false, true), (false, true)],
  #[(false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (true, false), (false, false), (false, true)],
  #[(false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (true, false), (false, false)],
  #[(false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (true, false)]
]
def H : Matrix := fun i j => (HArr[i]!.getD j pzero)

private def PHArr : Array (Array Pair) :=
#[
  #[(true, true), (false, false), (true, true), (true, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true)],
  #[(true, false), (true, true), (true, true), (false, true), (true, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true)],
  #[(true, true), (true, false), (false, false), (false, true), (false, true), (true, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false)],
  #[(false, false), (true, true), (true, false), (false, false), (false, true), (false, true), (true, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true)],
  #[(false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (true, true), (true, true), (false, true), (true, false), (false, false), (false, true), (false, false)],
  #[(false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (true, true), (true, true), (false, true), (true, false), (false, false), (false, true)],
  #[(false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (true, false), (true, true), (true, false), (false, true), (false, true), (true, true), (false, false)],
  #[(false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (true, true), (false, true), (true, false), (false, false), (false, true), (false, false), (true, true)],
  #[(true, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false)],
  #[(false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (true, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false)],
  #[(false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false)],
  #[(false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (true, false), (false, false), (false, true), (false, true), (false, true), (false, true)],
  #[(false, false), (false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true)],
  #[(false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (true, true), (false, false), (true, true), (false, true), (false, false), (false, false), (false, true)]
]
def PH : Matrix := fun i j => (PHArr[i]!.getD j pzero)

private def PmatArr : Array (Array Bool) := #[
  #[true, false, true, true, false, false, false, false, false, false, false, false, false, false],
  #[true, true, true, false, true, false, false, false, false, false, false, false, false, false],
  #[true, true, false, false, false, true, false, false, false, false, false, false, false, false],
  #[false, true, true, false, false, false, true, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, true, true, false, true, false, false, false],
  #[false, false, false, false, false, false, false, false, true, true, false, true, false, false],
  #[false, false, false, false, false, false, false, true, true, true, false, false, true, false],
  #[false, false, false, false, false, false, false, true, false, true, false, false, false, true],
  #[true, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, true, false, false, false, false, false, false],
  #[false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  #[false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, true, false, true, false, false, false, false]
]
private def Pmat (i j : Nat) : Bool := (PmatArr[i]!.getD j false)

private def PinvArr : Array (Array Bool) := #[
  #[false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, true, false],
  #[true, false, false, false, false, false, false, false, true, false, false, false, true, false],
  #[false, true, false, false, false, false, false, false, true, false, true, false, true, false],
  #[false, false, true, false, false, false, false, false, true, false, true, false, false, false],
  #[false, false, false, true, false, false, false, false, false, false, true, false, true, false],
  #[false, false, false, false, false, false, false, false, false, true, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, false],
  #[false, false, false, false, false, false, false, false, false, true, false, false, false, true],
  #[false, false, false, false, true, false, false, false, false, true, false, true, false, false],
  #[false, false, false, false, false, true, false, false, false, true, false, true, false, true],
  #[false, false, false, false, false, false, true, false, false, false, false, true, false, true],
  #[false, false, false, false, false, false, false, true, false, false, false, false, false, true]
]
private def Pinv (i j : Nat) : Bool := (PinvArr[i]!.getD j false)

private def RinvArr : Array (Array Pair) :=
#[
  #[(false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false)],
  #[(true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false)],
  #[(false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false)],
  #[(false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false)],
  #[(false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false)],
  #[(true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false)],
  #[(false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false)],
  #[(true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false)],
  #[(true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false)],
  #[(true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false)],
  #[(false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false)],
  #[(false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false)],
  #[(true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false)],
  #[(true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false)]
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

def witness : List Atom := [⟨0, (true, false)⟩, ⟨2, (true, false)⟩, ⟨5, (true, true)⟩, ⟨10, (true, true)⟩, ⟨12, (true, true)⟩, ⟨13, (true, true)⟩]
def dualWitness : List Atom := [⟨0, (true, false)⟩, ⟨1, (false, true)⟩, ⟨3, (true, false)⟩, ⟨7, (true, false)⟩, ⟨11, (true, false)⟩, ⟨13, (true, false)⟩]

theorem rank_ok : checkFullRank H Rinv 14 14 = true := by decide
private theorem pinv_ok : isIdent (matMulBool Pmat Pinv 14) 14 = true := by decide
private theorem ph_ok : (List.range 14).all (fun i => (List.range 14).all (fun j => PH i j == matMulH Pmat H 14 i j)) = true := by decide
private theorem gcanon_ok : (List.range 14).all (fun i => (List.range 14).all (fun j => rowBracket (PH i) (PH j) 14 == canonGram 8 i j)) = true := by decide
theorem gram_ok : checkGramCanon H PH Pmat Pinv 14 14 3 = true := by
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

-- Anchor p=0 (M=89, M0=42, M1=47)
private def a0_axis0 : Nat := 0x3ffffffffff
private def a0_axis1 : Nat := 0x1fffffffffffc0000000000
private def a0_coefArr : Array Nat := #[0x3ffffffffff, 0x2a980a6140205002014989, 0x160981144a8811060926082, 0x2483308b0c842080cca8c0, 0x10641520611c32085502c28, 0x11171813004a00019009351, 0xc801080026094912240070, 0x150c22091a98200020561b, 0x411820c205834911c2a44c, 0x36100c1a1c0835042e0208, 0x1cb8b10082020c11b79902, 0x10800c9701a100c81405544, 0x902766e08010003c056086, 0x2460ca119002a216302a0]
private def a0_coef (i : Nat) : Nat := a0_coefArr.getD i 0
private def a0_checks : Array Packed := #[(0x3ffffffffff, 0x1fffffffffffc0000000000), (0x2a980a6140205002014989, 0x22089ac02070868208480e), (0x160981144a8811060926082, 0x795c1050e80500308245a2), (0x2483308b0c842080cca8c0, 0x20019003845aa004c84801), (0x10641520611c32085502c28, 0x205c02518f89c4318c18), (0x11171813004a00019009351, 0x40732508406040d8009782), (0xc801080026094912240070, 0x20248086a02d99322e0008), (0x150c22091a98200020561b, 0x1960c2201088e1528100608), (0x411820c205834911c2a44c, 0x8098403710c10a08c18248), (0x36100c1a1c0835042e0208, 0x9e1c00089d38068506f228), (0x1cb8b10082020c11b79902, 0xe74608aa0020a1ea09001), (0x10800c9701a100c81405544, 0x604202701a1089cb500d00), (0x902766e08010003c056086, 0x5424b5b0c13100067a20d4), (0x2460ca119002a216302a0, 0x32845ec29186ce5890a80)]
private def a0_zmasks : Array Nat := #[0x1d567651e9f8f297df6b670, 0x8623eeab177aef8f6d9a5d, 0x1db7c4f7473215f7b33173e, 0xf99ea1f9ae30563a8e53c7, 0xae8c5ac7bb1fbf26ff682c, 0x117da777959d226cdd1ff87, 0x68f3ddf6e561cad7cfa9e4, 0x13e679f08ea3cb4e63c59b3, 0x141e3f3e562c7c87ad10dd7, 0x1e1030e755dfdf1e04866fc, 0x97bd348fe5ef7234afa2bb, 0x12bd8080f3eceffc1809f29, 0x1fc91b212c6e7911a14f55f]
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

-- Anchor p=7 (M=94, M0=41, M1=53)
private def a7_axis0 : Nat := 0x1ffffffffff
private def a7_axis1 : Nat := 0x3ffffffffffffe0000000000
private def a7_coefArr : Array Nat := #[0x2ba571008552a885601844, 0xd18105a4c002241438d5880, 0x33c54420c280833016102601, 0xa048884140b1c609014038, 0x169224662110005320300500, 0x314808800d80080df3c19800, 0x40c106300a852810400e62, 0x1ffffffffff, 0x42108c02af006010a58214, 0x220141c19e26533625430061, 0x295a402388791064a0084402, 0x380415133040c80087240453, 0xc00a38698a0c4940b6e0008, 0x4cf214020400010c766105]
private def a7_coef (i : Nat) : Nat := a7_coefArr.getD i 0
private def a7_checks : Array Packed := #[(0x2ba571008552a885601844, 0x1031bc500a0554510048a846), (0xd18105a4c002241438d5880, 0x528880b540301c277086100), (0x33c54420c280833016102601, 0x2ab56600060c410000048ae0), (0xa048884140b1c609014038, 0x2a1580c1c2801204101028), (0x169224662110005320300500, 0x4931224320100dc48800255), (0x314808800d80080df3c19800, 0x244d02100595e10181d90800), (0x40c106300a852810400e62, 0x2009020010483b045020050d), (0x1ffffffffff, 0x3ffffffffffffe0000000000), (0x42108c02af006010a58214, 0xb8020c4038d1ca20004245c), (0x220141c19e26533625430061, 0x5004c01a76405678c0202a1), (0x295a402388791064a0084402, 0xc4e8018a8014022f8021284), (0x380415133040c80087240453, 0x222406289e080000430f04cb), (0xc00a38698a0c4940b6e0008, 0x601013458f0608c299c6108), (0x4cf214020400010c766105, 0xd8405de630080204dae425)]
private def a7_zmasks : Array Nat := #[0x2fc4428ef57aa9067a9747b9, 0x32c767a4a3fcdc3c8872867f, 0x40a99df39733ccfe9eb511e, 0x3f55a2773e3d4e29f2eeafc7, 0x296cc999cceeff20974ff8aa, 0xab2f56ff26a16f20c2667ff, 0x1fb63cf9cfb540d3af9ff090, 0x343dcf33fc50e31def5a59a3, 0x18feb23e4099a88852bcfd1e, 0x12a13fc45786af9907f5a979, 0x5dbe8c441b737ff38d0fb24, 0x31fe5c49270f1b63d4019ef7, 0x3f230da219cbf7fcf3011ada]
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

/-- Certified TR #14 Code-Table Improvement Theorem: [[14, 3, 6; 3]]_2 --/
theorem record_ea_q2_n14_k3_c3_d6 :
    checkFullRank H Rinv 14 14 = true ∧
    checkGramCanon H PH Pmat Pinv 14 14 3 = true ∧
    (witness.length = 6 ∧ siteNodup witness ∧ validSites 14 witness ∧ normal H 14 witness ∧ ¬ ∃ c, ∀ j, encode H c 14 j = rowOfAtoms witness j) ∧
    (∀ e, validSites 14 e → siteNodup e → normal H 14 e → e ≠ [] → e.length < 6 → False) :=
  ⟨rank_ok, gram_ok, ⟨witness_len, witness_nodup, witness_valid, witness_normal, witness_nontrivial⟩, lower_bound⟩

end TR14.Rec_ea_q2_n14_k3_c3_d6
