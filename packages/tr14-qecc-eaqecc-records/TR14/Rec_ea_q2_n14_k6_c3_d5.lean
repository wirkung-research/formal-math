/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import TR14.GF2
namespace TR14.Rec_ea_q2_n14_k6_c3_d5
open TR14 TR14.GF2
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def HArr : Array (Array Pair) :=
#[
  #[(true, true), (true, false), (false, false), (true, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true)],
  #[(false, true), (true, true), (true, false), (false, false), (true, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false)],
  #[(true, false), (true, true), (true, true), (false, true), (false, false), (true, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false)],
  #[(true, false), (false, false), (true, true), (false, false), (false, true), (false, true), (true, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false)],
  #[(true, false), (true, true), (true, false), (false, false), (false, true), (false, true), (false, false), (true, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true)],
  #[(true, true), (false, false), (true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, false)],
  #[(true, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (true, false), (false, false), (false, true), (false, true), (false, false)],
  #[(false, true), (true, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (true, false), (false, false), (false, true), (false, true)],
  #[(false, true), (false, true), (true, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (true, false), (false, false), (false, true)],
  #[(true, false), (true, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (true, false), (false, true)],
  #[(false, true), (true, false), (true, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (true, false)]
]
def H : Matrix := fun i j => (HArr[i]!.getD j pzero)

private def PHArr : Array (Array Pair) :=
#[
  #[(true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true)],
  #[(false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (true, true), (true, true), (false, true), (true, false), (false, false), (false, true), (false, false)],
  #[(false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (true, true), (true, true), (false, true), (true, false), (false, false), (false, true)],
  #[(false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (true, false), (true, true), (true, false), (false, true), (false, true), (true, true), (false, false)],
  #[(false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (true, true), (false, true), (true, false), (false, false), (false, true), (false, false), (true, true)],
  #[(true, true), (true, false), (false, false), (true, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true)],
  #[(true, true), (false, false), (true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, false)],
  #[(false, true), (true, true), (true, false), (false, false), (true, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false)],
  #[(true, false), (true, true), (true, false), (false, false), (false, true), (false, true), (false, false), (true, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true)],
  #[(true, false), (true, true), (true, true), (false, true), (false, false), (true, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false)],
  #[(true, true), (false, true), (true, true), (false, true), (true, true), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, true)]
]
def PH : Matrix := fun i j => (PHArr[i]!.getD j pzero)

private def PmatArr : Array (Array Bool) := #[
  #[true, true, true, true, false, false, false, false, false, false, false],
  #[false, false, false, false, true, true, false, true, false, false, false],
  #[false, false, false, false, false, true, true, false, true, false, false],
  #[false, false, false, false, true, true, true, false, false, true, false],
  #[false, false, false, false, true, false, true, false, false, false, true],
  #[true, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, true, false, false, false, false, false],
  #[false, true, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, true, false, false, false, false, false, false],
  #[false, false, true, false, false, false, false, false, false, false, false],
  #[false, true, false, false, true, true, true, false, false, false, false]
]
private def Pmat (i j : Nat) : Bool := (PmatArr[i]!.getD j false)

private def PinvArr : Array (Array Bool) := #[
  #[false, false, false, false, false, true, false, false, false, false, false],
  #[false, false, false, false, false, false, false, true, false, false, false],
  #[false, false, false, false, false, false, false, false, false, true, false],
  #[true, false, false, false, false, true, false, true, false, true, false],
  #[false, false, false, false, false, false, false, false, true, false, false],
  #[false, false, false, false, false, false, true, false, false, false, false],
  #[false, false, false, false, false, false, true, true, true, false, true],
  #[false, true, false, false, false, false, true, false, true, false, false],
  #[false, false, true, false, false, false, false, true, true, false, true],
  #[false, false, false, true, false, false, false, true, false, false, true],
  #[false, false, false, false, true, false, true, true, false, false, true]
]
private def Pinv (i j : Nat) : Bool := (PinvArr[i]!.getD j false)

private def RinvArr : Array (Array Pair) :=
#[
  #[(true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false)],
  #[(true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false)],
  #[(true, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false)],
  #[(false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false)],
  #[(true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false)]
]
def Rinv : Matrix := fun i j => (RinvArr[i]!.getD j pzero)

private def AautArr : Array (Array Bool) := #[
  #[false, false, false, true, false, false, false, false, false, false, false],
  #[true, false, false, false, false, false, false, false, false, false, false],
  #[false, true, false, true, false, false, false, false, false, false, false],
  #[false, false, true, true, false, false, false, false, false, false, false],
  #[false, false, false, true, false, false, false, false, false, false, true],
  #[false, false, false, true, true, false, false, false, false, false, false],
  #[false, false, false, true, false, true, false, false, false, false, false],
  #[false, false, false, false, false, false, true, false, false, false, false],
  #[false, false, false, false, false, false, false, true, false, false, false],
  #[false, false, false, true, false, false, false, false, true, false, false],
  #[false, false, false, false, false, false, false, false, false, true, false]
]
private def Aaut (i j : Nat) : Bool := (AautArr[i]!.getD j false)

def witness : List Atom := [⟨0, (true, false)⟩, ⟨2, (false, true)⟩, ⟨3, (true, false)⟩, ⟨9, (true, true)⟩, ⟨11, (false, true)⟩]
def dualWitness : List Atom := [⟨2, (true, false)⟩, ⟨4, (true, false)⟩, ⟨5, (true, false)⟩, ⟨6, (true, false)⟩, ⟨7, (true, false)⟩, ⟨9, (true, false)⟩, ⟨10, (true, false)⟩, ⟨11, (true, false)⟩]

theorem rank_ok : checkFullRank H Rinv 11 14 = true := by decide
private theorem pinv_ok : isIdent (matMulBool Pmat Pinv 11) 11 = true := by decide
private theorem ph_ok : (List.range 11).all (fun i => (List.range 14).all (fun j => PH i j == matMulH Pmat H 11 i j)) = true := by decide
private theorem gcanon_ok : (List.range 11).all (fun i => (List.range 11).all (fun j => rowBracket (PH i) (PH j) 14 == canonGram 5 i j)) = true := by decide
theorem gram_ok : checkGramCanon H PH Pmat Pinv 11 14 3 = true := by
  simp only [checkGramCanon, pinv_ok, ph_ok, gcanon_ok, Bool.true_and]
theorem witness_len : witness.length = 5 := by decide
theorem witness_nodup : siteNodup witness := by unfold siteNodup; decide
theorem witness_valid : validSites 14 witness := by
  intro a ha; simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide
theorem witness_normal : normal H 11 witness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) witness = false)) 11 i (by decide) hi)
theorem dual_normal : normal H 11 dualWitness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) dualWitness = false)) 11 i (by decide) hi)
theorem witness_nontrivial : ¬ ∃ c, ∀ j, encode H c 11 j = rowOfAtoms witness j :=
  witness_not_in_span H 11 witness dualWitness dual_normal (by decide)

def perm (j : Nat) : Nat := if j < 7 then (j + 1) % 7 else 7 + (j - 7 + 1) % 7
def stepsToAnchor (j : Nat) : Nat := if j < 7 then (7 - j) % 7 else (7 - (j - 7)) % 7
private theorem perm_range : ∀ j < 14, perm j < 14 := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (perm u < 14)) 14 j (by decide) hj)
private theorem perm_inj : ∀ a < 14, ∀ b < 14, perm a = perm b → a = b := by
  intro a ha b hb h; exact of_decide_eq_true (all_range (fun u => (List.range 14).all (fun v => decide (perm u = perm v → u = v))) 14 a (by decide) ha |> fun h1 => all_range (fun v => decide (perm a = perm v → a = v)) 14 b h1 hb) h
private theorem aut_r0 : (List.range 14).all (fun v => decide (H 0 (perm v) = encode H (Aaut 0) 11 v)) = true := by decide
private theorem aut_r1 : (List.range 14).all (fun v => decide (H 1 (perm v) = encode H (Aaut 1) 11 v)) = true := by decide
private theorem aut_r2 : (List.range 14).all (fun v => decide (H 2 (perm v) = encode H (Aaut 2) 11 v)) = true := by decide
private theorem aut_r3 : (List.range 14).all (fun v => decide (H 3 (perm v) = encode H (Aaut 3) 11 v)) = true := by decide
private theorem aut_r4 : (List.range 14).all (fun v => decide (H 4 (perm v) = encode H (Aaut 4) 11 v)) = true := by decide
private theorem aut_r5 : (List.range 14).all (fun v => decide (H 5 (perm v) = encode H (Aaut 5) 11 v)) = true := by decide
private theorem aut_r6 : (List.range 14).all (fun v => decide (H 6 (perm v) = encode H (Aaut 6) 11 v)) = true := by decide
private theorem aut_r7 : (List.range 14).all (fun v => decide (H 7 (perm v) = encode H (Aaut 7) 11 v)) = true := by decide
private theorem aut_r8 : (List.range 14).all (fun v => decide (H 8 (perm v) = encode H (Aaut 8) 11 v)) = true := by decide
private theorem aut_r9 : (List.range 14).all (fun v => decide (H 9 (perm v) = encode H (Aaut 9) 11 v)) = true := by decide
private theorem aut_r10 : (List.range 14).all (fun v => decide (H 10 (perm v) = encode H (Aaut 10) 11 v)) = true := by decide
private theorem aut_eq : ∀ i < 11, ∀ j < 14, H i (perm j) = encode H (Aaut i) 11 j := by
  intro i hi j hj
  have hrow : (List.range 14).all (fun v => decide (H i (perm v) = encode H (Aaut i) 11 v)) = true := by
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
    | k_rem + 11, h => omega
  exact of_decide_eq_true (all_range (fun v => decide (H i (perm v) = encode H (Aaut i) 11 v)) 14 j hrow hj)

-- Anchor p=0 (M=72, M0=37, M1=35)
private def a0_axis0 : Nat := 0x1fffffffff
private def a0_axis1 : Nat := 0xffffffffe000000000
private def a0_coefArr : Array Nat := #[0x6ac010985f9cacf941, 0x105780832a201cd91, 0xf22215939860818539, 0x1448869883d0731600, 0xa412a6524164060336, 0x10e42087d881c13196, 0x302d85446116ce85a2, 0xae6d4c30100ac6cc0a, 0x416629923920440e4, 0x8718002a320a82285, 0x1e881c050731600c0a]
private def a0_coef (i : Nat) : Nat := a0_coefArr.getD i 0
private def a0_checks : Array Packed := #[(0x1fffffffff, 0xffffffffe000000000), (0x85610b66002124505a, 0xc512e0261a08226057), (0x4907134a94545020e6, 0x4a0c012254b83900ce), (0x6ac010985f9cacf941, 0x92985b103bde880100), (0x105780832a201cd91, 0x89035d843220127f80), (0xf22215939860818539, 0x522365214825198b50), (0x1448869883d0731600, 0x100cc7180119b802a), (0xa412a6524164060336, 0x30ea6116da00c926c), (0x10e42087d881c13196, 0x70e4aa821c03812d22), (0x302d85446116ce85a2, 0x105b50780d0e12e4a0), (0xae6d4c30100ac6cc0a, 0x80cd6108c49ef20819), (0x416629923920440e4, 0x3b462970a9c450ae1), (0x8718002a320a82285, 0xcdd9a4a2c1eb3c25a0), (0x1e881c050731600c0a, 0x6cd818618e40c0541c)]
private def a0_zmasks : Array Nat := #[0x3a8c1499e5d6d98fa0, 0xb4f0ec952b0386df11, 0x527a46780215306be, 0x76f88273cd5dec006e, 0xddc8a4c279a667086, 0xeab731067c2e0469d5, 0x58e159ac921bf16c81, 0x8f1b5578237c3ec249, 0xcf802a8392e1211a5d, 0x511292c72b610933e4, 0xf8499d60d461bab51a, 0x32065b5d1c1443d85a, 0x8127e39a708e1fa3e1]
private def a0_siteOf (u : Nat) : Nat := if u < 0 then u else u + 1
private def a0_idxOf (j : Nat) : Nat := if j < 0 then j else j - 1
private theorem a0_rep : ∀ j < 14, sums H a0_coef j 11 = a0_checks[j]! := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (sums H a0_coef u 11 = a0_checks[u]!)) 14 j (by decide) hj)
private theorem a0_idx : ∀ j < 14, j ≠ 0 → a0_idxOf j < 13 ∧ a0_siteOf (a0_idxOf j) = j := by
  intro j hj hne; exact of_decide_eq_true (all_range (fun u => decide (u ≠ 0 → a0_idxOf u < 13 ∧ a0_siteOf (a0_idxOf u) = u)) 14 j (by decide) hj) hne
private theorem a0_zero : ∀ u < 13, (a0_zmasks[u]! &&& usedBits a0_checks[a0_siteOf u]!) = 0 := by
  intro u hu; exact of_decide_eq_true (all_range (fun t => decide ((a0_zmasks[t]! &&& usedBits a0_checks[a0_siteOf t]!) = 0)) 13 u (by decide) hu)
private theorem a0_ax0 : a0_checks[0]!.1 = a0_axis0 ∧ (a0_axis0 &&& a0_checks[0]!.2) = 0 := by decide
private theorem a0_ax1 : a0_checks[0]!.2 = a0_axis1 ∧ (a0_axis1 &&& a0_checks[0]!.1) = 0 := by decide
private theorem a0_ax0_cov : cover a0_zmasks 13 3 a0_axis0 = true := by decide
private theorem a0_ax1_cov : cover a0_zmasks 13 3 a0_axis1 = true := by decide
private theorem a0_refute (e : List Atom) (hv : validSites 14 e) (hnd : siteNodup e) (hn : normal H 11 e) (hLen : e.length < 5) (hMem : ∃ v, ⟨0, v⟩ ∈ e) : False :=
  pure_anchor_refute H 11 14 5 0 a0_coef a0_checks a0_axis0 a0_axis1 a0_siteOf a0_idxOf a0_zmasks a0_rep a0_idx a0_zero a0_ax0 a0_ax1 a0_ax0_cov a0_ax1_cov e hv hnd hn hLen hMem

-- Anchor p=7 (M=67, M0=37, M1=30)
private def a7_axis0 : Nat := 0x1fffffffff
private def a7_axis1 : Nat := 0x7ffffffe000000000
private def a7_coefArr : Array Nat := #[0x408184e506801f15b, 0x5472140b9106e14a1, 0x2ad801810c02430d4, 0x501c6853010b4f8d, 0x1fffffffff, 0x42c08158c0c017098, 0x112c600cb06247447, 0x54239c82a3c140d8, 0x426a402902d190635, 0x8242a8457456c024, 0x2303000004520a228]
private def a7_coef (i : Nat) : Nat := a7_coefArr.getD i 0
private def a7_checks : Array Packed := #[(0x34908830e28a2b506, 0x2334085bcb9b205e0), (0x104e82221d5030805, 0x208a26e2ad31f2904), (0x5802127f94a864082, 0x1161539872802b20), (0x408184e506801f15b, 0x49f04415ccc1d150a), (0x5472140b9106e14a1, 0x487b9807b9ce810b0), (0x2ad801810c02430d4, 0x7ac931210026617ba), (0x501c6853010b4f8d, 0x46096483600caca05), (0x1fffffffff, 0x7ffffffe000000000), (0x42c08158c0c017098, 0x10d34b0810889d960), (0x112c600cb06247447, 0x61807e1421414221a), (0x54239c82a3c140d8, 0x2516294c6f0614813), (0x426a402902d190635, 0x4ec4703a108b18c26), (0x8242a8457456c024, 0x2d050b920875ad000), (0x2303000004520a228, 0xf8dd78186d70886d)]
private def a7_zmasks : Array Nat := #[0x484b77841464d4a19, 0x4f31591d428e0d6fa, 0x26e9e88068579945d, 0x360e3b0a313e20aa4, 0x238463f046311eb4e, 0x526ce5ef3d99c801, 0x38f619788fe343072, 0x2d2c34a72f3760607, 0xe5381e34e9cb89a0, 0x5aa9c63390c1eb724, 0x31118fc4ed24671c8, 0x52dad469a08a12fdb, 0x5070287e7928f5592]
private def a7_siteOf (u : Nat) : Nat := if u < 7 then u else u + 1
private def a7_idxOf (j : Nat) : Nat := if j < 7 then j else j - 1
private theorem a7_rep : ∀ j < 14, sums H a7_coef j 11 = a7_checks[j]! := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (sums H a7_coef u 11 = a7_checks[u]!)) 14 j (by decide) hj)
private theorem a7_idx : ∀ j < 14, j ≠ 7 → a7_idxOf j < 13 ∧ a7_siteOf (a7_idxOf j) = j := by
  intro j hj hne; exact of_decide_eq_true (all_range (fun u => decide (u ≠ 7 → a7_idxOf u < 13 ∧ a7_siteOf (a7_idxOf u) = u)) 14 j (by decide) hj) hne
private theorem a7_zero : ∀ u < 13, (a7_zmasks[u]! &&& usedBits a7_checks[a7_siteOf u]!) = 0 := by
  intro u hu; exact of_decide_eq_true (all_range (fun t => decide ((a7_zmasks[t]! &&& usedBits a7_checks[a7_siteOf t]!) = 0)) 13 u (by decide) hu)
private theorem a7_ax0 : a7_checks[7]!.1 = a7_axis0 ∧ (a7_axis0 &&& a7_checks[7]!.2) = 0 := by decide
private theorem a7_ax1 : a7_checks[7]!.2 = a7_axis1 ∧ (a7_axis1 &&& a7_checks[7]!.1) = 0 := by decide
private theorem a7_ax0_cov : cover a7_zmasks 13 3 a7_axis0 = true := by decide
private theorem a7_ax1_cov : cover a7_zmasks 13 3 a7_axis1 = true := by decide
private theorem a7_refute (e : List Atom) (hv : validSites 14 e) (hnd : siteNodup e) (hn : normal H 11 e) (hLen : e.length < 5) (hMem : ∃ v, ⟨7, v⟩ ∈ e) : False :=
  pure_anchor_refute H 11 14 5 7 a7_coef a7_checks a7_axis0 a7_axis1 a7_siteOf a7_idxOf a7_zmasks a7_rep a7_idx a7_zero a7_ax0 a7_ax1 a7_ax0_cov a7_ax1_cov e hv hnd hn hLen hMem

private theorem shifts_to_anchor : ∀ j < 14, iterPerm perm (stepsToAnchor j) j = 0 ∨ iterPerm perm (stepsToAnchor j) j = 7 := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (iterPerm perm (stepsToAnchor u) u = 0 ∨ iterPerm perm (stepsToAnchor u) u = 7)) 14 j (by decide) hj)

theorem lower_bound (e : List Atom) (hv : validSites 14 e) (hnd : siteNodup e)
    (hn : normal H 11 e) (hne : e ≠ []) (hLen : e.length < 5) : False := by
  cases e with
  | nil => exact absurd rfl hne
  | cons u t =>
    let st := stepsToAnchor u.site
    obtain ⟨hv', hnd', hn', hlen', hmem'⟩ := iterError_props H 11 14 perm Aaut perm_range perm_inj aut_eq st (u :: t) hv hnd hn
    have hU := hmem' u List.mem_cons_self
    have hAnc := shifts_to_anchor u.site (hv u List.mem_cons_self).1
    rcases hAnc with h0 | h1
    · rw [h0] at hU
      exact a0_refute _ hv' hnd' hn' (by omega) ⟨u.value, hU⟩
    · rw [h1] at hU
      exact a7_refute _ hv' hnd' hn' (by omega) ⟨u.value, hU⟩

/-- Certified TR #14 Code-Table Improvement Theorem: [[14, 6, 5; 3]]_2 --/
theorem record_ea_q2_n14_k6_c3_d5 :
    checkFullRank H Rinv 11 14 = true ∧
    checkGramCanon H PH Pmat Pinv 11 14 3 = true ∧
    (witness.length = 5 ∧ siteNodup witness ∧ validSites 14 witness ∧ normal H 11 witness ∧ ¬ ∃ c, ∀ j, encode H c 11 j = rowOfAtoms witness j) ∧
    (∀ e, validSites 14 e → siteNodup e → normal H 11 e → e ≠ [] → e.length < 5 → False) :=
  ⟨rank_ok, gram_ok, ⟨witness_len, witness_nodup, witness_valid, witness_normal, witness_nontrivial⟩, lower_bound⟩

end TR14.Rec_ea_q2_n14_k6_c3_d5
