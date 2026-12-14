/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import TR14.GF2
namespace TR14.Rec_q2_n24_k7_d6
open TR14 TR14.GF2
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def HArr : Array (Array Pair) :=
#[
  #[(true, true), (false, true), (true, false), (true, true), (true, true), (true, false), (false, true), (true, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false)],
  #[(false, false), (true, true), (false, true), (true, false), (true, true), (true, true), (true, false), (false, true), (true, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false)],
  #[(true, false), (false, true), (false, true), (true, false), (false, true), (false, true), (true, false), (false, true), (false, true), (true, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false)],
  #[(true, false), (true, true), (true, true), (true, false), (false, true), (true, true), (false, false), (false, true), (false, true), (false, false), (true, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true)],
  #[(false, true), (true, false), (true, true), (true, true), (true, false), (false, true), (true, true), (false, false), (false, true), (false, true), (false, false), (true, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (false, false), (true, false), (true, false), (true, true), (true, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (true, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true)],
  #[(false, true), (true, false), (false, false), (true, false), (true, false), (true, true), (true, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (true, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true)],
  #[(true, true), (false, false), (false, false), (true, true), (false, true), (false, false), (true, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, false), (true, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false)],
  #[(true, true), (true, false), (true, false), (true, true), (false, false), (true, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (true, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true)],
  #[(false, true), (true, true), (true, false), (true, false), (true, true), (false, false), (true, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (true, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false)],
  #[(true, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (true, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true)],
  #[(false, false), (true, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (true, false), (false, true), (false, true), (false, true), (false, false), (false, true)],
  #[(false, true), (false, false), (true, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (true, false), (false, true), (false, true), (false, true), (false, false)],
  #[(false, false), (false, true), (false, false), (true, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (true, false), (false, true), (false, true), (false, true)],
  #[(false, true), (false, false), (false, true), (false, false), (true, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (true, false), (false, true), (false, true)],
  #[(false, false), (false, true), (false, false), (false, true), (false, false), (true, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (true, false), (false, true)],
  #[(false, true), (false, false), (false, true), (false, false), (false, true), (false, false), (true, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (true, false)]
]
def H : Matrix := fun i j => (HArr[i]!.getD j pzero)

private def RinvArr : Array (Array Pair) :=
#[
  #[(false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)]
]
def Rinv : Matrix := fun i j => (RinvArr[i]!.getD j pzero)

private def AautArr : Array (Array Bool) := #[
  #[false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true],
  #[false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false],
  #[false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false]
]
private def Aaut (i j : Nat) : Bool := (AautArr[i]!.getD j false)

def witness : List Atom := [⟨0, (true, false)⟩, ⟨1, (true, false)⟩, ⟨3, (true, true)⟩, ⟨4, (false, true)⟩, ⟨11, (false, true)⟩, ⟨17, (true, true)⟩]
def dualWitness : List Atom := [⟨0, (true, false)⟩, ⟨3, (true, false)⟩, ⟨5, (true, false)⟩, ⟨7, (true, false)⟩, ⟨10, (true, false)⟩, ⟨11, (true, false)⟩, ⟨12, (true, false)⟩, ⟨14, (true, false)⟩, ⟨15, (true, false)⟩, ⟨17, (true, false)⟩]

theorem rank_ok : checkFullRank H Rinv 17 24 = true := by decide
theorem gram_ok : checkSelfOrth H 17 24 = true := by decide
theorem witness_len : witness.length = 6 := by decide
theorem witness_nodup : siteNodup witness := by unfold siteNodup; decide
theorem witness_valid : validSites 24 witness := by
  intro a ha; simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem witness_normal : normal H 17 witness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) witness = false)) 17 i (by decide) hi)
theorem dual_normal : normal H 17 dualWitness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) dualWitness = false)) 17 i (by decide) hi)
theorem witness_nontrivial : ¬ ∃ c, ∀ j, encode H c 17 j = rowOfAtoms witness j :=
  witness_not_in_span H 17 witness dualWitness dual_normal (by decide)

def perm (j : Nat) : Nat := if j < 12 then (j + 1) % 12 else 12 + (j - 12 + 1) % 12
def stepsToAnchor (j : Nat) : Nat := if j < 12 then (12 - j) % 12 else (12 - (j - 12)) % 12
private theorem perm_range : ∀ j < 24, perm j < 24 := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (perm u < 24)) 24 j (by decide) hj)
private theorem perm_inj : ∀ a < 24, ∀ b < 24, perm a = perm b → a = b := by
  intro a ha b hb h; exact of_decide_eq_true (all_range (fun u => (List.range 24).all (fun v => decide (perm u = perm v → u = v))) 24 a (by decide) ha |> fun h1 => all_range (fun v => decide (perm a = perm v → a = v)) 24 b h1 hb) h
private theorem aut_r0 : (List.range 24).all (fun v => decide (H 0 (perm v) = encode H (Aaut 0) 17 v)) = true := by decide
private theorem aut_r1 : (List.range 24).all (fun v => decide (H 1 (perm v) = encode H (Aaut 1) 17 v)) = true := by decide
private theorem aut_r2 : (List.range 24).all (fun v => decide (H 2 (perm v) = encode H (Aaut 2) 17 v)) = true := by decide
private theorem aut_r3 : (List.range 24).all (fun v => decide (H 3 (perm v) = encode H (Aaut 3) 17 v)) = true := by decide
private theorem aut_r4 : (List.range 24).all (fun v => decide (H 4 (perm v) = encode H (Aaut 4) 17 v)) = true := by decide
private theorem aut_r5 : (List.range 24).all (fun v => decide (H 5 (perm v) = encode H (Aaut 5) 17 v)) = true := by decide
private theorem aut_r6 : (List.range 24).all (fun v => decide (H 6 (perm v) = encode H (Aaut 6) 17 v)) = true := by decide
private theorem aut_r7 : (List.range 24).all (fun v => decide (H 7 (perm v) = encode H (Aaut 7) 17 v)) = true := by decide
private theorem aut_r8 : (List.range 24).all (fun v => decide (H 8 (perm v) = encode H (Aaut 8) 17 v)) = true := by decide
private theorem aut_r9 : (List.range 24).all (fun v => decide (H 9 (perm v) = encode H (Aaut 9) 17 v)) = true := by decide
private theorem aut_r10 : (List.range 24).all (fun v => decide (H 10 (perm v) = encode H (Aaut 10) 17 v)) = true := by decide
private theorem aut_r11 : (List.range 24).all (fun v => decide (H 11 (perm v) = encode H (Aaut 11) 17 v)) = true := by decide
private theorem aut_r12 : (List.range 24).all (fun v => decide (H 12 (perm v) = encode H (Aaut 12) 17 v)) = true := by decide
private theorem aut_r13 : (List.range 24).all (fun v => decide (H 13 (perm v) = encode H (Aaut 13) 17 v)) = true := by decide
private theorem aut_r14 : (List.range 24).all (fun v => decide (H 14 (perm v) = encode H (Aaut 14) 17 v)) = true := by decide
private theorem aut_r15 : (List.range 24).all (fun v => decide (H 15 (perm v) = encode H (Aaut 15) 17 v)) = true := by decide
private theorem aut_r16 : (List.range 24).all (fun v => decide (H 16 (perm v) = encode H (Aaut 16) 17 v)) = true := by decide
private theorem aut_eq : ∀ i < 17, ∀ j < 24, H i (perm j) = encode H (Aaut i) 17 j := by
  intro i hi j hj
  have hrow : (List.range 24).all (fun v => decide (H i (perm v) = encode H (Aaut i) 17 v)) = true := by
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
    | 16, _ => exact aut_r16
    | k_rem + 17, h => omega
  exact of_decide_eq_true (all_range (fun v => decide (H i (perm v) = encode H (Aaut i) 17 v)) 24 j hrow hj)

-- Anchor p=0 (M=224, M0=105, M1=119)
private def a0_axis0 : Nat := 0x1ffffffffffffffffffffffffff
private def a0_axis1 : Nat := 0xfffffffffffffffffffffffffffffe00000000000000000000000000
private def a0_coefArr : Array Nat := #[0xf0c12ee003e0c0d2840941a423993a405d00d056f408185441585008, 0x214b32c526405c4145004d14680474c104288f0005148402e0e0ad11, 0x6e6979d2842051a48013000280082b001151ef402340808c8059cb25, 0xcb9328261755845390104150850317234aa00b2a1ba501098309e68, 0xb0be0da1c083081806710049d82d080aa81022f8701036fd1c005a02, 0x805c516e419003a098a90c8318040290859810cd50815c8b10901a11, 0x40ac2d81560207303c004084288e8b48440c131402f79e48841455c, 0x72e0a83e0c0522e680125240b007296072a401845201253a8440e0a1, 0x622194e0e22091c00256d01920c500637425e4908d1edc06021e9010, 0x8610284029280084a063d269405c40910868c8005ed8c848f947331, 0x28c0800490079b527f6cb6923070a5e041d3582069392803000901a, 0xd926440ad0783cb8e144287e427100073871002a9c120bd860764e24, 0x83480400071e8042778085544426b15662004ca8c380009218984112, 0x51260280860a8b42348ed1a556801fb81592a24190e02c034caaa0a, 0x20210294f255042acb13ad10442968a3005c00aadc4220462e000180, 0x10006191c80e7bc5c08540ba0a84803418382600e545048f8364a004, 0x4326a83000a0000a962d21420b1001050b160901070221ea4b0c44]
private def a0_coef (i : Nat) : Nat := a0_coefArr.getD i 0
private def a0_checks : Array Packed := #[(0x1ffffffffffffffffffffffffff, 0xfffffffffffffffffffffffffffffe00000000000000000000000000), (0x2a201d50a21c011fd0a488010c406160400004418070c051016d8122, 0xae2954480209c60bd1d09821082c1135f53430008a40c60181ebd16b), (0x2592d2c9042a02a51c0021101b0674944281c6693e50722240ea2c40, 0xd1cb580888c380271c1002121d5414458889612b2c28d28410c23f80), (0x9a009710b05125230e09520010cb5a2c42450010d0a4282000000491, 0x9b1432047c304524060b601900849124d7c5041224c34a4208140481), (0xcd2282224114337add04944419100005e03a2078480d230684fd8ae7, 0x1126c203219451739102202098981004c00e42642c8d22140030b2bd), (0x2b4448603a0b0d00a1b2908d3300158000474c88285331a020230c28, 0x48a25b4023408250f1261a813200360a230b24422a41000002625825), (0x8154087c4914276000200b1014a042175e0018844080e0081567e6be, 0xd3b80c25137293000828821021e9ce534f0218cc8008e0081a2782c0), (0xf0c12ee003e0c0d2840941a423993a405d00d056f408185441585008, 0x3211118091eaccc815384089301b2280dae44944942014644dca1080), (0x214b32c526405c4145004d14680474c104288f0005148402e0e0ad11, 0x391a35d3544451894189418860142101958a6d92042004033c61a250), (0x6e6979d2842051a48013000280082b001151ef402340808c8059cb25, 0xac2942ce1120832941744402e00bcb205157e803390401594ecb43e4), (0xcb9328261755845390104150850317234aa00b2a1ba501098309e68, 0x123d22066a95004cab29044838803e6e01201c3951ea010c5038a42d), (0xb0be0da1c083081806710049d82d080aa81022f8701036fd1c005a02, 0xd54ed02582a2001922850009cb23318acce320d04ed261dc44001300), (0x805c516e419003a098a90c8318040290859810cd50815c8b10901a11, 0xa43960640649e99058610686b4564410096c12ec0041cb05a0542e38), (0x40ac2d81560207303c004084288e8b48440c131402f79e48841455c, 0x40846a111c53a00a3c04066f20000aa86916921483ecc341c4c421d), (0x72e0a83e0c0522e680125240b007296072a401845201253a8440e0a1, 0x3860189c0c130322001428e0f33736709904810040749ec384c1d4a4), (0x622194e0e22091c00256d01920c500637425e4908d1edc06021e9010, 0x6aa084c02a080580169de56a4c0420465f02c5118506482856139011), (0x8610284029280084a063d269405c40910868c8005ed8c848f947331, 0x4030020d2202800aa064b7c7be10000c60820bb0285935ce038ce908), (0x28c0800490079b527f6cb6923070a5e041d3582069392803000901a, 0x2fd28920f9001b24daae0aa305a6266c2c83030040a9231821029184), (0xd926440ad0783cb8e144287e427100073871002a9c120bd860764e24, 0x5184400b0039159dc13096a4e58101099a40806a8956d010aa4e6b42), (0x83480400071e8042778085544426b15662004ca8c380009218984112, 0x105680001aeec6eed8bee42401634ca00005d9e098989ad36054982), (0x51260280860a8b42348ed1a556801fb81592a24190e02c034caaa0a, 0x89f685f0868caf424404497c0a2424b98117a251b9000e0321c0400), (0x20210294f255042acb13ad10442968a3005c00aadc4220462e000180, 0x3e0162f49aa271710f898885fc788022d0708e6f16a240c0200210), (0x10006191c80e7bc5c08540ba0a84803418382600e545048f8364a004, 0x3000ca124f0c0583601540f1886506a814f837242575c70c43043462), (0x4326a83000a0000a962d21420b1001050b160901070221ea4b0c44, 0x4577af37ce678004e523f2008aa3800e4060cf886821628cb278485)]
private def a0_zmasks : Array Nat := #[0x51d6a2a75de238e02e0b67def3938e8a0acbcbbe758f39ae7e102e94, 0xa24253673147d58e3efdcede0a98b2a35761894c1870d59af15c03f, 0x64eb48eb038e9ad8f1f48de6ef3024d3283afbed0b18959df7ebfb6e, 0x22d93ddc9e6b8c8422f94b9b6667effa1fc19d839372dce97b024500, 0x9419a49fc4b470af0e496572ccffc875dcb09335d5acce5fdd9ca3d2, 0x2c03f382a489489ff7d774efca1631a8a0fde7333f771ff7e0981901, 0xd2ec01f6c1533256ac6be52cc64c53f201b26a90bd7e38bb225af77, 0xc6a4c82889bba236ba76b26397eb8a3e6a55106dfacb7bfc031e50ae, 0x119684216adf2c523e88bbfd1ff414dfaea810bcc4bb7e223124341a, 0xe142cd79940aa7b244d6fba2c72fc081ca55e3440e05aee327c74192, 0xa01225a3d5cf7e6d90affb624d0c675130cdd07812d8802a3ffa4fd, 0x5b828e91b826144f2716f17843a9b96f7203ed12af3e20704f2bc1c6, 0xfbf53906ea1ac58c5c3fbb910d771741792e16ceb7c0020b63b2b8a2, 0x851f4741f3e8dc197fe9851f0cc8c08f045b7e7bad8a40047b3e0b5a, 0x955e6b1f15d76a3fe9200a84933adf9880d81a6e72e123d1a9e06fee, 0xb78efd72dd6d7ff51599401841ea3bf28f79704fd2024231706304c6, 0xd02176df06ff844a00013414d858d181d360c87db9444c67cefd6e61, 0x2659bbf42f86c2421e8b4101180efef0458e7f9562a9242715819099, 0x7cb293fff8411391007410a9bbc94a219dffa24134767640c162b66d, 0xf2609780f797150bd8b712602a15bc0466a685dae461fd1fc92151f5, 0xdfc0fc090920598404e052673a02875cdd238f5100a95db911dffc6f, 0xcfff146c30f180381f6abf04751a7943e307c8db1a8a38703c9b4b99, 0xfba88104831907ffb129c0deb554c7fe1af0e1067878e9d61490733a]
private def a0_siteOf (u : Nat) : Nat := if u < 0 then u else u + 1
private def a0_idxOf (j : Nat) : Nat := if j < 0 then j else j - 1
private theorem a0_rep : ∀ j < 24, sums H a0_coef j 17 = a0_checks[j]! := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (sums H a0_coef u 17 = a0_checks[u]!)) 24 j (by decide) hj)
private theorem a0_idx : ∀ j < 24, j ≠ 0 → a0_idxOf j < 23 ∧ a0_siteOf (a0_idxOf j) = j := by
  intro j hj hne; exact of_decide_eq_true (all_range (fun u => decide (u ≠ 0 → a0_idxOf u < 23 ∧ a0_siteOf (a0_idxOf u) = u)) 24 j (by decide) hj) hne
private theorem a0_zero : ∀ u < 23, (a0_zmasks[u]! &&& usedBits a0_checks[a0_siteOf u]!) = 0 := by
  intro u hu; exact of_decide_eq_true (all_range (fun t => decide ((a0_zmasks[t]! &&& usedBits a0_checks[a0_siteOf t]!) = 0)) 23 u (by decide) hu)
private theorem a0_ax0 : a0_checks[0]!.1 = a0_axis0 ∧ (a0_axis0 &&& a0_checks[0]!.2) = 0 := by decide
private theorem a0_ax1 : a0_checks[0]!.2 = a0_axis1 ∧ (a0_axis1 &&& a0_checks[0]!.1) = 0 := by decide
private theorem a0_ax0_cov : cover a0_zmasks 23 4 a0_axis0 = true := by decide
private theorem a0_ax1_cov : cover a0_zmasks 23 4 a0_axis1 = true := by decide
private theorem a0_refute (e : List Atom) (hv : validSites 24 e) (hnd : siteNodup e) (hn : normal H 17 e) (hLen : e.length < 6) (hMem : ∃ v, ⟨0, v⟩ ∈ e) : False :=
  pure_anchor_refute H 17 24 6 0 a0_coef a0_checks a0_axis0 a0_axis1 a0_siteOf a0_idxOf a0_zmasks a0_rep a0_idx a0_zero a0_ax0 a0_ax1 a0_ax0_cov a0_ax1_cov e hv hnd hn hLen hMem

-- Anchor p=12 (M=195, M0=101, M1=94)
private def a12_axis0 : Nat := 0x1fffffffffffffffffffffffff
private def a12_axis1 : Nat := 0x7ffffffffffffffffffffffe0000000000000000000000000
private def a12_coefArr : Array Nat := #[0x5828969840be048ae07222e3bf408b031810038801c08568, 0x60110e1450101200c29310e00c629600cbc1e0146a03c9840, 0x158ca88b104cb0400a940103512485b3224501f176900620, 0x18e5e4dea1198b01161823401880f28800ac5430280893002, 0x89a6c15876c00d56c52059c7199204998b812130184dc401, 0x1fffffffffffffffffffffffff, 0x126d0d4010a02859f4041d0b92edd1544e210780843520510, 0x3312805332210904b9c518c9d657a280025e000fa28ad0701, 0xf082027a0044441431a874018a401c529400b036a0780b84, 0x2724e081001fadad17e5808a2a1051c114a0bac061a382b10, 0x19041020060b58990a29d63c0682e659034090e29c2c08260, 0xc2a43091a64d84a0c320c428352e2a7001d0050cd578a8c3, 0x5c18e00688b5a070a03221180e032a00330a8823c34b9ac48, 0x316e038ae19f3c2bab403600ac081007de003589161ac0041, 0x4100982447d8546803051004200009ab4f029b0233d84f8c0, 0x60040000c12623a9d69042440020435281604b6d02ce1014b, 0x8c5534e227c21b01c0030b24280023d12f7407992e1000]
private def a12_coef (i : Nat) : Nat := a12_coefArr.getD i 0
private def a12_checks : Array Packed := #[(0x3921176b0038b591484008ca21e80880d4a8600614233c250, 0x195b15b800b2a015c8401496a022a88099bc4006258212764), (0x46050830dcba802b141020bf467027362009102401492e104, 0xa604a20e4a000621010a5509c3c26f783082027a00900110), (0x61c921028ad022002080222191a55f8a588080049e8020248, 0x293a0100c89022000140b024c4a9636a10a10a888280200c3), (0x4c898b01206f4602a409600b4e64c80200108a2a100443230, 0x442816214c0b0ea2e8012001016ecc10001ac2f81aa016604), (0x19409e8d04102301e022bad6210dc83888842b82c22a0f016, 0x2126bf852cc04a66c230328a202d86212c8c4ee2020a06e0f), (0x174ec4048036f81b02c9805a800004e3120c0dd1141dd0a, 0x140bd195028022400207210002041d0d1738284cc10101da2), (0x6f8000480ac429004450d01494015c050490e817426086360, 0xe01001b814169c86cc2e010121061048452ed8d46049e578), (0x5828969840be048ae07222e3bf408b031810038801c08568, 0x6375c6c810d4028080b024444dbc8956783c02a8c0000c30), (0x60110e1450101200c29310e00c629600cbc1e0146a03c9840, 0x22138f1e42021102868660300828382a24144100120318480), (0x158ca88b104cb0400a940103512485b3224501f176900620, 0x1150f88830400f1c00ae4f80f75510a2845400dd125120060), (0x18e5e4dea1198b01161823401880f28800ac5430280893002, 0x2424a40e10410c014f686b434e14818420ecd0e10a102e02c), (0x89a6c15876c00d56c52059c7199204998b812130184dc401, 0x4520921138500d52d7109d1001a9291c18131e000acc0cc1), (0x1fffffffffffffffffffffffff, 0x7ffffffffffffffffffffffe0000000000000000000000000), (0x126d0d4010a02859f4041d0b92edd1544e210780843520510, 0x114581e07238639ed5481412060f4b3452710590117030e08), (0x3312805332210904b9c518c9d657a280025e000fa28ad0701, 0x8d8229e008db6a0801009a4ce2290003a0003e02017b3d), (0xf082027a0044441431a874018a401c529400b036a0780b84, 0x38a2492a00e21d8052a020c285104c001880a1a481260315), (0x2724e081001fadad17e5808a2a1051c114a0bac061a382b10, 0x26b2b3c5d01ec06e61054c8389c06dba04009fb060818000c), (0x19041020060b58990a29d63c0682e659034090e29c2c08260, 0x134420000d01939a120198ba2502844d09c28180d0ad9c437), (0xc2a43091a64d84a0c320c428352e2a7001d0050cd578a8c3, 0x2e20708e1a3c10266c325020a18fe1a700062394eac982853), (0x5c18e00688b5a070a03221180e032a00330a8823c34b9ac48, 0xc93600edc5031410036a9164131e340f3029c21085718843), (0x316e038ae19f3c2bab403600ac081007de003589161ac0041, 0x51aa0216040afa6f27641480a10b300d1b553c351448e0972), (0x4100982447d8546803051004200009ab4f029b0233d84f8c0, 0x5b00a6241ce1c82c03a4530f3f000ca0e965578086c8ca845), (0x60040000c12623a9d69042440020435281604b6d02ce1014b, 0x20140481e5e183261ccb094200611112477f5425288851367), (0x8c5534e227c21b01c0030b24280023d12f7407992e1000, 0xc4013e6ab32c20d9c8073464ce83e68b0dd2184fb2d1200)]
private def a12_zmasks : Array Nat := #[0x4684e804ff454a6a37bfe3215e15577f22439ff9ca5cc188b, 0x319ab5cf03457f94ebef5a002183d8085cf6cfd85eb6d1eeb, 0x1604defd352fddffde3f4dda2a528015a75e7573617fdfd34, 0x335660de9390b15d13f69ff4b09133edffe53505e55ba89cb, 0x46994072d32f94981dcd4521ded231c65373901d3dd5f01e0, 0x6be0202af97fc907e4f8167fa57be2f208c5d3b22eeae2255, 0x107effa4743a9637932d0feb69ee82fa7b2d1260b99b61887, 0x784822927af01f9751f0dd918000374a887c3fc573e3f7287, 0x1dec70e1adedecfd39688f0ff39541d5102a1eeb85fc2633f, 0x6ea705774ebb30e3ff50b06f08a8a704498baf20e886df99f, 0x431a1b214ea670fea08794bca16b0c73df132b0ed5e740fd1, 0x732592ca6812ff2a928cf2228e644d262646cc0cfe532333e, 0x6c92721f8d4794200ab3e2e46910248ba18ef86f6a8acf0e7, 0x4ce5278c41de7249463ae73609205d6ffd81fff01d55280c2, 0x7075db485ff19a26b8c578b3c70afa3ad637f4e495e81f46a, 0x58490c3a2fe01210881a3374542f8204eb5f400f9e5c7d4e3, 0x64bbcfdff0f42464e5d62141d87d19a2f43d6e1d235263988, 0x51d58c70e583279193cda39d5c201c58ffe0dc2b10207572c, 0x23641ff1230a4e8e5fc956e1b0cc14bf0cf563dc34a0653b4, 0xe11fc611a600190509bc97f52f4cff020aac242e9a51f68c, 0x24ff41dba0062393fc5aacf0c0fff2541098207d48273073a, 0x1febfb7e1a185c502124b4b9ff9eacad3880a092d531aec90, 0x7f333a80914c83de0623f8cb09317c1940e008a7804d0edff]
private def a12_siteOf (u : Nat) : Nat := if u < 12 then u else u + 1
private def a12_idxOf (j : Nat) : Nat := if j < 12 then j else j - 1
private theorem a12_rep : ∀ j < 24, sums H a12_coef j 17 = a12_checks[j]! := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (sums H a12_coef u 17 = a12_checks[u]!)) 24 j (by decide) hj)
private theorem a12_idx : ∀ j < 24, j ≠ 12 → a12_idxOf j < 23 ∧ a12_siteOf (a12_idxOf j) = j := by
  intro j hj hne; exact of_decide_eq_true (all_range (fun u => decide (u ≠ 12 → a12_idxOf u < 23 ∧ a12_siteOf (a12_idxOf u) = u)) 24 j (by decide) hj) hne
private theorem a12_zero : ∀ u < 23, (a12_zmasks[u]! &&& usedBits a12_checks[a12_siteOf u]!) = 0 := by
  intro u hu; exact of_decide_eq_true (all_range (fun t => decide ((a12_zmasks[t]! &&& usedBits a12_checks[a12_siteOf t]!) = 0)) 23 u (by decide) hu)
private theorem a12_ax0 : a12_checks[12]!.1 = a12_axis0 ∧ (a12_axis0 &&& a12_checks[12]!.2) = 0 := by decide
private theorem a12_ax1 : a12_checks[12]!.2 = a12_axis1 ∧ (a12_axis1 &&& a12_checks[12]!.1) = 0 := by decide
private theorem a12_ax0_cov : cover a12_zmasks 23 4 a12_axis0 = true := by decide
private theorem a12_ax1_cov : cover a12_zmasks 23 4 a12_axis1 = true := by decide
private theorem a12_refute (e : List Atom) (hv : validSites 24 e) (hnd : siteNodup e) (hn : normal H 17 e) (hLen : e.length < 6) (hMem : ∃ v, ⟨12, v⟩ ∈ e) : False :=
  pure_anchor_refute H 17 24 6 12 a12_coef a12_checks a12_axis0 a12_axis1 a12_siteOf a12_idxOf a12_zmasks a12_rep a12_idx a12_zero a12_ax0 a12_ax1 a12_ax0_cov a12_ax1_cov e hv hnd hn hLen hMem

private theorem shifts_to_anchor : ∀ j < 24, iterPerm perm (stepsToAnchor j) j = 0 ∨ iterPerm perm (stepsToAnchor j) j = 12 := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (iterPerm perm (stepsToAnchor u) u = 0 ∨ iterPerm perm (stepsToAnchor u) u = 12)) 24 j (by decide) hj)

theorem lower_bound (e : List Atom) (hv : validSites 24 e) (hnd : siteNodup e)
    (hn : normal H 17 e) (hne : e ≠ []) (hLen : e.length < 6) : False := by
  cases e with
  | nil => exact absurd rfl hne
  | cons u t =>
    let st := stepsToAnchor u.site
    obtain ⟨hv', hnd', hn', hlen', hmem'⟩ := iterError_props H 17 24 perm Aaut perm_range perm_inj aut_eq st (u :: t) hv hnd hn
    have hU := hmem' u List.mem_cons_self
    have hAnc := shifts_to_anchor u.site (hv u List.mem_cons_self).1
    rcases hAnc with h0 | h1
    · rw [h0] at hU
      exact a0_refute _ hv' hnd' hn' (by omega) ⟨u.value, hU⟩
    · rw [h1] at hU
      exact a12_refute _ hv' hnd' hn' (by omega) ⟨u.value, hU⟩

/-- Certified TR #14 Code-Table Improvement Theorem: [[24, 7, 6]]_2 --/
theorem record_q2_n24_k7_d6 :
    checkFullRank H Rinv 17 24 = true ∧
    checkSelfOrth H 17 24 = true ∧
    (witness.length = 6 ∧ siteNodup witness ∧ validSites 24 witness ∧ normal H 17 witness ∧ ¬ ∃ c, ∀ j, encode H c 17 j = rowOfAtoms witness j) ∧
    (∀ e, validSites 24 e → siteNodup e → normal H 17 e → e ≠ [] → e.length < 6 → False) :=
  ⟨rank_ok, gram_ok, ⟨witness_len, witness_nodup, witness_valid, witness_normal, witness_nontrivial⟩, lower_bound⟩

end TR14.Rec_q2_n24_k7_d6
