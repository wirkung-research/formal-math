/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import TR14.GF2
namespace TR14.Rec_ea_q2_n12_k3_c3_d6
open TR14 TR14.GF2
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def HArr : Array (Array Pair) :=
#[
  #[(true, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false)],
  #[(false, true), (true, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false)],
  #[(false, true), (false, true), (true, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true)],
  #[(false, false), (false, true), (false, true), (true, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, true), (false, false), (false, true), (false, true), (true, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false)],
  #[(false, true), (false, true), (false, false), (false, true), (false, true), (true, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false)],
  #[(false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, true), (false, true), (false, false), (false, true), (false, true)],
  #[(false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (true, false), (false, true), (false, true), (false, false), (false, true)],
  #[(false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (true, false), (false, true), (false, true), (false, false)],
  #[(false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (true, false), (false, true), (false, true)],
  #[(false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (true, false), (false, true)],
  #[(false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (true, false)]
]
def H : Matrix := fun i j => (HArr[i]!.getD j pzero)

private def PHArr : Array (Array Pair) :=
#[
  #[(true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false)],
  #[(false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false)],
  #[(false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true)],
  #[(false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false)],
  #[(false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false)],
  #[(false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false)],
  #[(true, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false)],
  #[(false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, true), (false, true), (false, false), (false, true), (false, true)],
  #[(false, true), (true, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false)],
  #[(false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (true, false), (false, true), (false, true), (false, false), (false, true)],
  #[(false, true), (false, true), (true, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true)],
  #[(false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (true, false), (false, true), (false, true), (false, false)]
]
def PH : Matrix := fun i j => (PHArr[i]!.getD j pzero)

private def RinvArr : Array (Array Pair) :=
#[
  #[(false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false)],
  #[(true, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false)],
  #[(true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false)],
  #[(false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false)],
  #[(true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false)],
  #[(false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (true, false)],
  #[(false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false)],
  #[(false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false)],
  #[(false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (true, false)],
  #[(false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false)]
]
def Rinv : Matrix := fun i j => (RinvArr[i]!.getD j pzero)

private def PmatArr : Array (Array Bool) := #[
  #[true, false, false, true, false, false, false, false, false, false, false, false],
  #[false, true, false, false, true, false, false, false, false, false, false, false],
  #[false, false, true, false, false, true, false, false, false, false, false, false],
  #[false, false, false, false, false, false, true, false, false, true, false, false],
  #[false, false, false, false, false, false, false, true, false, false, true, false],
  #[false, false, false, false, false, false, false, false, true, false, false, true],
  #[true, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, true, false, false, false, false, false],
  #[false, true, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, true, false, false, false, false],
  #[false, false, true, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, false]
]
private def Pmat (i j : Nat) : Bool := (PmatArr[i]!.getD j false)

private def PinvArr : Array (Array Bool) := #[
  #[false, false, false, false, false, false, true, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false],
  #[true, false, false, false, false, false, true, false, false, false, false, false],
  #[false, true, false, false, false, false, false, false, true, false, false, false],
  #[false, false, true, false, false, false, false, false, false, false, true, false],
  #[false, false, false, false, false, false, false, true, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, true, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true],
  #[false, false, false, true, false, false, false, true, false, false, false, false],
  #[false, false, false, false, true, false, false, false, false, true, false, false],
  #[false, false, false, false, false, true, false, false, false, false, false, true]
]
private def Pinv (i j : Nat) : Bool := (PinvArr[i]!.getD j false)

private def BnormArr : Array (Array Pair) :=
#[
  #[(true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false)],
  #[(false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false)],
  #[(false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true)],
  #[(false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false)],
  #[(false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false)],
  #[(false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false)],
  #[(false, true), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false)],
  #[(true, false), (false, true), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false)],
  #[(true, false), (true, false), (false, true), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false)],
  #[(true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (true, false), (true, false), (false, false), (true, false), (true, false)],
  #[(false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, true), (true, false), (true, false), (false, false), (true, false)],
  #[(false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, true), (true, false), (true, false), (false, false)]
]
def Bnorm : Matrix := fun i j => (BnormArr[i]!.getD j pzero)

private def BrrefArr : Array (Array Pair) :=
#[
  #[(true, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, true), (true, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false)],
  #[(false, true), (false, true), (true, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false)],
  #[(false, false), (false, true), (false, true), (true, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false)],
  #[(false, true), (false, false), (false, true), (false, true), (true, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false)],
  #[(false, true), (false, true), (false, false), (false, true), (false, true), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true)],
  #[(false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (true, false), (false, true), (false, true), (false, false), (false, true), (false, true)],
  #[(false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (true, false), (false, true), (false, true), (false, false), (false, true)],
  #[(false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (true, false), (false, true), (false, true), (false, false)],
  #[(false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (true, false), (false, true), (false, true)],
  #[(false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (true, false), (false, true)],
  #[(false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (true, false)]
]
def Brref : Matrix := fun i j => (BrrefArr[i]!.getD j pzero)

private def TmatArr : Array (Array Bool) := #[
  #[false, false, false, false, true, true, false, false, false, true, false, false],
  #[false, false, false, true, false, true, false, false, false, false, true, false],
  #[false, false, false, true, true, false, false, false, false, false, false, true],
  #[true, false, false, false, true, true, false, false, false, true, false, false],
  #[false, true, false, true, false, true, false, false, false, false, true, false],
  #[false, false, true, true, true, false, false, false, false, false, false, true],
  #[false, true, true, true, false, false, true, false, false, false, false, false],
  #[true, false, true, false, true, false, false, true, false, false, false, false],
  #[true, true, false, false, false, true, false, false, true, false, false, false],
  #[false, true, true, false, false, false, true, false, false, false, false, false],
  #[true, false, true, false, false, false, false, true, false, false, false, false],
  #[true, true, false, false, false, false, false, false, true, false, false, false]
]
private def Tmat (i j : Nat) : Bool := (TmatArr[i]!.getD j false)

def witness : List Atom := [⟨0, (false, true)⟩, ⟨1, (true, false)⟩, ⟨2, (true, false)⟩, ⟨4, (true, false)⟩, ⟨5, (true, false)⟩, ⟨9, (true, false)⟩]
def dualWitness : List Atom := [⟨0, (true, false)⟩, ⟨6, (false, true)⟩, ⟨7, (true, false)⟩, ⟨8, (true, false)⟩, ⟨10, (true, false)⟩, ⟨11, (true, false)⟩]
private def pvSiteArr : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
private def pvAxisArr : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def pvSite (i : Nat) : Nat := pvSiteArr.getD i 0
private def pvAxis (i : Nat) : Nat := pvAxisArr.getD i 0
private def gMaskArr : Array (Nat × Nat) := #[(0x0, 0x1), (0x0, 0x2), (0x0, 0x4), (0x0, 0x8), (0x0, 0x10), (0x0, 0x20), (0x0, 0x40), (0x0, 0x80), (0x0, 0x100), (0x0, 0x200), (0x0, 0x400), (0x0, 0x800)]
private def gCoeff (j a i : Nat) : Bool := let pr := gMaskArr.getD j (0, 0); (if a == 0 then pr.1 else pr.2).testBit i
private def mxArr : Array Nat := #[0x9, 0x12, 0x24, 0x240, 0x480, 0x900, 0x236, 0x42d, 0x81b, 0xd81, 0xb42, 0x6c4]
private def mzArr : Array Nat := #[0x240, 0x480, 0x900, 0x9, 0x12, 0x24, 0x1, 0x2, 0x4, 0x40, 0x80, 0x100]

theorem rank_ok : checkFullRank H Rinv 12 12 = true := by decide
theorem gram_ok : checkGramCanon H PH Pmat Pinv 12 12 3 = true := by decide
theorem iso_match : ∀ i < 6, ∀ j < 12, Bnorm i j = PH i j := by
  intro i hi j hj; exact of_decide_eq_true (all_range (fun u => (List.range 12).all (fun v => decide (Bnorm u v = PH u v))) 6 i (by decide) hi |> fun h1 => all_range (fun v => decide (Bnorm i v = PH i v)) 12 j h1 hj)
theorem witness_len : witness.length = 6 := by decide
theorem witness_nodup : siteNodup witness := by unfold siteNodup; decide
theorem witness_valid : validSites 12 witness := by
  intro a ha; simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem witness_normal : normal H 12 witness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) witness = false)) 12 i (by decide) hi)
theorem dual_normal : normal H 12 dualWitness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) dualWitness = false)) 12 i (by decide) hi)
theorem witness_nontrivial : ¬ ∃ c, ∀ j, encode H c 12 j = rowOfAtoms witness j :=
  witness_not_in_span H 12 witness dualWitness dual_normal (by decide)

private theorem tmat_ok : ∀ t < 12, ∀ j < 12, Brref t j = encode Bnorm (Tmat t) 12 j := by
  intro t ht j hj; exact of_decide_eq_true (all_range (fun u => (List.range 12).all (fun v => decide (Brref u v = encode Bnorm (Tmat u) 12 v))) 12 t (by decide) ht |> fun h1 => all_range (fun v => decide (Brref t v = encode Bnorm (Tmat t) 12 v)) 12 j h1 hj)
private theorem chart_j0 : (List.range 2).all (fun aa => (List.range 12).all (fun zz => decide (unit2 0 aa zz = padd (encode (fun i => unit2 (pvSite i) (pvAxis i)) (fun i => entry2 aa (Brref i 0)) 12 zz) (encode H (gCoeff 0 aa) 12 zz)))) = true := by decide
private theorem chart_j1 : (List.range 2).all (fun aa => (List.range 12).all (fun zz => decide (unit2 1 aa zz = padd (encode (fun i => unit2 (pvSite i) (pvAxis i)) (fun i => entry2 aa (Brref i 1)) 12 zz) (encode H (gCoeff 1 aa) 12 zz)))) = true := by decide
private theorem chart_j2 : (List.range 2).all (fun aa => (List.range 12).all (fun zz => decide (unit2 2 aa zz = padd (encode (fun i => unit2 (pvSite i) (pvAxis i)) (fun i => entry2 aa (Brref i 2)) 12 zz) (encode H (gCoeff 2 aa) 12 zz)))) = true := by decide
private theorem chart_j3 : (List.range 2).all (fun aa => (List.range 12).all (fun zz => decide (unit2 3 aa zz = padd (encode (fun i => unit2 (pvSite i) (pvAxis i)) (fun i => entry2 aa (Brref i 3)) 12 zz) (encode H (gCoeff 3 aa) 12 zz)))) = true := by decide
private theorem chart_j4 : (List.range 2).all (fun aa => (List.range 12).all (fun zz => decide (unit2 4 aa zz = padd (encode (fun i => unit2 (pvSite i) (pvAxis i)) (fun i => entry2 aa (Brref i 4)) 12 zz) (encode H (gCoeff 4 aa) 12 zz)))) = true := by decide
private theorem chart_j5 : (List.range 2).all (fun aa => (List.range 12).all (fun zz => decide (unit2 5 aa zz = padd (encode (fun i => unit2 (pvSite i) (pvAxis i)) (fun i => entry2 aa (Brref i 5)) 12 zz) (encode H (gCoeff 5 aa) 12 zz)))) = true := by decide
private theorem chart_j6 : (List.range 2).all (fun aa => (List.range 12).all (fun zz => decide (unit2 6 aa zz = padd (encode (fun i => unit2 (pvSite i) (pvAxis i)) (fun i => entry2 aa (Brref i 6)) 12 zz) (encode H (gCoeff 6 aa) 12 zz)))) = true := by decide
private theorem chart_j7 : (List.range 2).all (fun aa => (List.range 12).all (fun zz => decide (unit2 7 aa zz = padd (encode (fun i => unit2 (pvSite i) (pvAxis i)) (fun i => entry2 aa (Brref i 7)) 12 zz) (encode H (gCoeff 7 aa) 12 zz)))) = true := by decide
private theorem chart_j8 : (List.range 2).all (fun aa => (List.range 12).all (fun zz => decide (unit2 8 aa zz = padd (encode (fun i => unit2 (pvSite i) (pvAxis i)) (fun i => entry2 aa (Brref i 8)) 12 zz) (encode H (gCoeff 8 aa) 12 zz)))) = true := by decide
private theorem chart_j9 : (List.range 2).all (fun aa => (List.range 12).all (fun zz => decide (unit2 9 aa zz = padd (encode (fun i => unit2 (pvSite i) (pvAxis i)) (fun i => entry2 aa (Brref i 9)) 12 zz) (encode H (gCoeff 9 aa) 12 zz)))) = true := by decide
private theorem chart_j10 : (List.range 2).all (fun aa => (List.range 12).all (fun zz => decide (unit2 10 aa zz = padd (encode (fun i => unit2 (pvSite i) (pvAxis i)) (fun i => entry2 aa (Brref i 10)) 12 zz) (encode H (gCoeff 10 aa) 12 zz)))) = true := by decide
private theorem chart_j11 : (List.range 2).all (fun aa => (List.range 12).all (fun zz => decide (unit2 11 aa zz = padd (encode (fun i => unit2 (pvSite i) (pvAxis i)) (fun i => entry2 aa (Brref i 11)) 12 zz) (encode H (gCoeff 11 aa) 12 zz)))) = true := by decide
private theorem chart_eq : ∀ j < 12, ∀ a < 2, ∀ z < 12, true = true → unit2 j a z = padd (encode (fun i => unit2 (pvSite i) (pvAxis i)) (fun i => entry2 a (Brref i j)) 12 z) (encode H (gCoeff j a) 12 z) := by
  intro j hj a ha z hz _
  have hrow : (List.range 2).all (fun aa => (List.range 12).all (fun zz => decide (unit2 j aa zz = padd (encode (fun i => unit2 (pvSite i) (pvAxis i)) (fun i => entry2 aa (Brref i j)) 12 zz) (encode H (gCoeff j aa) 12 zz)))) = true := by
    match j, hj with
    | 0, _ => exact chart_j0
    | 1, _ => exact chart_j1
    | 2, _ => exact chart_j2
    | 3, _ => exact chart_j3
    | 4, _ => exact chart_j4
    | 5, _ => exact chart_j5
    | 6, _ => exact chart_j6
    | 7, _ => exact chart_j7
    | 8, _ => exact chart_j8
    | 9, _ => exact chart_j9
    | 10, _ => exact chart_j10
    | 11, _ => exact chart_j11
    | m + 12, h => omega
  exact of_decide_eq_true (all_range _ 2 a hrow ha |> fun h2 => all_range _ 12 z h2 hz)
private theorem span_rref (e : List Atom) (hv : validSites 12 e) (hnd : siteNodup e) (hn : normal H 12 e) : ∃ coeff, ∀ j < 12, encode Brref coeff 12 j = rowOfAtoms e j :=
  reconstruct_on_chart H Brref 12 12 12 (fun _ => true) pvSite pvAxis gCoeff chart_eq (by intro _ _ h; cases h) e hv hnd hn (by intro _ _; rfl)
private theorem encode_add (M : Matrix) (c1 c2 : Nat → Bool) (m j : Nat) : padd (encode M c1 m j) (encode M c2 m j) = encode M (fun i => xor (c1 i) (c2 i)) m j := by
  have hstep : ∀ (a x y : Pair) (s1 s2 : Bool), padd (padd (pscale s1 a) x) (padd (pscale s2 a) y) = padd (pscale (xor s1 s2) a) (padd x y) := by
    intro ⟨a1, a2⟩ ⟨x1, x2⟩ ⟨y1, y2⟩ s1 s2; cases a1 <;> cases a2 <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases s1 <;> cases s2 <;> rfl
  induction m with
  | zero => rfl
  | succ m ih => change padd (padd (pscale (c1 m) (M m j)) (encode M c1 m j)) (padd (pscale (c2 m) (M m j)) (encode M c2 m j)) = _; rw [hstep, ih]; rfl
private theorem encode_scale (M : Matrix) (s : Bool) (c : Nat → Bool) (m j : Nat) : pscale s (encode M c m j) = encode M (fun i => s && c i) m j := by
  cases s
  · simp only [pscale, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    induction m with | zero => rfl | succ m ih => simp only [encode, pscale, Bool.false_eq_true, ↓reduceIte, ← ih]; rfl
  · simp [pscale]
private theorem span_bnorm (e : List Atom) (hv : validSites 12 e) (hnd : siteNodup e) (hn : normal H 12 e) : ∃ coeff, ∀ j < 12, encode Bnorm coeff 12 j = rowOfAtoms e j := by
  obtain ⟨c, hc⟩ := span_rref e hv hnd hn
  have hLift : ∀ m ≤ 12, ∃ cb, ∀ j < 12, encode Bnorm cb 12 j = encode Brref c m j := by
    intro m hm; induction m with
    | zero => refine ⟨fun _ => false, fun j _ => ?_⟩; clear hc; induction 12 with | zero => rfl | succ u ih => simp only [encode, pscale, Bool.false_eq_true, ↓reduceIte, ih]; rfl
    | succ m ih =>
      obtain ⟨cb, hcb⟩ := ih (by omega)
      refine ⟨fun i => xor (c m && Tmat m i) (cb i), fun j hj => ?_⟩
      rw [← encode_add, ← encode_scale, ← tmat_ok m (by omega) j hj, hcb j hj]; rfl
  obtain ⟨cb, hcb⟩ := hLift 12 (Nat.le_refl _)
  exact ⟨cb, fun j hj => (hcb j hj).trans (hc j hj)⟩
private theorem norm_c0 : checkNormTree mxArr mzArr 12 12 6 6 0 11 = true := by decide
private theorem norm_c1 : checkNormTree mxArr mzArr 12 12 6 6 2048 11 = true := by decide
private theorem all_norm_ge (idx : Nat) (hLt : idx < 1 <<< 12) (hLog : (idx >>> 6) ≠ 0) : popcountNat 12 (combXor mxArr 12 idx ||| combXor mzArr 12 idx) ≥ 6 := by
  have hLt' : idx < 4096 := by simpa [Nat.one_shiftLeft] using hLt
  if h0 : idx < 2048 then exact checkNormTree_sound mxArr mzArr 12 12 6 6 0 11 norm_c0 idx (by omega) (by simpa [Nat.one_shiftLeft] using (show idx < 2048 by omega)) hLog else
  exact checkNormTree_sound mxArr mzArr 12 12 6 6 2048 11 norm_c1 idx (by omega) (by simpa [Nat.one_shiftLeft] using (show idx < 4096 by omega)) hLog
private theorem mx_ok : ∀ i < mxArr.size, ∀ j < 12, mxArr[i]!.testBit j = (Bnorm i j).1 := by
  intro i hi j hj; exact of_decide_eq_true (all_range (fun u => (List.range 12).all (fun v => decide (mxArr[u]!.testBit v = (Bnorm u v).1))) 12 i (by decide) hi |> fun h1 => all_range (fun v => decide (mxArr[i]!.testBit v = (Bnorm i v).1)) 12 j h1 hj)
private theorem mz_ok : ∀ i < mzArr.size, ∀ j < 12, mzArr[i]!.testBit j = (Bnorm i j).2 := by
  intro i hi j hj; exact of_decide_eq_true (all_range (fun u => (List.range 12).all (fun v => decide (mzArr[u]!.testBit v = (Bnorm u v).2))) 12 i (by decide) hi |> fun h1 => all_range (fun v => decide (mzArr[i]!.testBit v = (Bnorm i v).2)) 12 j h1 hj)
theorem lower_bound (e : List Atom) (hv : validSites 12 e) (hnd : siteNodup e) (hn : normal H 12 e) (hLen : e.length < 6) : ∃ coeffIso, ∀ j < 12, encode Bnorm coeffIso 6 j = rowOfAtoms e j :=
  deg_normalizer_lower H Bnorm 12 12 6 12 6 mxArr mzArr (by omega) (by decide) (by decide) mx_ok mz_ok span_bnorm all_norm_ge e hv hnd hn hLen

/-- Certified TR #14 Degenerate EAQECC Theorem: [[12, 3, 6; 3]]_2 --/
theorem record_ea_q2_n12_k3_c3_d6 :
    checkFullRank H Rinv 12 12 = true ∧
    checkGramCanon H PH Pmat Pinv 12 12 3 = true ∧
    (witness.length = 6 ∧ siteNodup witness ∧ validSites 12 witness ∧ normal H 12 witness ∧ ¬ ∃ c, ∀ j, encode H c 12 j = rowOfAtoms witness j) ∧
    (∀ e, validSites 12 e → siteNodup e → normal H 12 e → e.length < 6 → ∃ coeffIso, ∀ j < 12, encode Bnorm coeffIso 6 j = rowOfAtoms e j) :=
  ⟨rank_ok, gram_ok, ⟨witness_len, witness_nodup, witness_valid, witness_normal, witness_nontrivial⟩, lower_bound⟩

end TR14.Rec_ea_q2_n12_k3_c3_d6
