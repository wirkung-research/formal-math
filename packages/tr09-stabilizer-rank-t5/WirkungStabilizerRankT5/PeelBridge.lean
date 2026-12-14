/-
  Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
  Pure Lean 4.36.0 Core (`import Init` only, zero Mathlib, zero Classical.choice):
    - Exact SWAR validity check across all 36,720 orbit rays (`orbRay_valid_all`)
    - Complete chart-to-orbit bijection bridge (`rayCoord_rawWord_eq`, `stabilizerState4_in_orbRay`)
    - Scaled 3-term & 4-term dependent impossibility (`scaled_rank3_impossible`, `scaled_rank4_dep_impossible`)
    - Generic peeled-orbit induction step (`peel_orbit_step`) chained over all 84 forbidden orbits
    - Theorem 1 (`fourTermT4_mem_S4`): exact classification of ALL 4-term stabilizer
      decompositions of `|T⟩^⊗4` over any `Cyclo8Ring R` (only the 5 orbits = 124 rays of `S_4`!)
-/
import WirkungStabilizerRankT5.SwarSound
import WirkungStabilizerRankT5.OrbitVerify
import WirkungStabilizerRankT5.ChartMapVerify
import WirkungStabilizerRankT5.PeelCert0
import WirkungStabilizerRankT5.PeelCert1
import WirkungStabilizerRankT5.PeelCert2
import WirkungStabilizerRankT5.PeelCert3
import WirkungStabilizerRankT5.PeelCert4
import WirkungStabilizerRankT5.PeelCert5
import WirkungStabilizerRankT5.PeelCert6
import WirkungStabilizerRankT5.PeelCert7

set_option maxHeartbeats 1200000
set_option maxRecDepth 200000

namespace Wirkung.StabilizerRankT5.Peel

open Wirkung.StabilizerRankT5
open Wirkung.StabilizerRankT5.Rays

-- ============================================================================
-- 1. SWAR VALIDITY OF ALL 36,720 `orbRay` AND `orbQ14` ENTRIES
-- ============================================================================

def checkValidF5 (_ r : Nat) : Bool :=
  Nat.beq (Nat.land r eightOnes) 0 && Nat.beq (Nat.land (Nat.add r threeOnes) eightOnes) 0

private theorem checkValidF5_sound {i r : Nat} (hr64 : r < 2 ^ 64) (h : checkValidF5 i r = true) :
    ValidF5Word r := by
  dsimp only [checkValidF5] at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have hz1 : Nat.land r eightOnes = 0 := Nat.eq_of_beq_eq_true h1
  have hz2 : Nat.land (Nat.add r threeOnes) eightOnes = 0 := Nat.eq_of_beq_eq_true h2
  have h8_fin : ∀ k : Fin 64, eightOnes.testBit k.val = decide (k.val % 4 = 3) := by decide
  have h3_fin : ∀ x : Fin 16, nibFast threeOnes x.val = 3 := by decide
  have hlt8 : ∀ x < 16, nibFast r x < 8 := by
    intro x hx
    have hlt16 : nibFast r x < 16 := by rw [nibFast_eq]; exact Nat.mod_lt _ (by decide)
    have hbit3 : (nibFast r x).testBit 3 = false := by
      rw [nibFast_testBit, show decide (3 < 4) = true by decide, Bool.true_and]
      have htb := congrArg (fun z => z.testBit (4 * x + 3)) hz1
      change (r &&& eightOnes).testBit (4 * x + 3) = Nat.testBit 0 (4 * x + 3) at htb
      rw [Nat.testBit_and, Nat.zero_testBit, h8_fin ⟨4 * x + 3, by omega⟩,
          decide_eq_true (show (4 * x + 3) % 4 = 3 by omega), Bool.and_true] at htb
      exact htb
    have hch : ∀ d : Fin 16, d.val.testBit 3 = false → d.val < 8 := by decide
    exact hch ⟨nibFast r x, hlt16⟩ hbit3
  have h3_nib : ∀ x, nibFast threeOnes x = if x < 16 then 3 else 0 := fun x => by
    rcases Decidable.em (x < 16) with hx | hx
    · simp only [hx, ite_true]; exact h3_fin ⟨x, hx⟩
    · simp only [hx, ite_false]; exact nibFast_ge16 (by decide) (Nat.le_of_not_lt hx)
  have hnc : ∀ x, nibFast r x + nibFast threeOnes x < 16 := fun x => by
    rw [h3_nib x]
    rcases Decidable.em (x < 16) with hx | hx
    · simp only [hx, ite_true]; have := hlt8 x hx; omega
    · simp only [hx, ite_false, nibFast_ge16 hr64 (Nat.le_of_not_lt hx)]; omega
  have hadd := nibFast_add_nocarry hnc
  refine ⟨hr64, fun x hx => ?_⟩
  have hbit3 : (nibFast (r + threeOnes) x).testBit 3 = false := by
    rw [nibFast_testBit, show decide (3 < 4) = true by decide, Bool.true_and]
    have htb := congrArg (fun z => z.testBit (4 * x + 3)) hz2
    change ((r + threeOnes) &&& eightOnes).testBit (4 * x + 3) = Nat.testBit 0 (4 * x + 3) at htb
    rw [Nat.testBit_and, Nat.zero_testBit, h8_fin ⟨4 * x + 3, by omega⟩,
        decide_eq_true (show (4 * x + 3) % 4 = 3 by omega), Bool.and_true] at htb
    exact htb
  rw [hadd x, h3_nib x] at hbit3
  simp only [hx, ite_true] at hbit3
  have hch : ∀ d : Fin 8, (d.val + 3).testBit 3 = false → d.val < 5 := by decide
  exact hch ⟨nibFast r x, hlt8 x hx⟩ hbit3

private theorem vf5_0  : checkBlocks checkValidF5 orbRayBlk 35 0 2048 = true := rfl
private theorem vf5_1  : checkBlocks checkValidF5 orbRayBlk 35 2048 2048 = true := rfl
private theorem vf5_2  : checkBlocks checkValidF5 orbRayBlk 35 4096 2048 = true := rfl
private theorem vf5_3  : checkBlocks checkValidF5 orbRayBlk 35 6144 2048 = true := rfl
private theorem vf5_4  : checkBlocks checkValidF5 orbRayBlk 35 8192 2048 = true := rfl
private theorem vf5_5  : checkBlocks checkValidF5 orbRayBlk 35 10240 2048 = true := rfl
private theorem vf5_6  : checkBlocks checkValidF5 orbRayBlk 35 12288 2048 = true := rfl
private theorem vf5_7  : checkBlocks checkValidF5 orbRayBlk 35 14336 2048 = true := rfl
private theorem vf5_8  : checkBlocks checkValidF5 orbRayBlk 35 16384 2048 = true := rfl
private theorem vf5_9  : checkBlocks checkValidF5 orbRayBlk 35 18432 2048 = true := rfl
private theorem vf5_10 : checkBlocks checkValidF5 orbRayBlk 35 20480 2048 = true := rfl
private theorem vf5_11 : checkBlocks checkValidF5 orbRayBlk 35 22528 2048 = true := rfl
private theorem vf5_12 : checkBlocks checkValidF5 orbRayBlk 35 24576 2048 = true := rfl
private theorem vf5_13 : checkBlocks checkValidF5 orbRayBlk 35 26624 2048 = true := rfl
private theorem vf5_14 : checkBlocks checkValidF5 orbRayBlk 35 28672 2048 = true := rfl
private theorem vf5_15 : checkBlocks checkValidF5 orbRayBlk 35 30720 2048 = true := rfl
private theorem vf5_16 : checkBlocks checkValidF5 orbRayBlk 35 32768 2048 = true := rfl
private theorem vf5_17 : checkBlocks checkValidF5 orbRayBlk 35 34816 1904 = true := rfl

theorem orbRay_lt64 (i : Nat) : orbRay i < 2 ^ 64 := by
  dsimp only [orbRay]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem orbRay_valid_all {i : Nat} (hi : i < 36720) : ValidF5Word (orbRay i) := by
  have hall : AllOk (fun j => checkValidF5 j (orbRay j) = true) 0 36720 := by
    have h := checkBlocks_allOk 35 0 2048 vf5_0
    have h := AllOk_join h (checkBlocks_allOk 35 2048 2048 vf5_1)
    have h := AllOk_join h (checkBlocks_allOk 35 4096 2048 vf5_2)
    have h := AllOk_join h (checkBlocks_allOk 35 6144 2048 vf5_3)
    have h := AllOk_join h (checkBlocks_allOk 35 8192 2048 vf5_4)
    have h := AllOk_join h (checkBlocks_allOk 35 10240 2048 vf5_5)
    have h := AllOk_join h (checkBlocks_allOk 35 12288 2048 vf5_6)
    have h := AllOk_join h (checkBlocks_allOk 35 14336 2048 vf5_7)
    have h := AllOk_join h (checkBlocks_allOk 35 16384 2048 vf5_8)
    have h := AllOk_join h (checkBlocks_allOk 35 18432 2048 vf5_9)
    have h := AllOk_join h (checkBlocks_allOk 35 20480 2048 vf5_10)
    have h := AllOk_join h (checkBlocks_allOk 35 22528 2048 vf5_11)
    have h := AllOk_join h (checkBlocks_allOk 35 24576 2048 vf5_12)
    have h := AllOk_join h (checkBlocks_allOk 35 26624 2048 vf5_13)
    have h := AllOk_join h (checkBlocks_allOk 35 28672 2048 vf5_14)
    have h := AllOk_join h (checkBlocks_allOk 35 30720 2048 vf5_15)
    have h := AllOk_join h (checkBlocks_allOk 35 32768 2048 vf5_16)
    exact AllOk_join h (checkBlocks_allOk 35 34816 1904 vf5_17)
  exact checkValidF5_sound (orbRay_lt64 i) (hall i (Nat.zero_le i) hi)

theorem orbQ14_eq_toQ14Fast {i : Nat} (hi : i < 36720) : orbQ14 i = toQ14Fast (orbRay i) := by
  have h := orbQ14_all_ok i (Nat.zero_le i) hi
  dsimp only [checkQ14Stream] at h
  exact Nat.eq_of_beq_eq_true h

theorem orbQ14_valid_all {i : Nat} (hi : i < 36720) : ValidF5Word (orbQ14 i) := by
  rw [orbQ14_eq_toQ14Fast hi]
  exact (toQ14Fast_nib (orbRay_valid_all hi)).1

-- ============================================================================
-- 2. CHART-TO-ORBIT BIJECTION (`rayCoord_rawWord_eq`, `stabilizerState4_in_orbRay`)
-- ============================================================================

private theorem nib_eq_nibFast (m x : Nat) : nib m x = nibFast m x := by
  dsimp only [nib, nibFast]
  change (m >>> (4 * x)) % 16 = (m >>> (4 * x)) &&& 15
  exact (land_15_eq_mod16 _).symm

private def chartRawMaskOk (rows : List Nat) (off : Nat) : Bool :=
  let sup := chartSupport rows off
  let lin := chartLinMasks rows off
  let quad := chartQuadMasks rows off
  let linR := (List.range rows.length).map fun j =>
    supportMask rows off ((List.range (2 ^ rows.length)).filter fun y => (y >>> j) % 2 == 1)
  let quadR := linR.zipIdx.flatMap fun (l, j) => (linR.take j).map (l &&& ·)
  decide (linR = lin) && decide (quadR = quad) &&
  mask16Bool sup &&
  lin.all (fun m => mask16Bool m && (m &&& sup == m)) &&
  quad.all (fun m => mask16Bool m && (m &&& sup == m))

private theorem all_charts_raw_ok : charts.all (fun (r, o) => chartRawMaskOk r o) = true := by
  decide

private theorem isMask16_and' {a b : Nat} (ha : isMask16 a) : isMask16 (a &&& b) := by
  refine ⟨Nat.lt_of_le_of_lt Nat.and_le_left ha.1, fun x => ?_⟩
  rw [nib_eq_nibFast]; change nibFast (Nat.land a b) x.val ≤ 1; rw [nibFast_land]
  have hax : nibFast a x.val ≤ 1 := by rw [← nib_eq_nibFast]; exact ha.2 x
  have h1 : Nat.land (nibFast a x.val) (nibFast b x.val) ≤ nibFast a x.val := Nat.and_le_left
  omega

private theorem isMask16_xor' {a b : Nat} (ha : isMask16 a) (hb : isMask16 b) : isMask16 (a ^^^ b) := by
  refine ⟨Nat.xor_lt_two_pow ha.1 hb.1, fun x => ?_⟩
  rw [nib_eq_nibFast]; change nibFast (Nat.xor a b) x.val ≤ 1; rw [nibFast_xor]
  have h1 : nibFast a x.val ≤ 1 := by rw [← nib_eq_nibFast]; exact ha.2 x
  have h2 : nibFast b x.val ≤ 1 := by rw [← nib_eq_nibFast]; exact hb.2 x
  have hch : ∀ u v : Fin 2, Nat.xor u.val v.val ≤ 1 := by decide
  exact hch ⟨_, Nat.lt_succ_of_le h1⟩ ⟨_, Nat.lt_succ_of_le h2⟩

private theorem applyPhaseC_raw_spec {sup lo hi m c : Nat}
    (hlo : isMask16 lo) (hhi : isMask16 hi)
    (hloS : lo &&& sup = lo) (hhiS : hi &&& sup = hi)
    (hm : isMask16 m) (hmS : m &&& sup = m) (hc : c < 4) :
    let p := applyPhaseC c lo hi m
    isMask16 p.1 ∧ isMask16 p.2 ∧ (p.1 &&& sup = p.1) ∧ (p.2 &&& sup = p.2) ∧
    ∀ x : Fin 16, (nib p.1 x.val + 2 * nib p.2 x.val) % 4 =
      (nib lo x.val + 2 * nib hi x.val + c * nib m x.val) % 4 := by
  have sub_xor : ∀ u v : Nat, u &&& sup = u → v &&& sup = v → (u ^^^ v) &&& sup = u ^^^ v := by
    intro u v hu hv; apply Nat.eq_of_testBit_eq; intro k
    have h1 := congrArg (fun z => z.testBit k) hu
    have h2 := congrArg (fun z => z.testBit k) hv
    simp only [Nat.testBit_and, Nat.testBit_xor] at h1 h2 ⊢
    cases hsk : sup.testBit k with
    | true => simp
    | false =>
      rw [hsk, Bool.and_false] at h1 h2
      rw [← h1, ← h2]; rfl
  have sub_and : ∀ u v : Nat, u &&& sup = u → (u &&& v) &&& sup = u &&& v := by
    intro u v hu; apply Nat.eq_of_testBit_eq; intro k
    have h1 := congrArg (fun z => z.testBit k) hu
    simp only [Nat.testBit_and] at h1 ⊢
    cases hsk : sup.testBit k with
    | true => simp
    | false =>
      rw [hsk, Bool.and_false] at h1
      rw [← h1]; rfl
  have hc0 : ∀ l h b : Fin 2, (l.val + 2 * h.val) % 4 = (l.val + 2 * h.val + 0 * b.val) % 4 := by decide
  have hc1 : ∀ l h b : Fin 2, ((l.val ^^^ b.val) + 2 * (h.val ^^^ (l.val &&& b.val))) % 4 = (l.val + 2 * h.val + 1 * b.val) % 4 := by decide
  have hc2 : ∀ l h b : Fin 2, (l.val + 2 * (h.val ^^^ b.val)) % 4 = (l.val + 2 * h.val + 2 * b.val) % 4 := by decide
  have hc3 : ∀ l h b : Fin 2, ((l.val ^^^ b.val) + 2 * ((h.val ^^^ (l.val &&& b.val)) ^^^ b.val)) % 4 = (l.val + 2 * h.val + 3 * b.val) % 4 := by decide
  have hc4 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hc4 with rfl | rfl | rfl | rfl
  · refine ⟨hlo, hhi, hloS, hhiS, fun x => hc0 ⟨_, Nat.lt_succ_of_le (hlo.2 x)⟩ ⟨_, Nat.lt_succ_of_le (hhi.2 x)⟩ ⟨_, Nat.lt_succ_of_le (hm.2 x)⟩⟩
  · refine ⟨isMask16_xor' hlo hm, isMask16_xor' hhi (isMask16_and' hlo),
      sub_xor _ _ hloS hmS, sub_xor _ _ hhiS (sub_and _ _ hloS), fun x => ?_⟩
    change (nib (lo ^^^ m) x.val + 2 * nib (hi ^^^ (lo &&& m)) x.val) % 4 = _
    have hnx : ∀ u v, nib (u ^^^ v) x.val = nib u x.val ^^^ nib v x.val := fun u v => by
      rw [nib_eq_nibFast, nib_eq_nibFast, nib_eq_nibFast]; exact nibFast_xor u v x.val
    have hna : ∀ u v, nib (u &&& v) x.val = nib u x.val &&& nib v x.val := fun u v => by
      rw [nib_eq_nibFast, nib_eq_nibFast, nib_eq_nibFast]; exact nibFast_land u v x.val
    rw [hnx, hnx, hna]
    exact hc1 ⟨_, Nat.lt_succ_of_le (hlo.2 x)⟩ ⟨_, Nat.lt_succ_of_le (hhi.2 x)⟩ ⟨_, Nat.lt_succ_of_le (hm.2 x)⟩
  · refine ⟨hlo, isMask16_xor' hhi hm, hloS, sub_xor _ _ hhiS hmS, fun x => ?_⟩
    change (nib lo x.val + 2 * nib (hi ^^^ m) x.val) % 4 = _
    have hnx : ∀ u v, nib (u ^^^ v) x.val = nib u x.val ^^^ nib v x.val := fun u v => by
      rw [nib_eq_nibFast, nib_eq_nibFast, nib_eq_nibFast]; exact nibFast_xor u v x.val
    rw [hnx]
    exact hc2 ⟨_, Nat.lt_succ_of_le (hlo.2 x)⟩ ⟨_, Nat.lt_succ_of_le (hhi.2 x)⟩ ⟨_, Nat.lt_succ_of_le (hm.2 x)⟩
  · refine ⟨isMask16_xor' hlo hm, isMask16_xor' (isMask16_xor' hhi (isMask16_and' hlo)) hm,
      sub_xor _ _ hloS hmS, sub_xor _ _ (sub_xor _ _ hhiS (sub_and _ _ hloS)) hmS, fun x => ?_⟩
    change (nib (lo ^^^ m) x.val + 2 * nib ((hi ^^^ (lo &&& m)) ^^^ m) x.val) % 4 = _
    have hnx : ∀ u v, nib (u ^^^ v) x.val = nib u x.val ^^^ nib v x.val := fun u v => by
      rw [nib_eq_nibFast, nib_eq_nibFast, nib_eq_nibFast]; exact nibFast_xor u v x.val
    have hna : ∀ u v, nib (u &&& v) x.val = nib u x.val &&& nib v x.val := fun u v => by
      rw [nib_eq_nibFast, nib_eq_nibFast, nib_eq_nibFast]; exact nibFast_land u v x.val
    rw [hnx, hnx, hnx, hna]
    exact hc3 ⟨_, Nat.lt_succ_of_le (hlo.2 x)⟩ ⟨_, Nat.lt_succ_of_le (hhi.2 x)⟩ ⟨_, Nat.lt_succ_of_le (hm.2 x)⟩

private theorem evalQ_raw_spec {sup lo hi : Nat} (qs bs : List Nat)
    (hhi : isMask16 hi) (hhiS : hi &&& sup = hi)
    (hqs : ∀ q ∈ qs, isMask16 q ∧ q &&& sup = q)
    (hlen : bs.length = qs.length) (hb : ∀ b ∈ bs, b < 2) :
    let hiF := evalQ hi qs bs
    isMask16 hiF ∧ (hiF &&& sup = hiF) ∧
    ∀ x : Fin 16, (nib lo x.val + 2 * nib hiF x.val) % 4 =
      (nib lo x.val + 2 * nib hi x.val + 2 * maskDot qs bs x.val) % 4 := by
  induction qs generalizing hi bs with
  | nil =>
    cases bs with
    | nil => refine ⟨hhi, hhiS, fun x => by dsimp only [evalQ, maskDot]; omega⟩
    | cons _ _ => simp only [List.length] at hlen; exact False.elim (by omega)
  | cons q qs ih =>
    cases bs with
    | nil => simp only [List.length] at hlen; exact False.elim (by omega)
    | cons b bs =>
      have hlen' : bs.length = qs.length := by simp only [List.length] at hlen; omega
      have hb0 : b < 2 := hb b (List.mem_cons_self ..)
      have hb' : ∀ y ∈ bs, y < 2 := fun y hy => hb y (List.mem_cons_of_mem _ hy)
      obtain ⟨hqm, hqS⟩ := hqs q (List.mem_cons_self ..)
      have hqs' : ∀ y ∈ qs, isMask16 y ∧ y &&& sup = y := fun y hy => hqs y (List.mem_cons_of_mem _ hy)
      have hsub : (hi ^^^ q) &&& sup = hi ^^^ q := by
        apply Nat.eq_of_testBit_eq; intro k
        have h1 := congrArg (fun z => z.testBit k) hhiS
        have h2 := congrArg (fun z => z.testBit k) hqS
        simp only [Nat.testBit_and, Nat.testBit_xor] at h1 h2 ⊢
        cases hsk : sup.testBit k with
        | true => simp
        | false =>
          rw [hsk, Bool.and_false] at h1 h2
          rw [← h1, ← h2]; rfl
      have hb2 : b = 0 ∨ b = 1 := by omega
      rcases hb2 with rfl | rfl
      · obtain ⟨hm1, hs1, hp1⟩ := ih bs hhi hhiS hqs' hlen' hb'
        refine ⟨hm1, hs1, fun x => ?_⟩
        dsimp only [evalQ, maskDot]
        simp only [show (0 == 1) = false by decide, Bool.false_eq_true, ite_false]
        rw [hp1 x]; omega
      · obtain ⟨hm1, hs1, hp1⟩ := ih bs (isMask16_xor' hhi hqm) hsub hqs' hlen' hb'
        refine ⟨hm1, hs1, fun x => ?_⟩
        dsimp only [evalQ, maskDot]
        simp only [show (1 == 1) = true by decide, ite_true]
        rw [hp1 x]
        have hnx : nib (hi ^^^ q) x.val = Nat.xor (nib hi x.val) (nib q x.val) := by
          rw [nib_eq_nibFast, nib_eq_nibFast, nib_eq_nibFast]; exact nibFast_xor hi q x.val
        rw [hnx]
        have hch : ∀ u v : Fin 2, (2 * Nat.xor u.val v.val) % 4 = (2 * u.val + 2 * v.val) % 4 := by decide
        have h2 := hch ⟨_, Nat.lt_succ_of_le (hhi.2 x)⟩ ⟨_, Nat.lt_succ_of_le (hqm.2 x)⟩
        dsimp only at h2
        omega

private theorem evalL_raw_spec {sup lo hi : Nat} (ls cs : List Nat)
    (hlo : isMask16 lo) (hhi : isMask16 hi)
    (hloS : lo &&& sup = lo) (hhiS : hi &&& sup = hi)
    (hls : ∀ m ∈ ls, isMask16 m ∧ m &&& sup = m)
    (hlen : cs.length = ls.length) (hc : ∀ c ∈ cs, c < 4) :
    let p := evalL lo hi ls cs
    isMask16 p.1 ∧ isMask16 p.2 ∧ (p.1 &&& sup = p.1) ∧ (p.2 &&& sup = p.2) ∧
    ∀ x : Fin 16, (nib p.1 x.val + 2 * nib p.2 x.val) % 4 =
      (nib lo x.val + 2 * nib hi x.val + maskDot ls cs x.val) % 4 := by
  induction ls generalizing lo hi cs with
  | nil =>
    cases cs with
    | nil => refine ⟨hlo, hhi, hloS, hhiS, fun x => by dsimp only [evalL, maskDot]; omega⟩
    | cons _ _ => simp only [List.length] at hlen; exact False.elim (by omega)
  | cons m ms ih =>
    cases cs with
    | nil => simp only [List.length] at hlen; exact False.elim (by omega)
    | cons c cs =>
      have hlen' : cs.length = ms.length := by simp only [List.length] at hlen; omega
      have hc0 : c < 4 := hc c (List.mem_cons_self ..)
      have hc' : ∀ y ∈ cs, y < 4 := fun y hy => hc y (List.mem_cons_of_mem _ hy)
      obtain ⟨hmm, hmS⟩ := hls m (List.mem_cons_self ..)
      have hls' : ∀ y ∈ ms, isMask16 y ∧ y &&& sup = y := fun y hy => hls y (List.mem_cons_of_mem _ hy)
      obtain ⟨hl1, hh1, hl1S, hh1S, hph1⟩ := applyPhaseC_raw_spec hlo hhi hloS hhiS hmm hmS hc0
      obtain ⟨hl2, hh2, hl2S, hh2S, hph2⟩ := ih cs hl1 hh1 hl1S hh1S hls' hlen' hc'
      refine ⟨hl2, hh2, hl2S, hh2S, fun x => ?_⟩
      dsimp only [evalL, maskDot]
      have a := hph2 x; have b := hph1 x; omega

private theorem le_ones_of_le1_aux : ∀ k u, u < 16 ^ k → (∀ x < k, nibFast u x ≤ 1) →
    u * 15 + 1 ≤ 16 ^ k := by
  intro k; induction k with
  | zero => intro u hu _; simp only [Nat.pow_zero] at hu ⊢; omega
  | succ k ih =>
    intro u hu hle
    have hdiv_lt : u / 16 < 16 ^ k := by rw [Nat.pow_succ] at hu; omega
    have hdiv_le : ∀ x < k, nibFast (u / 16) x ≤ 1 := fun x hx => by
      rw [nibFast_eq, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      have := hle (x + 1) (by omega)
      rwa [nibFast_eq] at this
    have h0 : u % 16 ≤ 1 := by
      have := hle 0 (by omega); rwa [nibFast_eq, Nat.pow_zero, Nat.div_one] at this
    have hih := ih (u / 16) hdiv_lt hdiv_le
    rw [Nat.pow_succ]
    omega

private theorem le_ones_of_le1 {u : Nat} (hu : u < 2 ^ 64) (hle : ∀ x, nibFast u x ≤ 1) :
    u ≤ ones := by
  have h16 : (16 ^ 16 : Nat) = 2 ^ 64 := by decide
  have h := le_ones_of_le1_aux 16 u (h16 ▸ hu) (fun x _ => hle x)
  have ho : ones * 15 + 1 = 16 ^ 16 := by decide
  omega

private theorem rawWordFromMasks_sound {sup lo hi : Nat}
    (hsup : isMask16 sup) (hlo : isMask16 lo) (hhi : isMask16 hi)
    (hloS : lo &&& sup = lo) (hhiS : hi &&& sup = hi) :
    ValidF5Word (rawWordFromMasks sup lo hi) ∧
    ∀ x : Fin 16, wordToZi (rawWordFromMasks sup lo hi) x = decodeMaskZi sup lo hi x := by
  have hones_nib : ∀ x, nibFast ones x = if x < 16 then 1 else 0 := fun x => by
    have hfin : ∀ y : Fin 16, nibFast ones y.val = 1 := by decide
    rcases Decidable.em (x < 16) with hx | hx
    · simp only [hx, ite_true]; exact hfin ⟨x, hx⟩
    · simp only [hx, ite_false]; exact nibFast_ge16 (by decide) (Nat.le_of_not_lt hx)
  let a := Nat.xor sup (Nat.lor lo hi)
  let b := Nat.land lo (Nat.xor ones hi)
  let c := Nat.land hi (Nat.xor ones lo)
  let d := Nat.land lo hi
  have hsub : ∀ x : Fin 16, nibFast lo x.val ≤ nibFast sup x.val ∧ nibFast hi x.val ≤ nibFast sup x.val := fun x => by
    have h1 : nibFast (Nat.land lo sup) x.val = nibFast lo x.val := congrArg (fun z => nibFast z x.val) hloS
    have h2 : nibFast (Nat.land hi sup) x.val = nibFast hi x.val := congrArg (fun z => nibFast z x.val) hhiS
    rw [nibFast_land] at h1 h2
    have hle1 : Nat.land (nibFast lo x.val) (nibFast sup x.val) ≤ nibFast sup x.val := Nat.and_le_right
    have hle2 : Nat.land (nibFast hi x.val) (nibFast sup x.val) ≤ nibFast sup x.val := Nat.and_le_right
    exact ⟨by omega, by omega⟩
  have ha64 : a < 2 ^ 64 := Nat.xor_lt_two_pow hsup.1 (Nat.or_lt_two_pow hlo.1 hhi.1)
  have hb64 : b < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left hlo.1
  have hc64 : c < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left hhi.1
  have hd64 : d < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left hlo.1
  have habcd_le1 : ∀ x, nibFast a x ≤ 1 ∧ nibFast b x ≤ 1 ∧ nibFast c x ≤ 1 ∧ nibFast d x ≤ 1 := fun x => by
    rcases Decidable.em (x < 16) with hx | hx
    · have hs := hsup.2 ⟨x, hx⟩; have hl := hlo.2 ⟨x, hx⟩; have hh := hhi.2 ⟨x, hx⟩
      rw [nib_eq_nibFast] at hs hl hh
      dsimp only [a, b, c, d]
      rw [nibFast_xor, nibFast_lor, nibFast_land, nibFast_xor, nibFast_land, nibFast_xor, nibFast_land, hones_nib x]
      simp only [hx, ite_true]
      have hch : ∀ s l h : Fin 2,
          Nat.xor s.val (Nat.lor l.val h.val) ≤ 1 ∧
          Nat.land l.val (Nat.xor 1 h.val) ≤ 1 ∧
          Nat.land h.val (Nat.xor 1 l.val) ≤ 1 ∧
          Nat.land l.val h.val ≤ 1 := by decide
      exact hch ⟨_, Nat.lt_succ_of_le hs⟩ ⟨_, Nat.lt_succ_of_le hl⟩ ⟨_, Nat.lt_succ_of_le hh⟩
    · have hge := Nat.le_of_not_lt hx
      rw [nibFast_ge16 ha64 hge, nibFast_ge16 hb64 hge, nibFast_ge16 hc64 hge, nibFast_ge16 hd64 hge]; decide
  have h2b := nibFast_mul_small (c := 2) (a := b) (fun x => by have := (habcd_le1 x).2.1; omega)
  have h4c := nibFast_mul_small (c := 4) (a := c) (fun x => by have := (habcd_le1 x).2.2.1; omega)
  have h3d := nibFast_mul_small (c := 3) (a := d) (fun x => by have := (habcd_le1 x).2.2.2; omega)
  have hcd_nc : ∀ x, nibFast (4 * c) x + nibFast (3 * d) x < 16 := fun x => by
    rw [h4c x, h3d x]; have := (habcd_le1 x).2.2.1; have := (habcd_le1 x).2.2.2; omega
  have hcd := nibFast_add_nocarry hcd_nc
  have hbcd_nc : ∀ x, nibFast (2 * b) x + nibFast (4 * c + 3 * d) x < 16 := fun x => by
    rw [h2b x, hcd x, h4c x, h3d x]; have := habcd_le1 x; omega
  have hbcd := nibFast_add_nocarry hbcd_nc
  have habcd_nc : ∀ x, nibFast a x + nibFast (2 * b + (4 * c + 3 * d)) x < 16 := fun x => by
    rw [hbcd x, h2b x, hcd x, h4c x, h3d x]; have := habcd_le1 x; omega
  have habcd := nibFast_add_nocarry habcd_nc
  have ha_o := le_ones_of_le1 ha64 (fun x => (habcd_le1 x).1)
  have hb_o := le_ones_of_le1 hb64 (fun x => (habcd_le1 x).2.1)
  have hc_o := le_ones_of_le1 hc64 (fun x => (habcd_le1 x).2.2.1)
  have hd_o := le_ones_of_le1 hd64 (fun x => (habcd_le1 x).2.2.2)
  have h10o : 10 * ones < 2 ^ 64 := by decide
  have htot64 : a + (2 * b + (4 * c + 3 * d)) < 2 ^ 64 := by omega
  have hch_lt5 : ∀ s l h : Fin 2, l.val ≤ s.val → h.val ≤ s.val →
      Nat.xor s.val (Nat.lor l.val h.val) +
        (2 * Nat.land l.val (Nat.xor 1 h.val) +
         (4 * Nat.land h.val (Nat.xor 1 l.val) + 3 * Nat.land l.val h.val)) < 5 := by decide
  have hch_zi : ∀ s l h : Fin 2, l.val ≤ s.val → h.val ≤ s.val →
      ziOfF5 (Nat.xor s.val (Nat.lor l.val h.val) +
        (2 * Nat.land l.val (Nat.xor 1 h.val) +
         (4 * Nat.land h.val (Nat.xor 1 l.val) + 3 * Nat.land l.val h.val))) =
      if s.val == 1 then iPow (l.val + 2 * h.val) else 0 := by decide
  refine ⟨⟨htot64, fun x hx => ?_⟩, fun x => ?_⟩
  · change nibFast (a + (2 * b + (4 * c + 3 * d))) x < 5
    rw [habcd x, hbcd x, hcd x, h2b x, h4c x, h3d x]
    dsimp only [a, b, c, d]
    rw [nibFast_xor, nibFast_lor, nibFast_land, nibFast_xor, nibFast_land, nibFast_xor, nibFast_land, hones_nib x]
    simp only [hx, ite_true]
    have hs := hsup.2 ⟨x, hx⟩; have hl := hlo.2 ⟨x, hx⟩; have hh := hhi.2 ⟨x, hx⟩
    rw [nib_eq_nibFast] at hs hl hh
    obtain ⟨hlle, hhle⟩ := hsub ⟨x, hx⟩
    exact hch_lt5 ⟨_, Nat.lt_succ_of_le hs⟩ ⟨_, Nat.lt_succ_of_le hl⟩ ⟨_, Nat.lt_succ_of_le hh⟩ hlle hhle
  · dsimp only [wordToZi, decodeMaskZi]
    change ziOfF5 (nibFast (a + (2 * b + (4 * c + 3 * d))) x.val) = _
    rw [habcd x.val, hbcd x.val, hcd x.val, h2b x.val, h4c x.val, h3d x.val]
    dsimp only [a, b, c, d]
    rw [nibFast_xor, nibFast_lor, nibFast_land, nibFast_xor, nibFast_land, nibFast_xor, nibFast_land, hones_nib x.val]
    simp only [x.isLt, ite_true, nib_eq_nibFast]
    have hs := hsup.2 x; have hl := hlo.2 x; have hh := hhi.2 x
    rw [nib_eq_nibFast] at hs hl hh
    obtain ⟨hlle, hhle⟩ := hsub x
    exact hch_zi ⟨_, Nat.lt_succ_of_le hs⟩ ⟨_, Nat.lt_succ_of_le hl⟩ ⟨_, Nat.lt_succ_of_le hh⟩ hlle hhle

private theorem getElem?_append_left'' {α : Type} (l1 l2 : List α) (i : Nat) (h : i < l1.length) :
    (l1 ++ l2)[i]? = l1[i]? := by
  induction l1 generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i h)
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ h)

private theorem getElem?_append_right'' {α : Type} (l1 l2 : List α) (i : Nat) (h : l1.length ≤ i) :
    (l1 ++ l2)[i]? = l2[i - l1.length]? := by
  induction l1 generalizing i with
  | nil => simp
  | cons a as ih =>
    cases i with
    | zero => simp only [List.length] at h; exact False.elim (by omega)
    | succ i' =>
      simp only [List.length] at h ⊢
      have hsub : i' + 1 - (as.length + 1) = i' - as.length := by omega
      rw [hsub]; exact ih i' (by omega)

private theorem enumerateRawQ_length (sup lo : Nat) (qs : List Nat) (hi : Nat) :
    (enumerateRawQ sup lo qs hi).length = 2 ^ qs.length := by
  induction qs generalizing hi with
  | nil => rfl
  | cons q qs ih =>
    dsimp only [enumerateRawQ, List.length]; rw [List.length_append, ih, ih, Nat.pow_succ]; omega

private theorem enumerateRawL_length (sup : Nat) (qs ls : List Nat) (lo hi : Nat) :
    (enumerateRawL sup qs ls lo hi).length = 4 ^ ls.length * 2 ^ qs.length := by
  induction ls generalizing lo hi with
  | nil => dsimp only [enumerateRawL, List.length]; rw [enumerateRawQ_length, Nat.pow_zero, Nat.one_mul]
  | cons m ms ih =>
    dsimp only [enumerateRawL, List.length]
    simp only [List.length_append, ih, Nat.pow_succ]; rw [Nat.mul_right_comm]; omega

private theorem offQ_lt' (qs bs : List Nat) (hlen : bs.length = qs.length) (hb : ∀ b ∈ bs, b < 2) :
    offQ qs bs < 2 ^ qs.length := by
  induction qs generalizing bs with
  | nil =>
    cases bs with | nil => dsimp only [offQ, List.length]; decide | cons _ _ => simp only [List.length] at hlen; omega
  | cons q qs ih =>
    cases bs with
    | nil => simp only [List.length] at hlen; omega
    | cons b bs =>
      have hbl : bs.length = qs.length := by simp only [List.length] at hlen; omega
      have hb0 : b < 2 := hb b (List.mem_cons_self ..)
      have hbt := ih bs hbl (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      dsimp only [offQ, List.length]; rw [Nat.pow_succ]
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> omega

private theorem offL_lt' (qlen : Nat) (ls cs : List Nat) (oq : Nat)
    (hlen : cs.length = ls.length) (hc : ∀ c ∈ cs, c < 4) (hoq : oq < 2 ^ qlen) :
    offL qlen ls cs oq < 4 ^ ls.length * 2 ^ qlen := by
  induction ls generalizing cs with
  | nil =>
    cases cs with
    | nil => dsimp only [offL, List.length]; rw [Nat.pow_zero, Nat.one_mul]; exact hoq
    | cons _ _ => simp only [List.length] at hlen; omega
  | cons m ms ih =>
    cases cs with
    | nil => simp only [List.length] at hlen; omega
    | cons c cs =>
      have hcl : cs.length = ms.length := by simp only [List.length] at hlen; omega
      have hc0 : c < 4 := hc c (List.mem_cons_self ..)
      have htail := ih cs hcl (fun x hx => hc x (List.mem_cons_of_mem _ hx))
      dsimp only [offL, List.length]; rw [Nat.pow_succ, Nat.mul_right_comm]
      have hle : (c + 1) * (4 ^ ms.length * 2 ^ qlen) ≤ 4 * (4 ^ ms.length * 2 ^ qlen) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hle; omega

private theorem enumerateRawQ_hit (sup lo : Nat) (qs : List Nat) (hi : Nat) (bs : List Nat)
    (hlen : bs.length = qs.length) (hb : ∀ b ∈ bs, b < 2) :
    (enumerateRawQ sup lo qs hi)[offQ qs bs]? = some (rawWordFromMasks sup lo (evalQ hi qs bs)) := by
  induction qs generalizing hi bs with
  | nil => cases bs with | nil => rfl | cons _ _ => simp only [List.length] at hlen; omega
  | cons q qs ih =>
    cases bs with
    | nil => simp only [List.length] at hlen; omega
    | cons b bs =>
      have hbl : bs.length = qs.length := by simp only [List.length] at hlen; omega
      have hb0 : b < 2 := hb b (List.mem_cons_self ..)
      have hb' : ∀ x ∈ bs, x < 2 := fun x hx => hb x (List.mem_cons_of_mem _ hx)
      have hlt := offQ_lt' qs bs hbl hb'
      dsimp only [enumerateRawQ, offQ, evalQ]
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · simp only [Nat.zero_mul, Nat.zero_add]
        rw [getElem?_append_left'' _ _ _ (by rw [enumerateRawQ_length]; exact hlt)]
        exact ih hi bs hbl hb'
      · simp only [Nat.one_mul]
        rw [getElem?_append_right'' _ _ _ (by rw [enumerateRawQ_length]; exact Nat.le_add_right _ _),
            enumerateRawQ_length, Nat.add_sub_cancel_left]
        exact ih (hi ^^^ q) bs hbl hb'

private theorem enumerateRawL_hit (sup : Nat) (qs ls : List Nat) (lo hi : Nat) (cs bs : List Nat)
    (hcl : cs.length = ls.length) (hbl : bs.length = qs.length)
    (hc : ∀ c ∈ cs, c < 4) (hb : ∀ b ∈ bs, b < 2) :
    (enumerateRawL sup qs ls lo hi)[offL qs.length ls cs (offQ qs bs)]? =
    let p := evalL lo hi ls cs
    some (rawWordFromMasks sup p.1 (evalQ p.2 qs bs)) := by
  induction ls generalizing lo hi cs with
  | nil =>
    cases cs with
    | nil => dsimp only [enumerateRawL, offL, evalL]; exact enumerateRawQ_hit sup lo qs hi bs hbl hb
    | cons _ _ => simp only [List.length] at hcl; exact False.elim (by omega)
  | cons m ms ih =>
    cases cs with
    | nil => simp only [List.length] at hcl; omega
    | cons c cs =>
      have hcl' : cs.length = ms.length := by simp only [List.length] at hcl; omega
      have hc0 : c < 4 := hc c (List.mem_cons_self ..)
      have hc' : ∀ x ∈ cs, x < 4 := fun x hx => hc x (List.mem_cons_of_mem _ hx)
      have hlt := offL_lt' qs.length ms cs (offQ qs bs) hcl' hc' (offQ_lt' qs bs hbl hb)
      let B := 4 ^ ms.length * 2 ^ qs.length
      have hlenE : ∀ l h, (enumerateRawL sup qs ms l h).length = B := fun l h => enumerateRawL_length sup qs ms l h
      dsimp only [enumerateRawL, offL, evalL]
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.zero_add]
        rw [getElem?_append_left'' _ _ _ (by simp only [List.length_append, hlenE]; omega),
            getElem?_append_left'' _ _ _ (by simp only [List.length_append, hlenE]; omega),
            getElem?_append_left'' _ _ _ (by rw [hlenE]; exact hlt)]
        exact ih lo hi cs hcl' hc'
      · simp only [Nat.one_mul]
        rw [getElem?_append_left'' _ _ _ (by simp only [List.length_append, hlenE]; omega),
            getElem?_append_left'' _ _ _ (by simp only [List.length_append, hlenE]; omega),
            getElem?_append_right'' _ _ _ (by rw [hlenE]; exact Nat.le_add_right _ _),
            hlenE, Nat.add_sub_cancel_left]
        exact ih (phaseShift lo hi m).1 (phaseShift lo hi m).2 cs hcl' hc'
      · rw [getElem?_append_left'' _ _ _ (by simp only [List.length_append, hlenE]; omega),
            getElem?_append_right'' _ _ _ (by simp only [List.length_append, hlenE]; omega)]
        have hsub : 2 * B + offL qs.length ms cs (offQ qs bs) - ((enumerateRawL sup qs ms lo hi).length + (enumerateRawL sup qs ms (phaseShift lo hi m).1 (phaseShift lo hi m).2).length) = offL qs.length ms cs (offQ qs bs) := by
          rw [hlenE, hlenE]; omega
        rw [List.length_append, hsub]
        exact ih lo (hi ^^^ m) cs hcl' hc'
      · rw [getElem?_append_right'' _ _ _ (by simp only [List.length_append, hlenE]; omega)]
        rw [List.length_append, List.length_append, hlenE, hlenE, hlenE]
        have hsub : 3 * B + offL qs.length ms cs (offQ qs bs) - (B + B + B) = offL qs.length ms cs (offQ qs bs) := by omega
        dsimp only [B] at hsub
        rw [hsub]
        exact ih (phaseShift lo hi m).1 ((phaseShift lo hi m).2 ^^^ m) cs hcl' hc'

private theorem chartRawWords_len_eq {rows : List Nat} {off : Nat} (hmem : (rows, off) ∈ charts) :
    (chartRawWords rows off).length = (chartKeys rows off).length := by
  have hok := List.all_eq_true.mp all_charts_raw_ok (rows, off) hmem
  dsimp only [chartRawMaskOk] at hok
  obtain ⟨h1234, _⟩ := Bool.and_eq_true_iff.mp hok
  obtain ⟨h123, _⟩ := Bool.and_eq_true_iff.mp h1234
  obtain ⟨h12, _⟩ := Bool.and_eq_true_iff.mp h123
  obtain ⟨hlin_b, hquad_b⟩ := Bool.and_eq_true_iff.mp h12
  have hlin_eq : ((List.range rows.length).map fun j =>
      supportMask rows off ((List.range (2 ^ rows.length)).filter fun y => (y >>> j) % 2 == 1)) =
      chartLinMasks rows off := of_decide_eq_true hlin_b
  have hquad_eq : (((List.range rows.length).map fun j =>
      supportMask rows off ((List.range (2 ^ rows.length)).filter fun y => (y >>> j) % 2 == 1)).zipIdx.flatMap
      fun (l, j) => (((List.range rows.length).map fun j =>
        supportMask rows off ((List.range (2 ^ rows.length)).filter fun y => (y >>> j) % 2 == 1)).take j).map (l &&& ·)) =
      chartQuadMasks rows off := of_decide_eq_true hquad_b
  dsimp only [chartRawWords, chartKeys]
  rw [hquad_eq, hlin_eq, enumerateRawL_length]
  have hlenQ : ∀ (sup lo : Nat) (qs : List Nat) (hi : Nat), (enumerateQ sup lo qs hi).length = 2 ^ qs.length := by
    intro sup lo qs; induction qs with
    | nil => intro _; rfl
    | cons q qs ih => intro hi; dsimp only [enumerateQ, List.length]; rw [List.length_append, ih, ih, Nat.pow_succ]; omega
  have hlenL : ∀ (sup : Nat) (qs ls : List Nat) (lo hi : Nat), (enumerateL sup qs ls lo hi).length = 4 ^ ls.length * 2 ^ qs.length := by
    intro sup qs ls; induction ls with
    | nil => intro lo hi; dsimp only [enumerateL, List.length]; rw [hlenQ, Nat.pow_zero, Nat.one_mul]
    | cons m ms ih => intro lo hi; dsimp only [enumerateL, List.length]; simp only [List.length_append, ih, Nat.pow_succ]; rw [Nat.mul_right_comm]; omega
  rw [hlenL]; rfl

private theorem flatMap_raw_at (cs : List (List Nat × Nat))
    (hall : ∀ p ∈ cs, p ∈ charts) (i off_in : Nat)
    (rows : List Nat) (off : Nat)
    (hi : cs[i]? = some (rows, off)) (hoff : off_in < (chartRawWords rows off).length) :
    (cs.flatMap (fun (r, o) => chartRawWords r o))[chartPrefixLen cs i + off_in]? =
    (chartRawWords rows off)[off_in]? := by
  induction cs generalizing i with
  | nil => cases i <;> cases hi
  | cons p rest ih =>
    rcases p with ⟨r0, o0⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero] at hi; cases Option.some.inj hi
      dsimp only [chartPrefixLen]; rw [List.flatMap_cons, Nat.zero_add, getElem?_append_left'' _ _ _ hoff]
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hi
      dsimp only [chartPrefixLen]; rw [List.flatMap_cons, Nat.add_assoc,
          ← chartRawWords_len_eq (hall (r0, o0) (List.mem_cons_self ..)),
          getElem?_append_right'' _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih (fun q hq => hall q (List.mem_cons_of_mem _ hq)) i' hi

theorem rayCoord_rawWord_eq (rc : RayCoord) :
    ∃ w : Nat, allChartRawWords[rc.idx]? = some w ∧ ValidF5Word w ∧
      ∀ x : Fin 16, wordToZi w x = rc.vec x := by
  have hmem : (rc.rows, rc.off) ∈ charts := by
    have hget : ∀ {α : Type} (l : List α) (i : Nat) (a : α), l[i]? = some a → a ∈ l := by
      intro α l; induction l with
      | nil => intro i a h; cases i <;> cases h
      | cons x xs ih =>
        intro i a h; cases i with
        | zero => simp only [List.getElem?_cons_zero] at h; rw [Option.some.inj h]; exact List.mem_cons_self ..
        | succ i' => exact List.mem_cons_of_mem _ (ih i' a h)
    exact hget charts rc.cIdx (rc.rows, rc.off) rc.hc
  have hok := List.all_eq_true.mp all_charts_raw_ok (rc.rows, rc.off) hmem
  dsimp only [chartRawMaskOk] at hok
  obtain ⟨h1234, hquad_all⟩ := Bool.and_eq_true_iff.mp hok
  obtain ⟨h123, hlin_all⟩ := Bool.and_eq_true_iff.mp h1234
  obtain ⟨h12, hsup_b⟩ := Bool.and_eq_true_iff.mp h123
  obtain ⟨hlin_b, hquad_b⟩ := Bool.and_eq_true_iff.mp h12
  have hlin_eq : ((List.range rc.rows.length).map fun j =>
      supportMask rc.rows rc.off ((List.range (2 ^ rc.rows.length)).filter fun y => (y >>> j) % 2 == 1)) =
      chartLinMasks rc.rows rc.off := of_decide_eq_true hlin_b
  have hquad_eq : (((List.range rc.rows.length).map fun j =>
      supportMask rc.rows rc.off ((List.range (2 ^ rc.rows.length)).filter fun y => (y >>> j) % 2 == 1)).zipIdx.flatMap
      fun (l, j) => (((List.range rc.rows.length).map fun j =>
        supportMask rc.rows rc.off ((List.range (2 ^ rc.rows.length)).filter fun y => (y >>> j) % 2 == 1)).take j).map (l &&& ·)) =
      chartQuadMasks rc.rows rc.off := of_decide_eq_true hquad_b
  have hsupM : isMask16 (chartSupport rc.rows rc.off) := isMask16_of_bool hsup_b
  have hlinM : ∀ m ∈ chartLinMasks rc.rows rc.off, isMask16 m ∧ m &&& chartSupport rc.rows rc.off = m := by
    intro m hm; have hb := List.all_eq_true.mp hlin_all m hm
    obtain ⟨hb1, hb2⟩ := Bool.and_eq_true_iff.mp hb
    exact ⟨isMask16_of_bool hb1, Nat.eq_of_beq_eq_true hb2⟩
  have hquadM : ∀ m ∈ chartQuadMasks rc.rows rc.off, isMask16 m ∧ m &&& chartSupport rc.rows rc.off = m := by
    intro m hm; have hb := List.all_eq_true.mp hquad_all m hm
    obtain ⟨hb1, hb2⟩ := Bool.and_eq_true_iff.mp hb
    exact ⟨isMask16_of_bool hb1, Nat.eq_of_beq_eq_true hb2⟩
  have hcrw : chartRawWords rc.rows rc.off =
      enumerateRawL (chartSupport rc.rows rc.off) (chartQuadMasks rc.rows rc.off) (chartLinMasks rc.rows rc.off) 0 0 := by
    dsimp only [chartRawWords]; rw [hquad_eq, hlin_eq]; rfl
  have hlin_len : (chartLinMasks rc.rows rc.off).length = rc.rows.length := by
    dsimp only [chartLinMasks]; rw [List.length_map, List.length_range]
  have hcl_lin : rc.cs.length = (chartLinMasks rc.rows rc.off).length := by rw [hlin_len]; exact rc.hcl
  have hoff_eq : offL (chartQuadMasks rc.rows rc.off).length rc.rows rc.cs (offQ (chartQuadMasks rc.rows rc.off) rc.bs) =
      offL (chartQuadMasks rc.rows rc.off).length (chartLinMasks rc.rows rc.off) rc.cs (offQ (chartQuadMasks rc.rows rc.off) rc.bs) := by
    have hgen : ∀ (a b c : List Nat) (oq : Nat), a.length = b.length →
        offL (chartQuadMasks rc.rows rc.off).length a c oq = offL (chartQuadMasks rc.rows rc.off).length b c oq := by
      intro a; induction a with
      | nil => intro b c oq h; cases b with | nil => rfl | cons _ _ => simp only [List.length] at h; omega
      | cons _ as ih =>
        intro b c oq h; cases b with
        | nil => simp only [List.length] at h; omega
        | cons _ bs' =>
          have h' : as.length = bs'.length := by simp only [List.length] at h; omega
          cases c with | nil => rfl | cons c0 cs' => dsimp only [offL]; rw [h', ih bs' cs' oq h']
    exact hgen rc.rows (chartLinMasks rc.rows rc.off) rc.cs _ hlin_len.symm
  have hoff_lt : offL (chartQuadMasks rc.rows rc.off).length rc.rows rc.cs (offQ (chartQuadMasks rc.rows rc.off) rc.bs) <
      (chartRawWords rc.rows rc.off).length := by
    rw [hcrw, enumerateRawL_length, hlin_len]
    exact offL_lt' _ rc.rows rc.cs _ rc.hcl rc.hcc (offQ_lt' _ rc.bs rc.hbl rc.hbb)
  let pL := evalL 0 0 (chartLinMasks rc.rows rc.off) rc.cs
  let hiF := evalQ pL.2 (chartQuadMasks rc.rows rc.off) rc.bs
  let w := rawWordFromMasks (chartSupport rc.rows rc.off) pL.1 hiF
  have h0M : isMask16 0 := ⟨by decide, fun x => by dsimp only [nib]; simp⟩
  have h0S : 0 &&& chartSupport rc.rows rc.off = 0 := Nat.zero_and _
  obtain ⟨hlL, hhL, hlLS, hhLS, hphL⟩ := evalL_raw_spec (chartLinMasks rc.rows rc.off) rc.cs h0M h0M h0S h0S hlinM hcl_lin rc.hcc
  obtain ⟨hhF, hhFS, hphQ⟩ := evalQ_raw_spec (lo := pL.1) (chartQuadMasks rc.rows rc.off) rc.bs hhL hhLS hquadM rc.hbl rc.hbb
  obtain ⟨hwv, hwz⟩ := rawWordFromMasks_sound hsupM hlL hhF hlLS hhFS
  refine ⟨w, ?_, hwv, ?_⟩
  · change (charts.flatMap (fun (r, o) => chartRawWords r o))[chartPrefixLen charts rc.cIdx + _]? = some w
    rw [flatMap_raw_at charts (fun _ h => h) rc.cIdx _ rc.rows rc.off rc.hc hoff_lt, hcrw, hoff_eq]
    exact enumerateRawL_hit (chartSupport rc.rows rc.off) (chartQuadMasks rc.rows rc.off)
      (chartLinMasks rc.rows rc.off) 0 0 rc.cs rc.bs hcl_lin rc.hbl rc.hcc rc.hbb
  · intro x; rw [hwz x]; dsimp only [decodeMaskZi, RayCoord.vec, canonicalVec]
    cases (nib (chartSupport rc.rows rc.off) x.val == 1) with
    | false => rfl
    | true =>
      have h0nib : nib 0 x.val = 0 := by dsimp only [nib]; simp
      have a := hphQ x; have b := hphL x
      dsimp only [pL, hiF] at a b ⊢
      rw [h0nib] at b
      have htot : (nib pL.1 x.val + 2 * nib hiF x.val) % 4 =
          (maskDot (chartLinMasks rc.rows rc.off) rc.cs x.val + 2 * maskDot (chartQuadMasks rc.rows rc.off) rc.bs x.val) % 4 := by
        dsimp only [pL, hiF]; omega
      dsimp only [iPow]; rw [htot, Nat.mod_mod]

theorem stabilizerState4_in_orbRay {v : Fin 16 → Zi} (hv : IsStabilizerState4 v) :
    ∃ idx < 36720, ∃ q < 4, ∀ x : Fin 16, v x = iPow q * wordToZi (orbRay idx) x := by
  obtain ⟨rc, p0, hp0, hveq, _⟩ := stabilizerState_canonical v hv
  obtain ⟨w, hget, hwv, hwz⟩ := rayCoord_rawWord_eq rc
  have hchk := checkListRun_get allChartRawWords_ok hget
  rw [Nat.zero_add] at hchk
  dsimp only [checkChartRaw] at hchk
  obtain ⟨hoi_le, hsc_eq⟩ := Bool.and_eq_true_iff.mp hchk
  let m := chartMap rc.idx
  let ph := Nat.land m 3
  let oi := Nat.shiftRight m 2
  have hoi_lt : oi < 36720 := by
    have hle : oi + 1 ≤ 36720 := Nat.ble_eq.mp hoi_le
    omega
  have hsc : scaleRawFast ph w = orbRay oi := Nat.eq_of_beq_eq_true hsc_eq
  obtain ⟨_, hscz⟩ := validF5Word_scaleRawFast hwv ph
  have hph_lt : ph < 4 := by
    dsimp only [ph]; change m &&& 3 < 4
    rw [land_3_eq_mod4]; exact Nat.mod_lt _ (by decide)
  refine ⟨oi, hoi_lt, (p0 + 4 - ph) % 4, Nat.mod_lt _ (by decide), fun x => ?_⟩
  rw [hveq x, ← hwz x]
  have hx := hscz x; rw [hsc] at hx
  rw [hx, ← Zi.mul_assoc, ← iPow_add]
  have hmod : ((p0 + 4 - ph) % 4 + ph) % 4 = p0 % 4 := by omega
  dsimp only [iPow]; rw [hmod]

-- ============================================================================
-- 3. SCALED 3-TERM & 4-TERM DEPENDENT IMPOSSIBILITY OVER `Z[i]`
-- ============================================================================

private theorem f5Project_zero_of_all_zero' (w : F5Vec) (hw : ∀ x, w x = 0) : f5Project w = 0 := by
  have hw0 : w = fun _ => 0 := funext hw; subst hw0; decide

private theorem rayCoord_vec_eq_of_idx_eq {r1 r2 : RayCoord} (h : r1.idx = r2.idx) :
    ∀ x : Fin 16, r1.vec x = r2.vec x := by
  obtain ⟨w1, hg1, _, hz1⟩ := rayCoord_rawWord_eq r1
  obtain ⟨w2, hg2, _, hz2⟩ := rayCoord_rawWord_eq r2
  rw [h] at hg1
  have hw : w1 = w2 := Option.some.inj (hg1.symm.trans hg2)
  intro x; rw [← hz1 x, ← hz2 x, hw]

private theorem scaled_rank2_impossible
    (s1 s2 : Fin 16 → Zi) (h1 : IsStabilizerState4 s1) (h2 : IsStabilizerState4 s2)
    (D A1 A2 B1 B2 : Zi) (hD : D ≠ 0)
    (hA : ∀ x : Fin 16, A1 * s1 x + A2 * s2 x = D * E4 x)
    (hB : ∀ x : Fin 16, B1 * s1 x + B2 * s2 x = D * O4 x) : False := by
  obtain ⟨rc1, _, _, _, hk1⟩ := stabilizerState_canonical s1 h1
  obtain ⟨rc2, _, _, _, hk2⟩ := stabilizerState_canonical s2 h2
  have mv : ∀ a b c : Zi, a * (b * c) = b * (a * c) := fun a b c => by rw [← Zi.mul_assoc, Zi.mul_comm a b, Zi.mul_assoc]
  have hA' : ∀ x, A1 * (invDiag x * s1 x) + A2 * (invDiag x * s2 x) = D * evenZi x := fun x => by
    have hm := congrArg (fun z => invDiag x * z) (hA x)
    rw [Zi.mul_add, mv _ A1, mv _ A2, mv _ D, invDiag_mul_E4 x] at hm; exact hm
  have hB' : ∀ x, B1 * (invDiag x * s1 x) + B2 * (invDiag x * s2 x) = D * oddZi x := fun x => by
    have hm := congrArg (fun z => invDiag x * z) (hB x)
    rw [Zi.mul_add, mv _ B1, mv _ B2, mv _ D, invDiag_mul_O4 x] at hm; exact hm
  rcases zi_split_two_to_zero _ _ evenZi oddZi evenZi_0 oddZi_0 evenZi_1 oddZi_1 D A1 A2 B1 B2 hD hA' hB' with hz1 | hz2
  · rw [f5Project_zero_of_all_zero' _ hz1] at hk1; exact Rays.nonzeroKey hk1 rfl
  · rw [f5Project_zero_of_all_zero' _ hz2] at hk2; exact Rays.nonzeroKey hk2 rfl

theorem scaled_rank3_impossible
    (s1 s2 s3 : Fin 16 → Zi)
    (h1 : IsStabilizerState4 s1) (h2 : IsStabilizerState4 s2) (h3 : IsStabilizerState4 s3)
    (D A1 A2 A3 B1 B2 B3 : Zi) (hD : D ≠ 0)
    (hA : ∀ x : Fin 16, A1 * s1 x + A2 * s2 x + A3 * s3 x = D * E4 x)
    (hB : ∀ x : Fin 16, B1 * s1 x + B2 * s2 x + B3 * s3 x = D * O4 x) : False := by
  obtain ⟨rc1, p1, hp1, hv1, hk1⟩ := stabilizerState_canonical s1 h1
  obtain ⟨rc2, p2, hp2, hv2, hk2⟩ := stabilizerState_canonical s2 h2
  obtain ⟨rc3, p3, hp3, hv3, hk3⟩ := stabilizerState_canonical s3 h3
  have hprop : ∀ (sA sB : Fin 16 → Zi) (rcA rcB : RayCoord) (pA pB : Nat),
      pA < 4 → pB < 4 →
      (∀ x, sA x = iPow pA * rcA.vec x) → (∀ x, sB x = iPow pB * rcB.vec x) →
      rcA.idx = rcB.idx → ∃ u : Zi, ∀ x, sB x = u * sA x := by
    intro sA sB rcA rcB pA pB hpA hpB hsA hsB hidx
    refine ⟨iPow (pB + 4 - pA), fun x => ?_⟩
    rw [hsA x, hsB x, rayCoord_vec_eq_of_idx_eq hidx x, ← Zi.mul_assoc, ← iPow_add]
    have hmod : ((pB + 4 - pA) + pA) % 4 = pB % 4 := by omega
    dsimp only [iPow]; rw [hmod]
  cases Nat.decEq rc1.idx rc2.idx with
  | isTrue h12 =>
    obtain ⟨u, hu⟩ := hprop s1 s2 rc1 rc2 p1 p2 hp1 hp2 hv1 hv2 h12
    refine scaled_rank2_impossible s1 s3 h1 h3 D (A1 + A2 * u) A3 (B1 + B2 * u) B3 hD ?_ ?_
    · intro x; rw [Zi.add_mul, Zi.mul_assoc, ← hu x]; exact hA x
    · intro x; rw [Zi.add_mul, Zi.mul_assoc, ← hu x]; exact hB x
  | isFalse h12 =>
  cases Nat.decEq rc1.idx rc3.idx with
  | isTrue h13 =>
    obtain ⟨u, hu⟩ := hprop s1 s3 rc1 rc3 p1 p3 hp1 hp3 hv1 hv3 h13
    refine scaled_rank2_impossible s1 s2 h1 h2 D (A1 + A3 * u) A2 (B1 + B3 * u) B2 hD ?_ ?_
    · intro x; rw [Zi.add_mul, Zi.mul_assoc, ← hu x, Zi.add_assoc, Zi.add_comm (A3 * s3 x), ← Zi.add_assoc]; exact hA x
    · intro x; rw [Zi.add_mul, Zi.mul_assoc, ← hu x, Zi.add_assoc, Zi.add_comm (B3 * s3 x), ← Zi.add_assoc]; exact hB x
  | isFalse h13 =>
  cases Nat.decEq rc2.idx rc3.idx with
  | isTrue h23 =>
    obtain ⟨u, hu⟩ := hprop s2 s3 rc2 rc3 p2 p3 hp2 hp3 hv2 hv3 h23
    refine scaled_rank2_impossible s1 s2 h1 h2 D A1 (A2 + A3 * u) B1 (B2 + B3 * u) hD ?_ ?_
    · intro x; rw [Zi.add_mul, Zi.mul_assoc, ← hu x, ← Zi.add_assoc]; exact hA x
    · intro x; rw [Zi.add_mul, Zi.mul_assoc, ← hu x, ← Zi.add_assoc]; exact hB x
  | isFalse h23 =>
    have mv : ∀ a b c : Zi, a * (b * c) = b * (a * c) := fun a b c => by rw [← Zi.mul_assoc, Zi.mul_comm a b, Zi.mul_assoc]
    have hA' : ∀ x, A1 * (invDiag x * s1 x) + A2 * (invDiag x * s2 x) + A3 * (invDiag x * s3 x) = D * evenZi x := fun x => by
      have hm := congrArg (fun z => invDiag x * z) (hA x)
      rw [Zi.mul_add, Zi.mul_add, mv _ A1, mv _ A2, mv _ A3, mv _ D, invDiag_mul_E4 x] at hm; exact hm
    have hB' : ∀ x, B1 * (invDiag x * s1 x) + B2 * (invDiag x * s2 x) + B3 * (invDiag x * s3 x) = D * oddZi x := fun x => by
      have hm := congrArg (fun z => invDiag x * z) (hB x)
      rw [Zi.mul_add, Zi.mul_add, mv _ B1, mv _ B2, mv _ B3, mv _ D, invDiag_mul_O4 x] at hm; exact hm
    rcases zi_split_to_f5_quotient _ _ _ evenZi oddZi evenZi_0 oddZi_0 evenZi_1 oddZi_1
             D A1 A2 A3 B1 B2 B3 hD hA' hB' with hz1 | hz2 | hz3 | ⟨α, β, hα, hβ, hq2, hq3⟩
    · rw [f5Project_zero_of_all_zero' _ hz1] at hk1; exact Rays.nonzeroKey hk1 rfl
    · rw [f5Project_zero_of_all_zero' _ hz2] at hk2; exact Rays.nonzeroKey hk2 rfl
    · rw [f5Project_zero_of_all_zero' _ hz3] at hk3; exact Rays.nonzeroKey hk3 rfl
    · have heq2 : quotVecF5 evenZi oddZi (fun x => invDiag x * s2 x) =
          f5Scale α (quotVecF5 evenZi oddZi (fun x => invDiag x * s1 x)) := funext hq2
      have heq3 : quotVecF5 evenZi oddZi (fun x => invDiag x * s3 x) =
          f5Scale β (quotVecF5 evenZi oddZi (fun x => invDiag x * s1 x)) := funext hq3
      rw [heq2, f5Project_scale α _ hα] at hk2
      rw [heq3, f5Project_scale β _ hβ] at hk3
      rcases Rays.noThreeCoincident hk1 hk2 hk3 with e | e | e
      · exact h12 e
      · exact h13 e
      · exact h23 e

private theorem zi_ext {a b : Zi} (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by
  cases a; cases b; dsimp at hr hi; subst hr; subst hi; rfl
private theorem zi_add_re (a b : Zi) : (a + b).re = a.re + b.re := rfl
private theorem zi_add_im (a b : Zi) : (a + b).im = a.im + b.im := rfl
private theorem zi_sub_re (a b : Zi) : (a - b).re = a.re - b.re := rfl
private theorem zi_sub_im (a b : Zi) : (a - b).im = a.im - b.im := rfl
private theorem zi_neg_re (a : Zi) : (-a).re = -a.re := rfl
private theorem zi_neg_im (a : Zi) : (-a).im = -a.im := rfl

private theorem zi_elim4_eq (k1 k2 k3 k4 A1 A2 A3 A4 D s1 s2 s3 s4 E : Zi)
    (hdep : k1 * s1 + k2 * s2 + k3 * s3 + k4 * s4 = 0)
    (hA : A1 * s1 + A2 * s2 + A3 * s3 + A4 * s4 = D * E) :
    (k4 * A1 - A4 * k1) * s1 + (k4 * A2 - A4 * k2) * s2 + (k4 * A3 - A4 * k3) * s3 = (k4 * D) * E := by
  have h1 := congrArg (fun z => k4 * z) hA
  have h2 := congrArg (fun z => (-A4) * z) hdep
  have hsum : k4 * (A1 * s1 + A2 * s2 + A3 * s3 + A4 * s4) + (-A4) * (k1 * s1 + k2 * s2 + k3 * s3 + k4 * s4) = k4 * (D * E) := by
    rw [h1, h2, Zi.mul_zero, Zi.add_zero]
  have halg : k4 * (A1 * s1 + A2 * s2 + A3 * s3 + A4 * s4) + (-A4) * (k1 * s1 + k2 * s2 + k3 * s3 + k4 * s4) =
      (k4 * A1 - A4 * k1) * s1 + (k4 * A2 - A4 * k2) * s2 + (k4 * A3 - A4 * k3) * s3 := by
    rw [Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add,
        Zi.sub_mul, Zi.sub_mul, Zi.sub_mul,
        Zi.neg_mul, Zi.neg_mul, Zi.neg_mul, Zi.neg_mul,
        ← Zi.mul_assoc, ← Zi.mul_assoc, ← Zi.mul_assoc, ← Zi.mul_assoc,
        ← Zi.mul_assoc, ← Zi.mul_assoc, ← Zi.mul_assoc, ← Zi.mul_assoc,
        Zi.mul_comm A4 k4]
    exact zi_ext (by simp only [zi_add_re, zi_sub_re, zi_neg_re]; omega)
                 (by simp only [zi_add_im, zi_sub_im, zi_neg_im]; omega)
  rw [halg, ← Zi.mul_assoc] at hsum; exact hsum

private theorem zi_mul_nz {a b : Zi} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h => by
  rcases Zi.mul_eq_zero_iff a b h with h1 | h2; exact ha h1; exact hb h2

private theorem split4_swap14 {s1 s2 s3 s4 : Fin 16 → Zi}
    (h : HasRank4ZiSplit4 s1 s2 s3 s4) : HasRank4ZiSplit4 s4 s2 s3 s1 := by
  obtain ⟨D, A1, A2, A3, A4, B1, B2, B3, B4, hD, hA, hB⟩ := h
  have sw : ∀ a b c d : Zi, d + b + c + a = a + b + c + d := fun a b c d =>
    zi_ext (by simp only [zi_add_re]; omega) (by simp only [zi_add_im]; omega)
  exact ⟨D, A4, A2, A3, A1, B4, B2, B3, B1, hD, fun x => by rw [sw]; exact hA x, fun x => by rw [sw]; exact hB x⟩

private theorem split4_swap24 {s1 s2 s3 s4 : Fin 16 → Zi}
    (h : HasRank4ZiSplit4 s1 s2 s3 s4) : HasRank4ZiSplit4 s1 s4 s3 s2 := by
  obtain ⟨D, A1, A2, A3, A4, B1, B2, B3, B4, hD, hA, hB⟩ := h
  have sw : ∀ a b c d : Zi, a + d + c + b = a + b + c + d := fun a b c d =>
    zi_ext (by simp only [zi_add_re]; omega) (by simp only [zi_add_im]; omega)
  exact ⟨D, A1, A4, A3, A2, B1, B4, B3, B2, hD, fun x => by rw [sw]; exact hA x, fun x => by rw [sw]; exact hB x⟩

private theorem split4_swap34 {s1 s2 s3 s4 : Fin 16 → Zi}
    (h : HasRank4ZiSplit4 s1 s2 s3 s4) : HasRank4ZiSplit4 s1 s2 s4 s3 := by
  obtain ⟨D, A1, A2, A3, A4, B1, B2, B3, B4, hD, hA, hB⟩ := h
  have sw : ∀ a b c d : Zi, a + b + d + c = a + b + c + d := fun a b c d =>
    zi_ext (by simp only [zi_add_re]; omega) (by simp only [zi_add_im]; omega)
  exact ⟨D, A1, A2, A4, A3, B1, B2, B4, B3, hD, fun x => by rw [sw]; exact hA x, fun x => by rw [sw]; exact hB x⟩

private theorem split4_swap12 {s1 s2 s3 s4 : Fin 16 → Zi}
    (h : HasRank4ZiSplit4 s1 s2 s3 s4) : HasRank4ZiSplit4 s2 s1 s3 s4 := by
  obtain ⟨D, A1, A2, A3, A4, B1, B2, B3, B4, hD, hA, hB⟩ := h
  exact ⟨D, A2, A1, A3, A4, B2, B1, B3, B4, hD, fun x => by rw [Zi.add_comm (A2 * s2 x)]; exact hA x,
                                                fun x => by rw [Zi.add_comm (B2 * s2 x)]; exact hB x⟩

private theorem split4_swap13 {s1 s2 s3 s4 : Fin 16 → Zi}
    (h : HasRank4ZiSplit4 s1 s2 s3 s4) : HasRank4ZiSplit4 s3 s2 s1 s4 := by
  obtain ⟨D, A1, A2, A3, A4, B1, B2, B3, B4, hD, hA, hB⟩ := h
  have sw : ∀ a b c d : Zi, c + b + a + d = a + b + c + d := fun a b c d =>
    zi_ext (by simp only [zi_add_re]; omega) (by simp only [zi_add_im]; omega)
  exact ⟨D, A3, A2, A1, A4, B3, B2, B1, B4, hD, fun x => by rw [sw]; exact hA x, fun x => by rw [sw]; exact hB x⟩

theorem scaled_rank4_dep_impossible
    (s1 s2 s3 s4 : Fin 16 → Zi)
    (h1 : IsStabilizerState4 s1) (h2 : IsStabilizerState4 s2)
    (h3 : IsStabilizerState4 s3) (h4 : IsStabilizerState4 s4)
    (hsp : HasRank4ZiSplit4 s1 s2 s3 s4)
    (k1 k2 k3 k4 : Zi) (hk : k1 ≠ 0 ∨ k2 ≠ 0 ∨ k3 ≠ 0 ∨ k4 ≠ 0)
    (hdep : ∀ x : Fin 16, k1 * s1 x + k2 * s2 x + k3 * s3 x + k4 * s4 x = 0) : False := by
  have helim4 : ∀ (u1 u2 u3 u4 : Fin 16 → Zi),
      IsStabilizerState4 u1 → IsStabilizerState4 u2 → IsStabilizerState4 u3 →
      HasRank4ZiSplit4 u1 u2 u3 u4 →
      ∀ (m1 m2 m3 m4 : Zi), m4 ≠ 0 →
      (∀ x, m1 * u1 x + m2 * u2 x + m3 * u3 x + m4 * u4 x = 0) → False := by
    intro u1 u2 u3 u4 hu1 hu2 hu3 hu m1 m2 m3 m4 hm4 hd
    obtain ⟨D, A1, A2, A3, A4, B1, B2, B3, B4, hD, hA, hB⟩ := hu
    exact scaled_rank3_impossible u1 u2 u3 hu1 hu2 hu3 (m4 * D)
      (m4 * A1 - A4 * m1) (m4 * A2 - A4 * m2) (m4 * A3 - A4 * m3)
      (m4 * B1 - B4 * m1) (m4 * B2 - B4 * m2) (m4 * B3 - B4 * m3)
      (zi_mul_nz hm4 hD)
      (fun x => zi_elim4_eq m1 m2 m3 m4 A1 A2 A3 A4 D (u1 x) (u2 x) (u3 x) (u4 x) (E4 x) (hd x) (hA x))
      (fun x => zi_elim4_eq m1 m2 m3 m4 B1 B2 B3 B4 D (u1 x) (u2 x) (u3 x) (u4 x) (O4 x) (hd x) (hB x))
  have sw14 : ∀ a b c d : Zi, d + b + c + a = a + b + c + d := fun a b c d =>
    zi_ext (by simp only [zi_add_re]; omega) (by simp only [zi_add_im]; omega)
  have sw24 : ∀ a b c d : Zi, a + d + c + b = a + b + c + d := fun a b c d =>
    zi_ext (by simp only [zi_add_re]; omega) (by simp only [zi_add_im]; omega)
  have sw34 : ∀ a b c d : Zi, a + b + d + c = a + b + c + d := fun a b c d =>
    zi_ext (by simp only [zi_add_re]; omega) (by simp only [zi_add_im]; omega)
  rcases hk with hk1 | hk2 | hk3 | hk4
  · exact helim4 s4 s2 s3 s1 h4 h2 h3 (split4_swap14 hsp) k4 k2 k3 k1 hk1 (fun x => by rw [sw14]; exact hdep x)
  · exact helim4 s1 s4 s3 s2 h1 h4 h3 (split4_swap24 hsp) k1 k4 k3 k2 hk2 (fun x => by rw [sw24]; exact hdep x)
  · exact helim4 s1 s2 s4 s3 h1 h2 h4 (split4_swap34 hsp) k1 k2 k4 k3 hk3 (fun x => by rw [sw34]; exact hdep x)
  · exact helim4 s1 s2 s3 s4 h1 h2 h3 hsp k1 k2 k3 k4 hk4 hdep

-- ============================================================================
-- 4. GENERIC PEELED-ORBIT INDUCTION STEP (`peel_orbit_step`)
-- ============================================================================

private theorem applyGenInvZi_scale (g : Nat) (q : Nat) (v : Fin 16 → Zi) :
    ∃ q' < 4, ∀ x : Fin 16, applyGenInvZi g (fun y => iPow q * v y) x = iPow q' * applyGenInvZi g v x := by
  have hg : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ 5 ≤ g := by omega
  have mv : ∀ a b c : Zi, a * (b * c) = b * (a * c) := fun a b c => by rw [← Zi.mul_assoc, Zi.mul_comm a b, Zi.mul_assoc]
  have hmod : iPow q = iPow (q % 4) := by dsimp only [iPow]; rw [Nat.mod_mod]
  rcases hg with rfl | rfl | rfl | rfl | rfl | hg5
  · exact ⟨q % 4, Nat.mod_lt _ (by decide), fun x => by
      change iPow q * v _ = iPow (q % 4) * v _; rw [hmod]⟩
  · exact ⟨q % 4, Nat.mod_lt _ (by decide), fun x => by
      change iPow q * v _ = iPow (q % 4) * v _; rw [hmod]⟩
  · exact ⟨q % 4, Nat.mod_lt _ (by decide), fun x => by
      change (if _ then -Zi.I else 1) * (iPow q * v _) = iPow (q % 4) * ((if _ then -Zi.I else 1) * v _); rw [mv, hmod]⟩
  · refine ⟨(4 - q % 4) % 4, Nat.mod_lt _ (by decide), fun x => ?_⟩
    change ziConj (iPow q * v _) = iPow ((4 - q % 4) % 4) * ziConj (v _)
    have hc : ∀ k : Fin 4, ziConj (iPow k.val) = iPow ((4 - k.val) % 4) := by decide
    have hmul : ∀ a b : Zi, ziConj (a * b) = ziConj a * ziConj b := fun a b => by
      cases a with | mk ar ai => cases b with | mk br bi =>
      change (⟨ar * br - ai * bi, -(ar * bi + ai * br)⟩ : Zi) = ⟨ar * br - (-ai) * (-bi), ar * (-bi) + (-ai) * br⟩
      congr 1; rw [Int.neg_mul_neg]; rw [Int.neg_add, Int.mul_neg, Int.neg_mul]
    rw [hmul, hmod, hc ⟨q % 4, Nat.mod_lt _ (by decide)⟩]
  · exact ⟨q % 4, Nat.mod_lt _ (by decide), fun x => by
      change (if _ then (-1 : Zi) else 1) * (iPow q * v _) = iPow (q % 4) * ((if _ then (-1 : Zi) else 1) * v _); rw [mv, hmod]⟩
  · refine ⟨q % 4, Nat.mod_lt _ (by decide), fun x => ?_⟩
    have heq : ∀ u, applyGenInvZi g u x = (if weight x.val % 2 == 1 then -Zi.I else 1) * u x := fun u => by
      unfold applyGenInvZi; split <;> first | rfl | omega
    rw [heq, heq, mv, hmod]

private theorem iPow_ne_zero (q : Nat) : iPow q ≠ 0 := by
  have h : ∀ k : Fin 4, iPow k.val ≠ 0 := by decide
  have hm : iPow q = iPow (q % 4) := by dsimp only [iPow]; rw [Nat.mod_mod]
  rw [hm]; exact h ⟨q % 4, Nat.mod_lt _ (by decide)⟩

private theorem q4Zi_kills_A {u1 u2 u3 u4 : Fin 16 → Zi} (A1 A2 A3 A4 D : Zi)
    (h : ∀ x, A1 * (invDiag x * u1 x) + A2 * (invDiag x * u2 x) + A3 * (invDiag x * u3 x) + A4 * (invDiag x * u4 x) = D * evenZi x) :
    ∀ x : Fin 16, A1 * q4Zi u1 x + A2 * q4Zi u2 x + A3 * q4Zi u3 x + A4 * q4Zi u4 x = 0 := by
  intro x; dsimp only [q4Zi, quotVecZi]
  have hx := h x; have h0 := h 0; have h1 := h 1
  rw [evenZi_0, Zi.mul_one] at h0; rw [evenZi_1, Zi.mul_zero] at h1
  have halg : ∀ (a1 a2 a3 a4 x1 x2 x3 x4 y1 y2 y3 y4 z1 z2 z3 z4 d e o : Zi),
      a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4 = d * e →
      a1 * y1 + a2 * y2 + a3 * y3 + a4 * y4 = d →
      a1 * z1 + a2 * z2 + a3 * z3 + a4 * z4 = 0 →
      a1 * (x1 - y1 * e - z1 * o) + a2 * (x2 - y2 * e - z2 * o) +
      a3 * (x3 - y3 * e - z3 * o) + a4 * (x4 - y4 * e - z4 * o) = 0 := by
    intro a1 a2 a3 a4 x1 x2 x3 x4 y1 y2 y3 y4 z1 z2 z3 z4 d e o hx' hy' hz'
    have hs : a1 * (x1 - y1 * e - z1 * o) + a2 * (x2 - y2 * e - z2 * o) +
              a3 * (x3 - y3 * e - z3 * o) + a4 * (x4 - y4 * e - z4 * o) =
              (a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4) -
              (a1 * y1 + a2 * y2 + a3 * y3 + a4 * y4) * e -
              (a1 * z1 + a2 * z2 + a3 * z3 + a4 * z4) * o := by
      rw [Zi.mul_sub, Zi.mul_sub, Zi.mul_sub, Zi.mul_sub, Zi.mul_sub, Zi.mul_sub, Zi.mul_sub, Zi.mul_sub,
          Zi.add_mul, Zi.add_mul, Zi.add_mul, Zi.add_mul, Zi.add_mul, Zi.add_mul,
          Zi.mul_assoc, Zi.mul_assoc, Zi.mul_assoc, Zi.mul_assoc,
          Zi.mul_assoc, Zi.mul_assoc, Zi.mul_assoc, Zi.mul_assoc]
      exact zi_ext (by simp only [zi_add_re, zi_sub_re]; omega)
                   (by simp only [zi_add_im, zi_sub_im]; omega)
    rw [hs, hx', hy', hz', Zi.zero_mul, Zi.sub_eq_add_neg, Zi.sub_eq_add_neg, Zi.add_neg_self, Zi.zero_add]; rfl
  exact halg A1 A2 A3 A4 _ _ _ _ _ _ _ _ _ _ _ _ D (evenZi x) (oddZi x) hx h0 h1

private theorem q4Zi_kills_B {u1 u2 u3 u4 : Fin 16 → Zi} (B1 B2 B3 B4 D : Zi)
    (h : ∀ x, B1 * (invDiag x * u1 x) + B2 * (invDiag x * u2 x) + B3 * (invDiag x * u3 x) + B4 * (invDiag x * u4 x) = D * oddZi x) :
    ∀ x : Fin 16, B1 * q4Zi u1 x + B2 * q4Zi u2 x + B3 * q4Zi u3 x + B4 * q4Zi u4 x = 0 := by
  intro x; dsimp only [q4Zi, quotVecZi]
  have hx := h x; have h0 := h 0; have h1 := h 1
  rw [oddZi_0, Zi.mul_zero] at h0; rw [oddZi_1, Zi.mul_one] at h1
  have halg : ∀ (a1 a2 a3 a4 x1 x2 x3 x4 y1 y2 y3 y4 z1 z2 z3 z4 d e o : Zi),
      a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4 = d * o →
      a1 * y1 + a2 * y2 + a3 * y3 + a4 * y4 = 0 →
      a1 * z1 + a2 * z2 + a3 * z3 + a4 * z4 = d →
      a1 * (x1 - y1 * e - z1 * o) + a2 * (x2 - y2 * e - z2 * o) +
      a3 * (x3 - y3 * e - z3 * o) + a4 * (x4 - y4 * e - z4 * o) = 0 := by
    intro a1 a2 a3 a4 x1 x2 x3 x4 y1 y2 y3 y4 z1 z2 z3 z4 d e o hx' hy' hz'
    have hs : a1 * (x1 - y1 * e - z1 * o) + a2 * (x2 - y2 * e - z2 * o) +
              a3 * (x3 - y3 * e - z3 * o) + a4 * (x4 - y4 * e - z4 * o) =
              (a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4) -
              (a1 * y1 + a2 * y2 + a3 * y3 + a4 * y4) * e -
              (a1 * z1 + a2 * z2 + a3 * z3 + a4 * z4) * o := by
      rw [Zi.mul_sub, Zi.mul_sub, Zi.mul_sub, Zi.mul_sub, Zi.mul_sub, Zi.mul_sub, Zi.mul_sub, Zi.mul_sub,
          Zi.add_mul, Zi.add_mul, Zi.add_mul, Zi.add_mul, Zi.add_mul, Zi.add_mul,
          Zi.mul_assoc, Zi.mul_assoc, Zi.mul_assoc, Zi.mul_assoc,
          Zi.mul_assoc, Zi.mul_assoc, Zi.mul_assoc, Zi.mul_assoc]
      exact zi_ext (by simp only [zi_add_re, zi_sub_re]; omega)
                   (by simp only [zi_add_im, zi_sub_im]; omega)
    rw [hs, hx', hy', hz', Zi.zero_mul, Zi.sub_eq_add_neg, Zi.sub_eq_add_neg]
    have h0n : -(0 : Zi) = 0 := rfl
    rw [h0n, Zi.add_zero, Zi.add_neg_self]
  exact halg B1 B2 B3 B4 _ _ _ _ _ _ _ _ _ _ _ _ D (evenZi x) (oddZi x) hx h0 h1

theorem peel_orbit_step
    (s repIdx endIdx repWord piv a1 a2 a3 a4 : Nat)
    (projFn ownerFn subsFn pairsFn witFn : Nat → Nat)
    (_hStart : orbStart s = repIdx) (hRepLt : repIdx < 36720) (_hEndLe : endIdx ≤ 36720)
    (hRepWord : orbRay repIdx = repWord)
    (ha1 : a1 < 2 ^ 64) (ha2 : a2 < 2 ^ 64) (ha3 : a3 < 2 ^ 64) (ha4 : a4 < 2 ^ 64)
    (hProj : ∀ q, projFn q = projKey q a1 a2 a3 a4 (4 * piv))
    (hAddTbl : checkAddTbl (orbQ14 repIdx) piv a1 a2 a3 a4 = true)
    (hPar : AllOk (fun i => checkParStream s i (orbRay i) = true) (repIdx + 1) endIdx)
    (hPeel : AllOk (fun i =>
      let k := projFn (orbQ14 i)
      (if Nat.beq k 0 then false else
       let w := ownerFn k
       if Nat.ble 49152 w then
         let sb := subsFn (Nat.sub w 49152)
         checkZiSpan3Packed (orbRay i) repWord (orbRay (Nat.land sb 65535)) (orbRay (Nat.shiftRight sb 16)) (witFn i)
       else if Nat.ble 36720 w then
         let pr := pairsFn (Nat.sub w 36720)
         Nat.beq (Nat.land pr 65535) i || Nat.beq (Nat.shiftRight pr 16) i
       else Nat.beq w i) = true) (repIdx + 1) 36720)
    (hPrev : ∀ idx < repIdx, ∀ s1 s2 s3 s4,
      IsStabilizerState4 s1 → IsStabilizerState4 s2 → IsStabilizerState4 s3 → IsStabilizerState4 s4 →
      (∃ q, ∀ x, s1 x = iPow q * wordToZi (orbRay idx) x) →
      HasRank4ZiSplit4 s1 s2 s3 s4 → False) :
    ∀ idx < endIdx, ∀ s1 s2 s3 s4,
      IsStabilizerState4 s1 → IsStabilizerState4 s2 → IsStabilizerState4 s3 → IsStabilizerState4 s4 →
      (∃ q, ∀ x, s1 x = iPow q * wordToZi (orbRay idx) x) →
      HasRank4ZiSplit4 s1 s2 s3 s4 → False := by
  intro idx hidx
  -- Strong induction on `idx` via bound `n`:
  suffices hstrong : ∀ n idx, idx < n → idx < endIdx → ∀ s1 s2 s3 s4,
      IsStabilizerState4 s1 → IsStabilizerState4 s2 → IsStabilizerState4 s3 → IsStabilizerState4 s4 →
      (∃ q, ∀ x, s1 x = iPow q * wordToZi (orbRay idx) x) →
      HasRank4ZiSplit4 s1 s2 s3 s4 → False from
    hstrong endIdx idx hidx hidx
  intro n; induction n with
  | zero => intro idx hlt; omega
  | succ n ih =>
    intro idx hltN hidx s1 s2 s3 s4 hs1 hs2 hs3 hs4 h1eq hsp
    have ih' : ∀ m < idx, m < endIdx → ∀ t1 t2 t3 t4,
        IsStabilizerState4 t1 → IsStabilizerState4 t2 → IsStabilizerState4 t3 → IsStabilizerState4 t4 →
        (∃ q, ∀ x, t1 x = iPow q * wordToZi (orbRay m) x) →
        HasRank4ZiSplit4 t1 t2 t3 t4 → False := fun m hm hme => ih m (by omega) hme
    rcases Decidable.em (idx < repIdx) with hlt | hlt
    · exact hPrev idx hlt s1 s2 s3 s4 hs1 hs2 hs3 hs4 h1eq hsp
    · rcases Decidable.em (idx = repIdx) with heq | heq
      · -- Base case: `idx = repIdx`!
        subst idx
        obtain ⟨q1, hq1⟩ := h1eq
        obtain ⟨j2, hj2lt, q2, _, hq2⟩ := stabilizerState4_in_orbRay hs2
        obtain ⟨j3, hj3lt, q3, _, hq3⟩ := stabilizerState4_in_orbRay hs3
        obtain ⟨j4, hj4lt, q4, _, hq4⟩ := stabilizerState4_in_orbRay hs4
        have hj2_ge : repIdx ≤ j2 := by
          rcases Decidable.em (j2 < repIdx) with h | h
          · exact False.elim (hPrev j2 h s2 s1 s3 s4 hs2 hs1 hs3 hs4 ⟨q2, hq2⟩ (split4_swap12 hsp))
          · omega
        have hj3_ge : repIdx ≤ j3 := by
          rcases Decidable.em (j3 < repIdx) with h | h
          · exact False.elim (hPrev j3 h s3 s2 s1 s4 hs3 hs2 hs1 hs4 ⟨q3, hq3⟩ (split4_swap13 hsp))
          · omega
        have hj4_ge : repIdx ≤ j4 := by
          rcases Decidable.em (j4 < repIdx) with h | h
          · exact False.elim (hPrev j4 h s4 s2 s3 s1 hs4 hs2 hs3 hs1 ⟨q4, hq4⟩ (split4_swap14 hsp))
          · omega
        -- Equal ray indices imply linear dependence -> `scaled_rank4_dep_impossible`!
        have hne_pair : ∀ (idxA idxB : Nat) (pA pB : Nat) (uA uB : Fin 16 → Zi),
            (∀ x, uA x = iPow pA * wordToZi (orbRay idxA) x) →
            (∀ x, uB x = iPow pB * wordToZi (orbRay idxB) x) →
            idxA = idxB → ∀ x, iPow (pB % 4) * uA x + (-iPow (pA % 4)) * uB x = 0 := by
          intro idxA idxB pA pB uA uB huA huB he x
          rw [huA x, huB x, he, ← Zi.mul_assoc, ← Zi.mul_assoc]
          have hmA : iPow pA = iPow (pA % 4) := by dsimp only [iPow]; rw [Nat.mod_mod]
          have hmB : iPow pB = iPow (pB % 4) := by dsimp only [iPow]; rw [Nat.mod_mod]
          rw [hmA, hmB, Zi.neg_mul, Zi.mul_comm (iPow (pA % 4)) (iPow (pB % 4)), Zi.neg_mul, Zi.add_neg_self]
        have hne12 : repIdx ≠ j2 := fun h =>
          scaled_rank4_dep_impossible s1 s2 s3 s4 hs1 hs2 hs3 hs4 hsp
            (iPow (q2 % 4)) (-iPow (q1 % 4)) 0 0 (Or.inl (iPow_ne_zero _))
            (fun x => by rw [Zi.zero_mul, Zi.zero_mul, Zi.add_zero, Zi.add_zero]; exact hne_pair repIdx j2 q1 q2 s1 s2 hq1 hq2 h x)
        have hne13 : repIdx ≠ j3 := fun h =>
          scaled_rank4_dep_impossible s1 s2 s3 s4 hs1 hs2 hs3 hs4 hsp
            (iPow (q3 % 4)) 0 (-iPow (q1 % 4)) 0 (Or.inl (iPow_ne_zero _))
            (fun x => by rw [Zi.zero_mul, Zi.zero_mul, Zi.add_zero, Zi.add_zero]; exact hne_pair repIdx j3 q1 q3 s1 s3 hq1 hq3 h x)
        have hne14 : repIdx ≠ j4 := fun h =>
          scaled_rank4_dep_impossible s1 s2 s3 s4 hs1 hs2 hs3 hs4 hsp
            (iPow (q4 % 4)) 0 0 (-iPow (q1 % 4)) (Or.inl (iPow_ne_zero _))
            (fun x => by rw [Zi.zero_mul, Zi.zero_mul, Zi.add_zero, Zi.add_zero]; exact hne_pair repIdx j4 q1 q4 s1 s4 hq1 hq4 h x)
        have hne23 : j2 ≠ j3 := fun h =>
          scaled_rank4_dep_impossible s1 s2 s3 s4 hs1 hs2 hs3 hs4 hsp
            0 (iPow (q3 % 4)) (-iPow (q2 % 4)) 0 (Or.inr (Or.inl (iPow_ne_zero _)))
            (fun x => by rw [Zi.zero_mul, Zi.zero_mul, Zi.zero_add, Zi.add_zero]; exact hne_pair j2 j3 q2 q3 s2 s3 hq2 hq3 h x)
        have hne24 : j2 ≠ j4 := fun h =>
          scaled_rank4_dep_impossible s1 s2 s3 s4 hs1 hs2 hs3 hs4 hsp
            0 (iPow (q4 % 4)) 0 (-iPow (q2 % 4)) (Or.inr (Or.inl (iPow_ne_zero _)))
            (fun x => by rw [Zi.zero_mul, Zi.zero_mul, Zi.zero_add, Zi.add_zero]; exact hne_pair j2 j4 q2 q4 s2 s4 hq2 hq4 h x)
        have hne34 : j3 ≠ j4 := fun h =>
          scaled_rank4_dep_impossible s1 s2 s3 s4 hs1 hs2 hs3 hs4 hsp
            0 0 (iPow (q4 % 4)) (-iPow (q3 % 4)) (Or.inr (Or.inr (Or.inl (iPow_ne_zero _))))
            (fun x => by rw [Zi.zero_mul, Zi.zero_mul, Zi.zero_add, Zi.zero_add]; exact hne_pair j3 j4 q3 q4 s3 s4 hq3 hq4 h x)
        have hj2_gt : repIdx + 1 ≤ j2 := by omega
        have hj3_gt : repIdx + 1 ≤ j3 := by omega
        have hj4_gt : repIdx + 1 ≤ j4 := by omega
        -- Strip global phases `iPow q_m` into `(A_m, B_m)` and multiply by `invDiag`:
        obtain ⟨D, A1, A2, A3, A4, B1, B2, B3, B4, hD, hA, hB⟩ := hsp
        let u1 := wordToZi (orbRay repIdx)
        let u2 := wordToZi (orbRay j2)
        let u3 := wordToZi (orbRay j3)
        let u4 := wordToZi (orbRay j4)
        have mv : ∀ a b c : Zi, a * (b * c) = b * (a * c) := fun a b c => by rw [← Zi.mul_assoc, Zi.mul_comm a b, Zi.mul_assoc]
        have hAu : ∀ x, (A1 * iPow q1) * (invDiag x * u1 x) + (A2 * iPow q2) * (invDiag x * u2 x) +
            (A3 * iPow q3) * (invDiag x * u3 x) + (A4 * iPow q4) * (invDiag x * u4 x) = D * evenZi x := by
          intro x; have hx := congrArg (fun z => invDiag x * z) (hA x)
          rw [hq1 x, hq2 x, hq3 x, hq4 x, Zi.mul_add, Zi.mul_add, Zi.mul_add,
              mv _ A1, mv _ A2, mv _ A3, mv _ A4, mv _ D, invDiag_mul_E4 x,
              mv _ (iPow q1), mv _ (iPow q2), mv _ (iPow q3), mv _ (iPow q4),
              ← Zi.mul_assoc A1, ← Zi.mul_assoc A2, ← Zi.mul_assoc A3, ← Zi.mul_assoc A4] at hx
          exact hx
        have hBu : ∀ x, (B1 * iPow q1) * (invDiag x * u1 x) + (B2 * iPow q2) * (invDiag x * u2 x) +
            (B3 * iPow q3) * (invDiag x * u3 x) + (B4 * iPow q4) * (invDiag x * u4 x) = D * oddZi x := by
          intro x; have hx := congrArg (fun z => invDiag x * z) (hB x)
          rw [hq1 x, hq2 x, hq3 x, hq4 x, Zi.mul_add, Zi.mul_add, Zi.mul_add,
              mv _ B1, mv _ B2, mv _ B3, mv _ B4, mv _ D, invDiag_mul_O4 x,
              mv _ (iPow q1), mv _ (iPow q2), mv _ (iPow q3), mv _ (iPow q4),
              ← Zi.mul_assoc B1, ← Zi.mul_assoc B2, ← Zi.mul_assoc B3, ← Zi.mul_assoc B4] at hx
          exact hx
        have hqRepV := orbQ14_valid_all hRepLt
        obtain ⟨hpiv_nz, hpiv16, _⟩ := checkAddTbl_sound hqRepV hAddTbl
        have hq_nib : ∀ j (hj : j < 36720) (x : Fin 16),
            nibFast (orbQ14 j) x.val = (Zi.phi (q4Zi (wordToZi (orbRay j)) x)).val := fun j hj x => by
          rw [orbQ14_eq_toQ14Fast hj]; exact (toQ14Fast_nib (orbRay_valid_all hj)).2 x
        let pivF : Fin 16 := ⟨piv, hpiv16⟩
        have hpiv_phi : Zi.phi (q4Zi u1 pivF) ≠ 0 := by
          intro hz; apply hpiv_nz; rw [hq_nib repIdx hRepLt pivF, hz]; rfl
        have hplane := zi_split4_to_f5_plane (by decide : 2 ≤ 16) evenZi oddZi
          (fun x => invDiag x * u1 x) (fun x => invDiag x * u2 x)
          (fun x => invDiag x * u3 x) (fun x => invDiag x * u4 x)
          evenZi_0 oddZi_0 evenZi_1 oddZi_1
          (quotVecZi evenZi oddZi)
          (fun c1 c2 c3 c4 d h => q4Zi_kills_A c1 c2 c3 c4 d h)
          (fun c1 c2 c3 c4 d h => q4Zi_kills_B c1 c2 c3 c4 d h)
          D (A1 * iPow q1) (A2 * iPow q2) (A3 * iPow q3) (A4 * iPow q4)
          (B1 * iPow q1) (B2 * iPow q2) (B3 * iPow q3) (B4 * iPow q4)
          hD hAu hBu pivF hpiv_phi
        obtain ⟨hproj0, hprojEq⟩ := projKey_sound hqRepV ha1 ha2 ha3 ha4 hAddTbl
        have hqbar_eq : ∀ j (hj : j < 36720) (x : Fin 16),
            (⟨nibFast (orbQ14 j) x.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) -
              ⟨nibFast (orbQ14 j) piv % 5, Nat.mod_lt _ (by decide)⟩ *
              invFin5 ⟨nibFast (orbQ14 repIdx) piv, hqRepV.2 piv hpiv16⟩ *
              ⟨nibFast (orbQ14 repIdx) x.val, hqRepV.2 x.val x.isLt⟩ =
            Zi.phi (q4Zi (wordToZi (orbRay j)) x) -
              Zi.phi (q4Zi (wordToZi (orbRay j)) pivF) * invFin5 (Zi.phi (q4Zi u1 pivF)) * Zi.phi (q4Zi u1 x) := by
          intro j hj x
          have h1 : (⟨nibFast (orbQ14 j) x.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = Zi.phi (q4Zi (wordToZi (orbRay j)) x) :=
            Fin.ext (by rw [hq_nib j hj x]; exact Nat.mod_eq_of_lt (Zi.phi _).isLt)
          have h2 : (⟨nibFast (orbQ14 j) piv % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = Zi.phi (q4Zi (wordToZi (orbRay j)) pivF) :=
            Fin.ext (by rw [hq_nib j hj pivF]; exact Nat.mod_eq_of_lt (Zi.phi _).isLt)
          have h3 : (⟨nibFast (orbQ14 repIdx) piv, hqRepV.2 piv hpiv16⟩ : Fin 5) = Zi.phi (q4Zi u1 pivF) :=
            Fin.ext (hq_nib repIdx hRepLt pivF)
          have h4 : (⟨nibFast (orbQ14 repIdx) x.val, hqRepV.2 x.val x.isLt⟩ : Fin 5) = Zi.phi (q4Zi u1 x) :=
            Fin.ext (hq_nib repIdx hRepLt x)
          rw [h1, h2, h3, h4]
        have hp2 := hPeel j2 hj2_gt hj2lt
        have hp3 := hPeel j3 hj3_gt hj3lt
        have hp4 := hPeel j4 hj4_gt hj4lt
        have hknz : ∀ j, repIdx + 1 ≤ j → j < 36720 → projKey (orbQ14 j) a1 a2 a3 a4 (4 * piv) ≠ 0 := by
          intro j hj1 hj2 hz; have hp := hPeel j hj1 hj2; dsimp only at hp; rw [hProj, hz] at hp; cases hp
        rcases hplane with hz2 | hz3 | hz4 | ⟨α, β, hα, hβ, h32, h42⟩
        · exact hknz j2 hj2_gt hj2lt (hproj0 (orbQ14 j2) (orbQ14_valid_all hj2lt) (fun x => by dsimp only; rw [hqbar_eq j2 hj2lt x]; exact hz2 x))
        · exact hknz j3 hj3_gt hj3lt (hproj0 (orbQ14 j3) (orbQ14_valid_all hj3lt) (fun x => by dsimp only; rw [hqbar_eq j3 hj3lt x]; exact hz3 x))
        · exact hknz j4 hj4_gt hj4lt (hproj0 (orbQ14 j4) (orbQ14_valid_all hj4lt) (fun x => by dsimp only; rw [hqbar_eq j4 hj4lt x]; exact hz4 x))
        · have hk23 : projKey (orbQ14 j2) a1 a2 a3 a4 (4 * piv) = projKey (orbQ14 j3) a1 a2 a3 a4 (4 * piv) :=
            hprojEq (orbQ14 j2) (orbQ14 j3) (orbQ14_valid_all hj2lt) (orbQ14_valid_all hj3lt) α hα
              (fun x => by dsimp only; rw [hqbar_eq j3 hj3lt x, hqbar_eq j2 hj2lt x]; exact h32 x)
          have hk24 : projKey (orbQ14 j2) a1 a2 a3 a4 (4 * piv) = projKey (orbQ14 j4) a1 a2 a3 a4 (4 * piv) :=
            hprojEq (orbQ14 j2) (orbQ14 j4) (orbQ14_valid_all hj2lt) (orbQ14_valid_all hj4lt) β hβ
              (fun x => by dsimp only; rw [hqbar_eq j4 hj4lt x, hqbar_eq j2 hj2lt x]; exact h42 x)
          let k := projKey (orbQ14 j2) a1 a2 a3 a4 (4 * piv)
          have hk0 : Nat.beq k 0 = false := by
            cases hb : Nat.beq k 0; rfl; exact False.elim (hknz j2 hj2_gt hj2lt (Nat.eq_of_beq_eq_true hb))
          dsimp only at hp2 hp3 hp4
          rw [hProj] at hp2 hp3 hp4
          rw [← hk23] at hp3; rw [← hk24] at hp4
          change (if Nat.beq k 0 then false else _) = true at hp2 hp3 hp4
          simp only [hk0, Bool.false_eq_true, ite_false] at hp2 hp3 hp4
          change (if Nat.ble 49152 (ownerFn k) then _ else if Nat.ble 36720 (ownerFn k) then _ else _) = true at hp2 hp3 hp4
          cases hw49 : Nat.ble 49152 (ownerFn k) with
          | false =>
            simp only [hw49, Bool.false_eq_true, ite_false] at hp2 hp3 hp4
            cases hw36 : Nat.ble 36720 (ownerFn k) with
            | false =>
              simp only [hw36, Bool.false_eq_true, ite_false] at hp2 hp3 hp4
              exact hne23 ((Nat.eq_of_beq_eq_true hp2).symm.trans (Nat.eq_of_beq_eq_true hp3))
            | true =>
              simp only [hw36, ite_true] at hp2 hp3 hp4
              rcases Bool.or_eq_true_iff.mp hp2 with h2a | h2b <;>
              rcases Bool.or_eq_true_iff.mp hp3 with h3a | h3b <;>
              rcases Bool.or_eq_true_iff.mp hp4 with h4a | h4b
              · exact hne23 ((Nat.eq_of_beq_eq_true h2a).symm.trans (Nat.eq_of_beq_eq_true h3a))
              · exact hne23 ((Nat.eq_of_beq_eq_true h2a).symm.trans (Nat.eq_of_beq_eq_true h3a))
              · exact hne24 ((Nat.eq_of_beq_eq_true h2a).symm.trans (Nat.eq_of_beq_eq_true h4a))
              · exact hne34 ((Nat.eq_of_beq_eq_true h3b).symm.trans (Nat.eq_of_beq_eq_true h4b))
              · exact hne34 ((Nat.eq_of_beq_eq_true h3a).symm.trans (Nat.eq_of_beq_eq_true h4a))
              · exact hne24 ((Nat.eq_of_beq_eq_true h2b).symm.trans (Nat.eq_of_beq_eq_true h4b))
              · exact hne23 ((Nat.eq_of_beq_eq_true h2b).symm.trans (Nat.eq_of_beq_eq_true h3b))
              · exact hne23 ((Nat.eq_of_beq_eq_true h2b).symm.trans (Nat.eq_of_beq_eq_true h3b))
          | true =>
            simp only [hw49, ite_true] at hp2 hp3 hp4
            obtain ⟨d2, c20, c21, c22, hd2, hsp2⟩ := checkZiSpan3Packed_sound hp2
            obtain ⟨d3, c30, c31, c32, hd3, hsp3⟩ := checkZiSpan3Packed_sound hp3
            obtain ⟨d4, c40, c41, c42, hd4, hsp4⟩ := checkZiSpan3Packed_sound hp4
            let sb := subsFn (Nat.sub (ownerFn k) 49152)
            have hsp1 : ∀ x : Fin 16, (1 : Zi) * u1 x =
                1 * wordToZi repWord x + 0 * wordToZi (orbRay (Nat.land sb 65535)) x +
                0 * wordToZi (orbRay (Nat.shiftRight sb 16)) x := fun x => by
              dsimp only [u1]; rw [hRepWord, Zi.one_mul, Zi.zero_mul, Zi.zero_mul, Zi.add_zero, Zi.add_zero]
            obtain ⟨m1, m2, m3, m4, hm, hdepU⟩ := four_in_span3_dependent u1 u2 u3 u4
              (wordToZi repWord) (wordToZi (orbRay (Nat.land sb 65535))) (wordToZi (orbRay (Nat.shiftRight sb 16)))
              1 d2 d3 d4 (by decide) hd2 hd3 hd4
              1 0 0 c20 c21 c22 c30 c31 c32 c40 c41 c42 hsp1 hsp2 hsp3 hsp4
            have hinvP : ∀ q : Nat, iPow (4 - q % 4) * iPow q = 1 := fun q => by
              have hm4 : iPow q = iPow (q % 4) := by dsimp only [iPow]; rw [Nat.mod_mod]
              rw [hm4, ← iPow_add]
              have hch : ∀ r : Fin 4, iPow ((4 - r.val) + r.val) = 1 := by decide
              exact hch ⟨q % 4, Nat.mod_lt _ (by decide)⟩
            have hneM : ∀ (m : Zi) (q : Nat), m ≠ 0 → m * iPow (4 - q % 4) ≠ 0 :=
              fun m q hmz => zi_mul_nz hmz (iPow_ne_zero _)
            refine scaled_rank4_dep_impossible s1 s2 s3 s4 hs1 hs2 hs3 hs4 ⟨D, A1, A2, A3, A4, B1, B2, B3, B4, hD, hA, hB⟩
              (m1 * iPow (4 - q1 % 4)) (m2 * iPow (4 - q2 % 4)) (m3 * iPow (4 - q3 % 4)) (m4 * iPow (4 - q4 % 4)) ?_ ?_
            · rcases hm with h | h | h | h
              · exact Or.inl (hneM _ _ h)
              · exact Or.inr (Or.inl (hneM _ _ h))
              · exact Or.inr (Or.inr (Or.inl (hneM _ _ h)))
              · exact Or.inr (Or.inr (Or.inr (hneM _ _ h)))
            · intro x
              rw [hq1 x, hq2 x, hq3 x, hq4 x,
                  Zi.mul_assoc m1, ← Zi.mul_assoc (iPow (4 - q1 % 4)), hinvP q1, Zi.one_mul,
                  Zi.mul_assoc m2, ← Zi.mul_assoc (iPow (4 - q2 % 4)), hinvP q2, Zi.one_mul,
                  Zi.mul_assoc m3, ← Zi.mul_assoc (iPow (4 - q3 % 4)), hinvP q3, Zi.one_mul,
                  Zi.mul_assoc m4, ← Zi.mul_assoc (iPow (4 - q4 % 4)), hinvP q4, Zi.one_mul]
              exact hdepU x
      · -- Inductive step: `repIdx < idx < endIdx` -> follow BFS parent pointer via `applyGenInvZi g`!
        have hgt : repIdx + 1 ≤ idx := by omega
        have hp := hPar idx hgt hidx
        dsimp only [checkParStream] at hp
        obtain ⟨h123, hray_eq⟩ := Bool.and_eq_true_iff.mp hp
        obtain ⟨h12, hp_lt_b⟩ := Bool.and_eq_true_iff.mp h123
        obtain ⟨hg_le_b, hp_ge_b⟩ := Bool.and_eq_true_iff.mp h12
        let pw := orbParent idx
        let ph := Nat.land pw 3
        let g := Nat.land (Nat.shiftRight pw 2) 7
        let par := Nat.shiftRight pw 5
        have hp_lt : par < idx := by
          have hle : par + 1 ≤ idx := Nat.ble_eq.mp hp_lt_b
          omega
        have hpar_lt36720 : par < 36720 := by omega
        have hsc_eq : scaleRawFast ph (applyGenFast g (orbRay par)) = orbRay idx := Nat.eq_of_beq_eq_true hray_eq
        obtain ⟨hgv, hgz⟩ := applyGenFast_sound g (orbRay_valid_all hpar_lt36720)
        obtain ⟨_, hscz⟩ := validF5Word_scaleRawFast hgv ph
        obtain ⟨q1, hq1⟩ := h1eq
        obtain ⟨q', _, hq'⟩ := applyGenInvZi_scale g (q1 + ph) (applyGenZi g (wordToZi (orbRay par)))
        refine ih' par hp_lt (by omega)
          (applyGenInvZi g s1) (applyGenInvZi g s2) (applyGenInvZi g s3) (applyGenInvZi g s4)
          (applyGenInvZi_isStab4 g hs1) (applyGenInvZi_isStab4 g hs2)
          (applyGenInvZi_isStab4 g hs3) (applyGenInvZi_isStab4 g hs4)
          ⟨q', fun x => ?_⟩ (applyGenInvZi_preserves_split4 g hsp)
        have hs1_fn : s1 = fun y => iPow (q1 + ph) * applyGenZi g (wordToZi (orbRay par)) y := by
          funext y; rw [hq1 y, ← hsc_eq, hscz y, hgz y, ← Zi.mul_assoc, ← iPow_add]
        rw [hs1_fn, hq' x, applyGenInvZi_cancel g (wordToZi (orbRay par)) x]

-- ============================================================================
-- 5. 84-ORBIT CHAIN & THEOREM 1 (`fourTermT4_mem_S4`)
-- ============================================================================

theorem peel_all_84 :
    ∀ idx < 36596, ∀ s1 s2 s3 s4,
      IsStabilizerState4 s1 → IsStabilizerState4 s2 → IsStabilizerState4 s3 → IsStabilizerState4 s4 →
      (∃ q, ∀ x, s1 x = iPow q * wordToZi (orbRay idx) x) →
      HasRank4ZiSplit4 s1 s2 s3 s4 → False := by
  have h : ∀ idx < 0, ∀ s1 s2 s3 s4,
      IsStabilizerState4 s1 → IsStabilizerState4 s2 → IsStabilizerState4 s3 → IsStabilizerState4 s4 →
      (∃ q, ∀ x, s1 x = iPow q * wordToZi (orbRay idx) x) →
      HasRank4ZiSplit4 s1 s2 s3 s4 → False := fun idx hi => False.elim (Nat.not_lt_zero idx hi)
  have h := peel_orbit_step 0 0 1536 0x44111111 3 0x3333333322404000 0x1111111144303000 0x4444444411202000 0x2222222233101000 proj_0 owner_0 subs_0 pairs_0 wit_0 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_0 orbPar_ok_0 peel_ok_0 h
  have h := peel_orbit_step 1 1536 3072 0x33221111 3 0x3333333311024000 0x1111111122043000 0x4444444433012000 0x2222222244031000 proj_1 owner_1 subs_1 pairs_1 wit_1 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_1 orbPar_ok_1 peel_ok_1 h
  have h := peel_orbit_step 2 3072 4608 0x3322000000001111 3 0x2100333333334000 0x4200111111113000 0x1300444444442000 0x3400222222221000 proj_2 owner_2 subs_2 pairs_2 wit_2 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_2 orbPar_ok_2 peel_ok_2 h
  have h := peel_orbit_step 3 4608 6144 0x41110041000011 2 0x4412224412444400 0x3324443324333300 0x2231112231222200 0x1143331143111100 proj_3 owner_3 subs_3 pairs_3 wit_3 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_3 orbPar_ok_3 peel_ok_3 h
  have h := peel_orbit_step 4 6144 7680 0x41110014000011 2 0x4412224421444400 0x3324443342333300 0x2231112213222200 0x1143331134111100 proj_4 owner_4 subs_4 pairs_4 wit_4 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_4 orbPar_ok_4 peel_ok_4 h
  have h := peel_orbit_step 5 7680 9216 0x1144441111111111 3 0x1422224044404000 0x2344443033303000 0x3211112022202000 0x4133331011101000 proj_5 owner_5 subs_5 pairs_5 wit_5 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_5 orbPar_ok_5 peel_ok_5 h
  have h := peel_orbit_step 6 9216 10752 0x2233222244111111 3 0x4011000222404000 0x3022000444303000 0x2033000111202000 0x1044000333101000 proj_6 owner_6 subs_6 pairs_6 wit_6 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_6 orbPar_ok_6 peel_ok_6 h
  have h := peel_orbit_step 7 10752 12288 0x3232332214411111 3 0x2010110242204000 0x4020220434403000 0x1030330121102000 0x3040440313301000 proj_7 owner_7 subs_7 pairs_7 wit_7 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_7 orbPar_ok_7 peel_ok_7 h
  have h := peel_orbit_step 8 12288 13824 0x2323332214411111 3 0x4101110242204000 0x3202220434403000 0x2303330121102000 0x1404440313301000 proj_8 owner_8 subs_8 pairs_8 wit_8 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_8 orbPar_ok_8 peel_ok_8 h
  have h := peel_orbit_step 9 13824 15360 0x4411444444111111 3 0x244222122404000 0x433444244303000 0x122111311202000 0x311333433101000 proj_9 owner_9 subs_9 pairs_9 wit_9 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_9 orbPar_ok_9 peel_ok_9 h
  have h := peel_orbit_step 10 15360 16128 0x33324111 3 0x1111111122244000 0x2222222244433000 0x3333333311122000 0x4444444433311000 proj_10 owner_10 subs_10 pairs_10 wit_10 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_10 orbPar_ok_10 peel_ok_10 h
  have h := peel_orbit_step 11 16128 16896 0x4114414144111111 3 0x442242022404000 0x334434044303000 0x221121011202000 0x113313033101000 proj_11 owner_11 subs_11 pairs_11 wit_11 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_11 orbPar_ok_11 peel_ok_11 h
  have h := peel_orbit_step 12 16896 17664 0x3333222211111111 3 0x2111000244404000 0x4222000433303000 0x1333000122202000 0x3444000311101000 proj_12 owner_12 subs_12 pairs_12 wit_12 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_12 orbPar_ok_12 peel_ok_12 h
  have h := peel_orbit_step 13 17664 18432 0x11110044000011 2 0x4422224411444400 0x3344443322333300 0x2211112233222200 0x1133331144111100 proj_13 owner_13 subs_13 pairs_13 wit_13 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_13 orbPar_ok_13 peel_ok_13 h
  have h := peel_orbit_step 14 18432 19200 0x3333332244111111 3 0x2111110222404000 0x4222220444303000 0x1333330111202000 0x3444440333101000 proj_14 owner_14 subs_14 pairs_14 wit_14 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_14 orbPar_ok_14 peel_ok_14 h
  have h := peel_orbit_step 15 19200 19968 0x2332323244111111 3 0x4110101222404000 0x3220202444303000 0x2330303111202000 0x1440404333101000 proj_15 owner_15 subs_15 pairs_15 wit_15 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_15 orbPar_ok_15 peel_ok_15 h
  have h := peel_orbit_step 16 19968 20736 0x3223323244111111 3 0x2001101222404000 0x4002202444303000 0x1003303111202000 0x3004404333101000 proj_16 owner_16 subs_16 pairs_16 wit_16 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_16 orbPar_ok_16 peel_ok_16 h
  have h := peel_orbit_step 17 20736 21504 0x4411000000001111 3 0x244333333334000 0x433111111113000 0x122444444442000 0x311222222221000 proj_17 owner_17 subs_17 pairs_17 wit_17 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_17 orbPar_ok_17 peel_ok_17 h
  have h := peel_orbit_step 18 21504 22272 0x1411000000004111 3 0x2433111111114000 0x4311222222223000 0x1244333333332000 0x3122444444441000 proj_18 owner_18 subs_18 pairs_18 wit_18 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_18 orbPar_ok_18 peel_ok_18 h
  have h := peel_orbit_step 19 22272 23040 0x3333233214411111 3 0x2111011242204000 0x4222022434403000 0x1333033121102000 0x3444044313301000 proj_19 owner_19 subs_19 pairs_19 wit_19 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_19 orbPar_ok_19 peel_ok_19 h
  have h := peel_orbit_step 20 23040 23808 0x4444111111111111 3 0x222444044404000 0x444333033303000 0x111222022202000 0x333111011101000 proj_20 owner_20 subs_20 pairs_20 wit_20 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_20 orbPar_ok_20 peel_ok_20 h
  have h := peel_orbit_step 21 23808 24576 0x1111114444111111 3 0x1444442122404000 0x2333334244303000 0x3222221311202000 0x4111113433101000 proj_21 owner_21 subs_21 pairs_21 wit_21 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_21 orbPar_ok_21 peel_ok_21 h
  have h := peel_orbit_step 22 24576 25344 0x2233444433221111 3 0x4011222111024000 0x3022444222043000 0x2033111333012000 0x1044333444031000 proj_22 owner_22 subs_22 pairs_22 wit_22 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_22 orbPar_ok_22 peel_ok_22 h
  have h := peel_orbit_step 23 25344 25728 0x1111000000001111 3 0x1444333333334000 0x2333111111113000 0x3222444444442000 0x4111222222221000 proj_23 owner_23 subs_23 pairs_23 wit_23 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_23 orbPar_ok_23 peel_ok_23 h
  have h := peel_orbit_step 24 25728 26112 0x41000011 2 0x4444444412444400 0x3333333324333300 0x2222222231222200 0x1111111143111100 proj_24 owner_24 subs_24 pairs_24 wit_24 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_24 orbPar_ok_24 peel_ok_24 h
  have h := peel_orbit_step 25 26112 26496 0x1441000000001111 3 0x1224333333334000 0x2443111111113000 0x3112444444442000 0x4331222222221000 proj_25 owner_25 subs_25 pairs_25 wit_25 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_25 orbPar_ok_25 peel_ok_25 h
  have h := peel_orbit_step 26 26496 26880 0x32000011 2 0x4444444430444400 0x3333333310333300 0x2222222240222200 0x1111111120111100 proj_26 owner_26 subs_26 pairs_26 wit_26 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_26 orbPar_ok_26 peel_ok_26 h
  have h := peel_orbit_step 27 26880 27264 0x1104001 3 0x1001011003304000 0x2002022001103000 0x3003033004402000 0x4004044002201000 proj_27 owner_27 subs_27 pairs_27 wit_27 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_27 orbPar_ok_27 peel_ok_27 h
  have h := peel_orbit_step 28 27264 27648 0x3211000000003211 2 0x4033111111112400 0x3011222222224300 0x2044333333331200 0x1022444444443100 proj_28 owner_28 subs_28 pairs_28 wit_28 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_28 orbPar_ok_28 peel_ok_28 h
  have h := peel_orbit_step 29 27648 28032 0x3341000000003211 2 0x4243111111112400 0x3431222222224300 0x2124333333331200 0x1312444444443100 proj_29 owner_29 subs_29 pairs_29 wit_29 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_29 orbPar_ok_29 peel_ok_29 h
  have h := peel_orbit_step 30 28032 28416 0x100100000100001 3 0x4304344004204000 0x3103133003403000 0x2402422002102000 0x1201211001301000 proj_30 owner_30 subs_30 pairs_30 wit_30 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_30 orbPar_ok_30 peel_ok_30 h
  have h := peel_orbit_step 31 28416 28800 0x100400000100001 3 0x4304244004204000 0x3103433003403000 0x2402122002102000 0x1201311001301000 proj_31 owner_31 subs_31 pairs_31 wit_31 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_31 orbPar_ok_31 peel_ok_31 h
  have h := peel_orbit_step 32 28800 29184 0x1111 3 0x3333333333334000 0x1111111111113000 0x4444444444442000 0x2222222222221000 proj_32 owner_32 subs_32 pairs_32 wit_32 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_32 orbPar_ok_32 peel_ok_32 h
  have h := peel_orbit_step 33 29184 29568 0x3211 2 0x1111111111112400 0x2222222222224300 0x3333333333331200 0x4444444444443100 proj_33 owner_33 subs_33 pairs_33 wit_33 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_33 orbPar_ok_33 peel_ok_33 h
  have h := peel_orbit_step 34 29568 29952 0x4114323233221111 3 0x442101211024000 0x334202422043000 0x221303133012000 0x113404344031000 proj_34 owner_34 subs_34 pairs_34 wit_34 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_34 orbPar_ok_34 peel_ok_34 h
  have h := peel_orbit_step 35 29952 30336 0x11000011 2 0x4444444422444400 0x3333333344333300 0x2222222211222200 0x1111111133111100 proj_35 owner_35 subs_35 pairs_35 wit_35 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_35 orbPar_ok_35 peel_ok_35 h
  have h := peel_orbit_step 36 30336 30592 0x3223233211111111 3 0x2001011244404000 0x4002022433303000 0x1003033122202000 0x3004044311101000 proj_36 owner_36 subs_36 pairs_36 wit_36 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_36 orbPar_ok_36 peel_ok_36 h
  have h := peel_orbit_step 37 30592 30848 0x11110011000011 2 0x4422224422444400 0x3344443344333300 0x2211112211222200 0x1133331133111100 proj_37 owner_37 subs_37 pairs_37 wit_37 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_37 orbPar_ok_37 peel_ok_37 h
  have h := peel_orbit_step 38 30848 31104 0x2333333244414111 3 0x3222222444404000 0x1444444333303000 0x4111111222202000 0x2333333111101000 proj_38 owner_38 subs_38 pairs_38 wit_38 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_38 orbPar_ok_38 peel_ok_38 h
  have h := peel_orbit_step 39 31104 31360 0x1100000000000011 2 0x3244444444444400 0x1433333333333300 0x4122222222222200 0x2311111111111100 proj_39 owner_39 subs_39 pairs_39 wit_39 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_39 orbPar_ok_39 peel_ok_39 h
  have h := peel_orbit_step 40 31360 31616 0x4114144111111111 3 0x442422044404000 0x334344033303000 0x221211022202000 0x113133011101000 proj_40 owner_40 subs_40 pairs_40 wit_40 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_40 orbPar_ok_40 peel_ok_40 h
  have h := peel_orbit_step 41 31616 31872 0x11111111 3 0x3333333344404000 0x1111111133303000 0x4444444422202000 0x2222222211101000 proj_41 owner_41 subs_41 pairs_41 wit_41 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_41 orbPar_ok_41 peel_ok_41 h
  have h := peel_orbit_step 42 31872 32128 0x4100000000000011 2 0x244444444444400 0x433333333333300 0x122222222222200 0x311111111111100 proj_42 owner_42 subs_42 pairs_42 wit_42 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_42 orbPar_ok_42 peel_ok_42 h
  have h := peel_orbit_step 43 32128 32320 0x4423000000003211 2 0x402111111112400 0x304222222224300 0x201333333331200 0x103444444443100 proj_43 owner_43 subs_43 pairs_43 wit_43 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_43 orbPar_ok_43 peel_ok_43 h
  have h := peel_orbit_step 44 32320 32512 0x33000011 2 0x4444444433444400 0x3333333311333300 0x2222222244222200 0x1111111122111100 proj_44 owner_44 subs_44 pairs_44 wit_44 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_44 orbPar_ok_44 peel_ok_44 h
  have h := peel_orbit_step 45 32512 32704 0x2332000000001111 3 0x4110333333334000 0x3220111111113000 0x2330444444442000 0x1440222222221000 proj_45 owner_45 subs_45 pairs_45 wit_45 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_45 orbPar_ok_45 peel_ok_45 h
  have h := peel_orbit_step 46 32704 32896 0x3333000000001111 3 0x2111333333334000 0x4222111111113000 0x1333444444442000 0x3444222222221000 proj_46 owner_46 subs_46 pairs_46 wit_46 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_46 orbPar_ok_46 peel_ok_46 h
  have h := peel_orbit_step 47 32896 33088 0x3223000000001111 3 0x2001333333334000 0x4002111111113000 0x1003444444442000 0x3004222222221000 proj_47 owner_47 subs_47 pairs_47 wit_47 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_47 orbPar_ok_47 peel_ok_47 h
  have h := peel_orbit_step 48 33088 33280 0x1001011004401001 3 0x1004044002204000 0x2003033004403000 0x3002022001102000 0x4001011003301000 proj_48 owner_48 subs_48 pairs_48 wit_48 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_48 orbPar_ok_48 peel_ok_48 h
  have h := peel_orbit_step 49 33280 33472 0x3002011003201001 3 0x2000044001004000 0x4000033002003000 0x1000022003002000 0x3000011004001000 proj_49 owner_49 subs_49 pairs_49 wit_49 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_49 orbPar_ok_49 peel_ok_49 h
  have h := peel_orbit_step 50 33472 33664 0x2222233214411111 3 0x4000011242204000 0x3000022434403000 0x2000033121102000 0x1000044313301000 proj_50 owner_50 subs_50 pairs_50 wit_50 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_50 orbPar_ok_50 peel_ok_50 h
  have h := peel_orbit_step 51 33664 33856 0x22000011 2 0x4444444400444400 0x3333333300333300 0x2222222200222200 0x1111111100111100 proj_51 owner_51 subs_51 pairs_51 wit_51 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_51 orbPar_ok_51 peel_ok_51 h
  have h := peel_orbit_step 52 33856 34048 0x2222000000001111 3 0x4000333333334000 0x3000111111113000 0x2000444444442000 0x1000222222221000 proj_52 owner_52 subs_52 pairs_52 wit_52 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_52 orbPar_ok_52 peel_ok_52 h
  have h := peel_orbit_step 53 34048 34240 0x1422000000003211 2 0x2400111111112400 0x4300222222224300 0x1200333333331200 0x3100444444443100 proj_53 owner_53 subs_53 pairs_53 wit_53 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_53 orbPar_ok_53 peel_ok_53 h
  have h := peel_orbit_step 54 34240 34432 0x1441414144111111 3 0x1224242022404000 0x2443434044303000 0x3112121011202000 0x4331313033101000 proj_54 owner_54 subs_54 pairs_54 wit_54 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_54 orbPar_ok_54 peel_ok_54 h
  have h := peel_orbit_step 55 34432 34624 0x1132000000003211 2 0x2320111111112400 0x4140222222224300 0x1410333333331200 0x3230444444443100 proj_55 owner_55 subs_55 pairs_55 wit_55 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_55 orbPar_ok_55 peel_ok_55 h
  have h := peel_orbit_step 56 34624 34816 0x4111333233324111 3 0x333222422244000 0x111444344433000 0x444111211122000 0x222333133311000 proj_56 owner_56 subs_56 pairs_56 wit_56 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_56 orbPar_ok_56 peel_ok_56 h
  have h := peel_orbit_step 57 34816 35008 0x4133000000003211 2 0x322111111112400 0x144222222224300 0x411333333331200 0x233444444443100 proj_57 owner_57 subs_57 pairs_57 wit_57 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_57 orbPar_ok_57 peel_ok_57 h
  have h := peel_orbit_step 58 35008 35136 0x11 2 0x4444444444444400 0x3333333333333300 0x2222222222222200 0x1111111111111100 proj_58 owner_58 subs_58 pairs_58 wit_58 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_58 orbPar_ok_58 peel_ok_58 h
  have h := peel_orbit_step 59 35136 35264 0x1101001 3 0x3003033004404000 0x1001011003303000 0x4004044002202000 0x2002022001101000 proj_59 owner_59 subs_59 pairs_59 wit_59 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_59 orbPar_ok_59 peel_ok_59 h
  have h := peel_orbit_step 60 35264 35392 0x10000001 3 0x4004044034404000 0x3003033013303000 0x2002022042202000 0x1001011021101000 proj_60 owner_60 subs_60 pairs_60 wit_60 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_60 orbPar_ok_60 peel_ok_60 h
  have h := peel_orbit_step 61 35392 35488 0x2002011003301001 3 0x4000044001104000 0x3000033002203000 0x2000022003302000 0x1000011004401000 proj_61 owner_61 subs_61 pairs_61 wit_61 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_61 orbPar_ok_61 peel_ok_61 h
  have h := peel_orbit_step 62 35488 35584 0x4004011001404001 3 0x4033003404000 0x3011001303000 0x2044004202000 0x1022002101000 proj_62 owner_62 subs_62 pairs_62 wit_62 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_62 orbPar_ok_62 peel_ok_62 h
  have h := peel_orbit_step 63 35584 35680 0x3003011002304001 3 0x4002033000204000 0x3004011000403000 0x2001044000102000 0x1003022000301000 proj_63 owner_63 subs_63 pairs_63 wit_63 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_63 orbPar_ok_63 peel_ok_63 h
  have h := peel_orbit_step 64 35680 35776 0x4001011004101001 3 0x4044002404000 0x3033004303000 0x2022001202000 0x1011003101000 proj_64 owner_64 subs_64 pairs_64 wit_64 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_64 orbPar_ok_64 peel_ok_64 h
  have h := peel_orbit_step 65 35776 35872 0x3000020000100001 3 0x1004004004204000 0x2003003003403000 0x3002002002102000 0x4001001001301000 proj_65 owner_65 subs_65 pairs_65 wit_65 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_65 orbPar_ok_65 peel_ok_65 h
  have h := peel_orbit_step 66 35872 35968 0x1001 3 0x3003033003304000 0x1001011001103000 0x4004044004402000 0x2002022002201000 proj_66 owner_66 subs_66 pairs_66 wit_66 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_66 orbPar_ok_66 peel_ok_66 h
  have h := peel_orbit_step 67 35968 36032 0x4001011004404001 3 0x3033004404000 0x1011003303000 0x4044002202000 0x2022001101000 proj_67 owner_67 subs_67 pairs_67 wit_67 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_67 orbPar_ok_67 peel_ok_67 h
  have h := peel_orbit_step 68 36032 36096 0x3003011003301001 3 0x2001044001104000 0x4002033002203000 0x1003022003302000 0x3004011004401000 proj_68 owner_68 subs_68 pairs_68 wit_68 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_68 orbPar_ok_68 peel_ok_68 h
  have h := peel_orbit_step 69 36096 36144 0x1004011001104001 3 0x2004033003304000 0x4003011001103000 0x1002044004402000 0x3001022002201000 proj_69 owner_69 subs_69 pairs_69 wit_69 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_69 orbPar_ok_69 peel_ok_69 h
  have h := peel_orbit_step 70 36144 36192 0x1000010000100001 3 0x3004024004204000 0x1003043003403000 0x4002012002102000 0x2001031001301000 proj_70 owner_70 subs_70 pairs_70 wit_70 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_70 orbPar_ok_70 peel_ok_70 h
  have h := peel_orbit_step 71 36192 36240 0x2000020000100001 3 0x2004004004204000 0x4003003003403000 0x1002002002102000 0x3001001001301000 proj_71 owner_71 subs_71 pairs_71 wit_71 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_71 orbPar_ok_71 peel_ok_71 h
  have h := peel_orbit_step 72 36240 36288 0x2001 5 0x4004044004400000 0x3003033003300000 0x2002022002200000 0x1001011001100000 proj_72 owner_72 subs_72 pairs_72 wit_72 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_72 orbPar_ok_72 peel_ok_72 h
  have h := peel_orbit_step 73 36288 36336 0x3000030000100001 3 0x1004034004204000 0x2003013003403000 0x3002042002102000 0x4001021001301000 proj_73 owner_73 subs_73 pairs_73 wit_73 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_73 orbPar_ok_73 peel_ok_73 h
  have h := peel_orbit_step 74 36336 36384 0x1000020000200001 3 0x3004004004004000 0x1003003003003000 0x4002002002002000 0x2001001001001000 proj_74 owner_74 subs_74 pairs_74 wit_74 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_74 orbPar_ok_74 peel_ok_74 h
  have h := peel_orbit_step 75 36384 36432 0x3002011003304001 3 0x4000033002204000 0x3000011004403000 0x2000044001102000 0x1000022003301000 proj_75 owner_75 subs_75 pairs_75 wit_75 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_75 orbPar_ok_75 peel_ok_75 h
  have h := peel_orbit_step 76 36432 36480 0x3001 3 0x2002022002204000 0x4004044004403000 0x1001011001102000 0x3003033003301000 proj_76 owner_76 subs_76 pairs_76 wit_76 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_76 orbPar_ok_76 peel_ok_76 h
  have h := peel_orbit_step 77 36480 36504 0x1000030000200001 3 0x3004034004004000 0x1003013003003000 0x4002042002002000 0x2001021001001000 proj_77 owner_77 subs_77 pairs_77 wit_77 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_77 orbPar_ok_77 peel_ok_77 h
  have h := peel_orbit_step 78 36504 36528 0x4000010000100001 3 0x4024004204000 0x3043003403000 0x2012002102000 0x1031001301000 proj_78 owner_78 subs_78 pairs_78 wit_78 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_78 orbPar_ok_78 peel_ok_78 h
  have h := peel_orbit_step 79 36528 36552 0x1000040000100001 3 0x3004014004204000 0x1003023003403000 0x4002032002102000 0x2001041001301000 proj_79 owner_79 subs_79 pairs_79 wit_79 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_79 orbPar_ok_79 peel_ok_79 h
  have h := peel_orbit_step 80 36552 36568 0x1 3 0x4004044004404000 0x3003033003303000 0x2002022002202000 0x1001011001101000 proj_80 owner_80 subs_80 pairs_80 wit_80 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_80 orbPar_ok_80 peel_ok_80 h
  have h := peel_orbit_step 81 36568 36580 0x4000030000300001 3 0x4034004304000 0x3013003103000 0x2042002402000 0x1021001201000 proj_81 owner_81 subs_81 pairs_81 wit_81 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_81 orbPar_ok_81 peel_ok_81 h
  have h := peel_orbit_step 82 36580 36588 0x1000000000000001 3 0x3004044004404000 0x1003033003303000 0x4002022002202000 0x2001011001101000 proj_82 owner_82 subs_82 pairs_82 wit_82 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_82 orbPar_ok_82 peel_ok_82 h
  have h := peel_orbit_step 83 36588 36596 0x4000000000000001 3 0x4044004404000 0x3033003303000 0x2022002202000 0x1011001101000 proj_83 owner_83 subs_83 pairs_83 wit_83 rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) addTbl_ok_83 orbPar_ok_83 peel_ok_83 h
  exact h

/-- THEOREM 1 (EXACT 4-QUBIT CLASSIFICATION OVER ANY `Cyclo8Ring R`, incl. `C`):
    In ANY 4-term stabilizer decomposition of `|T⟩^⊗4` over any `Cyclo8Ring R`,
    EVERY constituent stabilizer state lies in the 5-orbit / 124-ray family
    `S_4 = { orbRay (36596 + k) | k < 124 }` up to global phase `i^q`. -/
theorem fourTermT4_mem_S4 {R : Type} (C : Cyclo8Ring R)
    (s1 s2 s3 s4 : Fin 16 → Zi)
    (h1 : IsStabilizerState4 s1) (h2 : IsStabilizerState4 s2)
    (h3 : IsStabilizerState4 s3) (h4 : IsStabilizerState4 s4)
    (c1 c2 c3 c4 : R)
    (hspan : ∀ x : Fin 16,
      C.add (C.add (C.add (C.mul c1 (C.ofZi (s1 x))) (C.mul c2 (C.ofZi (s2 x))))
                   (C.mul c3 (C.ofZi (s3 x))))
            (C.mul c4 (C.ofZi (s4 x))) =
      C.add (C.ofZi (E4 x)) (C.mul C.zeta8 (C.ofZi (O4 x)))) :
    (∃ k < 124, ∃ q < 4, ∀ x : Fin 16, s1 x = iPow q * wordToZi (orbRay (36596 + k)) x) ∧
    (∃ k < 124, ∃ q < 4, ∀ x : Fin 16, s2 x = iPow q * wordToZi (orbRay (36596 + k)) x) ∧
    (∃ k < 124, ∃ q < 4, ∀ x : Fin 16, s3 x = iPow q * wordToZi (orbRay (36596 + k)) x) ∧
    (∃ k < 124, ∃ q < 4, ∀ x : Fin 16, s4 x = iPow q * wordToZi (orbRay (36596 + k)) x) := by
  obtain ⟨D, A1, A2, A3, A4, B1, B2, B3, B4, hD, hA, hB⟩ :=
    ring_to_zi_split4 C s1 s2 s3 s4 E4 O4 c1 c2 c3 c4 hspan
  have hsp : HasRank4ZiSplit4 s1 s2 s3 s4 := ⟨D, A1, A2, A3, A4, B1, B2, B3, B4, hD, hA, hB⟩
  have hmem : ∀ (u1 u2 u3 u4 : Fin 16 → Zi),
      IsStabilizerState4 u1 → IsStabilizerState4 u2 → IsStabilizerState4 u3 → IsStabilizerState4 u4 →
      HasRank4ZiSplit4 u1 u2 u3 u4 →
      ∃ k < 124, ∃ q < 4, ∀ x : Fin 16, u1 x = iPow q * wordToZi (orbRay (36596 + k)) x := by
    intro u1 u2 u3 u4 hu1 hu2 hu3 hu4 husp
    obtain ⟨idx, hlt, q, hq, hu1eq⟩ := stabilizerState4_in_orbRay hu1
    have hge : 36596 ≤ idx := by
      rcases Decidable.em (idx < 36596) with hlt' | hlt'
      · exact False.elim (peel_all_84 idx hlt' u1 u2 u3 u4 hu1 hu2 hu3 hu4 ⟨q, hu1eq⟩ husp)
      · omega
    refine ⟨idx - 36596, by omega, q, hq, fun x => ?_⟩
    have heq : 36596 + (idx - 36596) = idx := by omega
    rw [heq]; exact hu1eq x
  exact ⟨hmem s1 s2 s3 s4 h1 h2 h3 h4 hsp,
         hmem s2 s1 s3 s4 h2 h1 h3 h4 (split4_swap12 hsp),
         hmem s3 s2 s1 s4 h3 h2 h1 h4 (split4_swap13 hsp),
         hmem s4 s2 s3 s1 h4 h2 h3 h1 (split4_swap14 hsp)⟩

end Wirkung.StabilizerRankT5.Peel
