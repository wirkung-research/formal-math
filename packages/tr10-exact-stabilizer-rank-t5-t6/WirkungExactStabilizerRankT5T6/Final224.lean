import WirkungExactStabilizerRankT5T6.Core
import WirkungExactStabilizerRankT5T6.Galois65537
import WirkungExactStabilizerRankT5T6.PauliProj
import WirkungExactStabilizerRankT5T6.Rays5Classify
import WirkungExactStabilizerRankT5T6.HexBucket
import WirkungExactStabilizerRankT5T6.Final224Orbits
import WirkungExactStabilizerRankT5T6.Final224Data1
import WirkungExactStabilizerRankT5T6.Final224Data2
import WirkungExactStabilizerRankT5T6.Final224Data3
import WirkungExactStabilizerRankT5T6.Final224Data4
import WirkungExactStabilizerRankT5T6.Final224Data5
import WirkungExactStabilizerRankT5T6.Final224Data6

namespace Wirkung.ExactStabilizerRankT5T6.Final224

open Wirkung.ExactStabilizerRankT5T6
open Wirkung.ExactStabilizerRankT5T6.Galois65537
open Wirkung.ExactStabilizerRankT5T6.PauliProj
open Wirkung.ExactStabilizerRankT5T6.Rays5Classify
open Wirkung.ExactStabilizerRankT5T6.HexBucket
open Wirkung.ExactStabilizerRankT5T6.Final224Orbits
open Wirkung.ExactStabilizerRankT5T6.Final224Data1
open Wirkung.ExactStabilizerRankT5T6.Final224Data2
open Wirkung.ExactStabilizerRankT5T6.Final224Data3
open Wirkung.ExactStabilizerRankT5T6.Final224Data4
open Wirkung.ExactStabilizerRankT5T6.Final224Data5
open Wirkung.ExactStabilizerRankT5T6.Final224Data6

private theorem E5Hex_lt : E5Hex < 2 ^ 544 := by
  have h : E5Hex < 1 <<< 544 := by decide
  rw [Nat.shiftLeft_eq, Nat.one_mul] at h; exact h
private theorem O5Hex_lt : O5Hex < 2 ^ 544 := by
  have h : O5Hex < 1 <<< 544 := by decide
  rw [Nat.shiftLeft_eq, Nat.one_mul] at h; exact h
private theorem ray224Hex_lt (i : Nat) : ray224Hex i < 2 ^ 544 := by
  unfold ray224Hex sliceAt mask544
  have h : (1 <<< 544) - 1 = 2 ^ 544 - 1 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [h, and_two_pow_sub_one_eq_mod_c]
  exact Nat.mod_lt _ (Nat.two_pow_pos 544)

private theorem sliceAt_cons_zero (v rest : Nat) (hv : v < 2 ^ 544) :
    sliceAt (v + (rest <<< 544)) 544 mask544 0 = v := by
  unfold sliceAt mask544
  rw [Nat.zero_mul, Nat.shiftRight_zero, Nat.shiftLeft_eq rest 544, Nat.shiftLeft_eq 1 544, Nat.one_mul,
      and_two_pow_sub_one_eq_mod_c, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

private theorem sliceAt_cons_succ (v rest i : Nat) (hv : v < 2 ^ 544) :
    sliceAt (v + (rest <<< 544)) 544 mask544 (i + 1) = sliceAt rest 544 mask544 i := by
  unfold sliceAt mask544
  have h1 : (i + 1) * 544 = 544 + i * 544 := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [h1, Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      Nat.shiftLeft_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 544),
      Nat.div_eq_of_lt hv, Nat.zero_add, ← Nat.shiftRight_eq_div_pow]

private theorem sliceAt_single (v : Nat) (hv : v < 2 ^ 544) :
    sliceAt v 544 mask544 0 = v := by
  unfold sliceAt mask544
  rw [Nat.zero_mul, Nat.shiftRight_zero, Nat.shiftLeft_eq, Nat.one_mul,
      and_two_pow_sub_one_eq_mod_c, Nat.mod_eq_of_lt hv]

private theorem ray224Zi_l1 (i : Fin 224) (x : Fin 32) : Zi.l1 (ray224Zi i x) ≤ 1 := by
  unfold ray224Zi
  have hpow : ∀ q, Zi.l1 (Zi.powI q) ≤ 1 := fun q => by
    unfold Zi.powI; have : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  split
  · split <;> decide
  · split
    · dsimp only; split
      · decide
      · split; exact hpow _; decide
    · dsimp only; split <;> exact hpow _

theorem applyGen_decomp {R : Type} [Cyclo8Ring R] {k : Nat}
    (g : Fin 9) (idx : Fin k → Fin 224) (c : Fin k → R)
    (hdecomp : ∀ x : Fin 32,
      sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (ray224Zi (idx j) x))) = tState 5 x) :
    ∃ c' : Fin k → R, ∀ x : Fin 32,
      sumR k (fun j => Cyclo8Ring.mul (c' j) (Cyclo8Ring.ofZi (ray224Zi (genNext g (idx j)) x))) = tState 5 x := by
  let G := genG5 g
  have hf := genG5_flips_lt g
  refine ⟨fun j => Cyclo8Ring.mul (Cyclo8Ring.mul (zetaInvPow (popcnt 5 G.flips)) (c j)) (Cyclo8Ring.ofZi (Zi.powI (genPhase g (idx j)))), ?_⟩
  intro x
  have h1 := G.actR_tState5 (R := R) hf x
  have hact_sum : G.actR (fun y => sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (ray224Zi (idx j) y)))) x =
      sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (G.actZi (ray224Zi (idx j)) x))) := by
    unfold G5Plus.actR G5Plus.actZi
    rw [← sumR_mul_left]
    apply sumR_congr; intro j
    rw [Cyclo8Ring.ofZi_mul, ← Cyclo8Ring.mul_assoc,
        Cyclo8Ring.mul_comm (Cyclo8Ring.ofZi (Zi.powI _)) (c j), Cyclo8Ring.mul_assoc]
  have h2 : sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (G.actZi (ray224Zi (idx j)) x))) =
      Cyclo8Ring.mul (zetaPow (popcnt 5 G.flips)) (tState 5 x) := by
    rw [← hact_sum, ← h1]
    unfold G5Plus.actR; dsimp only; congr 1; exact hdecomp _
  have h3 : sumR k (fun j => Cyclo8Ring.mul (Cyclo8Ring.mul (Cyclo8Ring.mul (zetaInvPow (popcnt 5 G.flips)) (c j))
        (Cyclo8Ring.ofZi (Zi.powI (genPhase g (idx j))))) (Cyclo8Ring.ofZi (ray224Zi (genNext g (idx j)) x))) =
      Cyclo8Ring.mul (zetaInvPow (popcnt 5 G.flips))
        (sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (G.actZi (ray224Zi (idx j)) x)))) := by
    rw [← sumR_mul_left]
    apply sumR_congr; intro j
    dsimp only [G]
    rw [genG5_actZi_ray224 g (idx j) x]
    change Cyclo8Ring.mul (Cyclo8Ring.mul (Cyclo8Ring.mul (zetaInvPow (popcnt 5 (genG5 g).flips)) (c j))
        (Cyclo8Ring.ofZi (Zi.powI (genPhase g (idx j))))) (Cyclo8Ring.ofZi (ray224Zi (genNext g (idx j)) x)) =
      Cyclo8Ring.mul (zetaInvPow (popcnt 5 (genG5 g).flips))
        (Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (Zi.powI (genPhase g (idx j)) * ray224Zi (genNext g (idx j)) x)))
    rw [Cyclo8Ring.ofZi_mul, Cyclo8Ring.mul_assoc, Cyclo8Ring.mul_assoc]
  rw [h3, h2, ← Cyclo8Ring.mul_assoc, zetaInvPow_mul_zetaPow, Cyclo8Ring.one_mul]

theorem applyPackedWordGo_decomp {R : Type} [Cyclo8Ring R] {k : Nat}
    (rem steps : Nat) (idx : Fin k → Fin 224) (c : Fin k → R)
    (hdecomp : ∀ x : Fin 32,
      sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (ray224Zi (idx j) x))) = tState 5 x) :
    ∃ c' : Fin k → R, ∀ x : Fin 32,
      sumR k (fun j => Cyclo8Ring.mul (c' j) (Cyclo8Ring.ofZi (ray224Zi (applyPackedWordGo rem steps (idx j)) x))) = tState 5 x := by
  induction rem generalizing steps idx c with
  | zero => exact ⟨c, hdecomp⟩
  | succ r ih =>
    let g : Fin 9 := ⟨(steps &&& 0xf) % 9, Nat.mod_lt _ (by decide)⟩
    rcases applyGen_decomp g idx c hdecomp with ⟨c1, hc1⟩
    exact ih (steps >>> 4) (fun j => genNext g (idx j)) c1 hc1

theorem applyPackedWord_decomp {R : Type} [Cyclo8Ring R] {k : Nat}
    (w : Nat) (idx : Fin k → Fin 224) (c : Fin k → R)
    (hdecomp : ∀ x : Fin 32,
      sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (ray224Zi (idx j) x))) = tState 5 x) :
    ∃ c' : Fin k → R, ∀ x : Fin 32,
      sumR k (fun j => Cyclo8Ring.mul (c' j) (Cyclo8Ring.ofZi (ray224Zi (applyPackedWord w (idx j)) x))) = tState 5 x :=
  applyPackedWordGo_decomp (w &&& 0xf) (w >>> 4) idx c hdecomp

private theorem certK4_dispatch (r : Fin 7) :
    ∃ cert : HexCert, checkHexCert 32 3 224 (packBasis3 E5Hex O5Hex (ray224Hex (rep1Idx r).val)) E5Hex O5Hex cands224Hex cert = true := by
  rcases r with ⟨rv, hrv⟩
  match rv, hrv with
  | 0, _ => have h : (rep1Idx ⟨0, by decide⟩).val = 0 := rfl; rw [h]; exact ⟨certK4_0, certK4_0_ok⟩
  | 1, _ => have h : (rep1Idx ⟨1, by decide⟩).val = 32 := rfl; rw [h]; exact ⟨certK4_1, certK4_1_ok⟩
  | 2, _ => have h : (rep1Idx ⟨2, by decide⟩).val = 34 := rfl; rw [h]; exact ⟨certK4_2, certK4_2_ok⟩
  | 3, _ => have h : (rep1Idx ⟨3, by decide⟩).val = 96 := rfl; rw [h]; exact ⟨certK4_3, certK4_3_ok⟩
  | 4, _ => have h : (rep1Idx ⟨4, by decide⟩).val = 128 := rfl; rw [h]; exact ⟨certK4_4, certK4_4_ok⟩
  | 5, _ => have h : (rep1Idx ⟨5, by decide⟩).val = 160 := rfl; rw [h]; exact ⟨certK4_5, certK4_5_ok⟩
  | 6, _ => have h : (rep1Idx ⟨6, by decide⟩).val = 161 := rfl; rw [h]; exact ⟨certK4_6, certK4_6_ok⟩

private theorem certK5_dispatch (p : Fin 161) :
    ∃ cert : HexCert, checkHexCert 32 4 224 (packBasis4 E5Hex O5Hex (ray224Hex (rep2A p).val) (ray224Hex (rep2B p).val)) E5Hex O5Hex cands224Hex cert = true := by
  rcases p with ⟨pv, hpv⟩
  match pv, hpv with
  | 0, _ => have ha : (rep2A ⟨0, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨0, by decide⟩).val = 1 := rfl; rw [ha, hb]; exact ⟨certK5_0, certK5_0_ok⟩
  | 1, _ => have ha : (rep2A ⟨1, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨1, by decide⟩).val = 3 := rfl; rw [ha, hb]; exact ⟨certK5_1, certK5_1_ok⟩
  | 2, _ => have ha : (rep2A ⟨2, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨2, by decide⟩).val = 7 := rfl; rw [ha, hb]; exact ⟨certK5_2, certK5_2_ok⟩
  | 3, _ => have ha : (rep2A ⟨3, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨3, by decide⟩).val = 15 := rfl; rw [ha, hb]; exact ⟨certK5_3, certK5_3_ok⟩
  | 4, _ => have ha : (rep2A ⟨4, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨4, by decide⟩).val = 31 := rfl; rw [ha, hb]; exact ⟨certK5_4, certK5_4_ok⟩
  | 5, _ => have ha : (rep2A ⟨5, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨5, by decide⟩).val = 32 := rfl; rw [ha, hb]; exact ⟨certK5_5, certK5_5_ok⟩
  | 6, _ => have ha : (rep2A ⟨6, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨6, by decide⟩).val = 33 := rfl; rw [ha, hb]; exact ⟨certK5_6, certK5_6_ok⟩
  | 7, _ => have ha : (rep2A ⟨7, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨7, by decide⟩).val = 34 := rfl; rw [ha, hb]; exact ⟨certK5_7, certK5_7_ok⟩
  | 8, _ => have ha : (rep2A ⟨8, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨8, by decide⟩).val = 35 := rfl; rw [ha, hb]; exact ⟨certK5_8, certK5_8_ok⟩
  | 9, _ => have ha : (rep2A ⟨9, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨9, by decide⟩).val = 36 := rfl; rw [ha, hb]; exact ⟨certK5_9, certK5_9_ok⟩
  | 10, _ => have ha : (rep2A ⟨10, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨10, by decide⟩).val = 37 := rfl; rw [ha, hb]; exact ⟨certK5_10, certK5_10_ok⟩
  | 11, _ => have ha : (rep2A ⟨11, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨11, by decide⟩).val = 38 := rfl; rw [ha, hb]; exact ⟨certK5_11, certK5_11_ok⟩
  | 12, _ => have ha : (rep2A ⟨12, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨12, by decide⟩).val = 39 := rfl; rw [ha, hb]; exact ⟨certK5_12, certK5_12_ok⟩
  | 13, _ => have ha : (rep2A ⟨13, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨13, by decide⟩).val = 44 := rfl; rw [ha, hb]; exact ⟨certK5_13, certK5_13_ok⟩
  | 14, _ => have ha : (rep2A ⟨14, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨14, by decide⟩).val = 45 := rfl; rw [ha, hb]; exact ⟨certK5_14, certK5_14_ok⟩
  | 15, _ => have ha : (rep2A ⟨15, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨15, by decide⟩).val = 46 := rfl; rw [ha, hb]; exact ⟨certK5_15, certK5_15_ok⟩
  | 16, _ => have ha : (rep2A ⟨16, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨16, by decide⟩).val = 47 := rfl; rw [ha, hb]; exact ⟨certK5_16, certK5_16_ok⟩
  | 17, _ => have ha : (rep2A ⟨17, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨17, by decide⟩).val = 96 := rfl; rw [ha, hb]; exact ⟨certK5_17, certK5_17_ok⟩
  | 18, _ => have ha : (rep2A ⟨18, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨18, by decide⟩).val = 97 := rfl; rw [ha, hb]; exact ⟨certK5_18, certK5_18_ok⟩
  | 19, _ => have ha : (rep2A ⟨19, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨19, by decide⟩).val = 99 := rfl; rw [ha, hb]; exact ⟨certK5_19, certK5_19_ok⟩
  | 20, _ => have ha : (rep2A ⟨20, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨20, by decide⟩).val = 103 := rfl; rw [ha, hb]; exact ⟨certK5_20, certK5_20_ok⟩
  | 21, _ => have ha : (rep2A ⟨21, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨21, by decide⟩).val = 111 := rfl; rw [ha, hb]; exact ⟨certK5_21, certK5_21_ok⟩
  | 22, _ => have ha : (rep2A ⟨22, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨22, by decide⟩).val = 127 := rfl; rw [ha, hb]; exact ⟨certK5_22, certK5_22_ok⟩
  | 23, _ => have ha : (rep2A ⟨23, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨23, by decide⟩).val = 128 := rfl; rw [ha, hb]; exact ⟨certK5_23, certK5_23_ok⟩
  | 24, _ => have ha : (rep2A ⟨24, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨24, by decide⟩).val = 129 := rfl; rw [ha, hb]; exact ⟨certK5_24, certK5_24_ok⟩
  | 25, _ => have ha : (rep2A ⟨25, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨25, by decide⟩).val = 131 := rfl; rw [ha, hb]; exact ⟨certK5_25, certK5_25_ok⟩
  | 26, _ => have ha : (rep2A ⟨26, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨26, by decide⟩).val = 135 := rfl; rw [ha, hb]; exact ⟨certK5_26, certK5_26_ok⟩
  | 27, _ => have ha : (rep2A ⟨27, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨27, by decide⟩).val = 143 := rfl; rw [ha, hb]; exact ⟨certK5_27, certK5_27_ok⟩
  | 28, _ => have ha : (rep2A ⟨28, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨28, by decide⟩).val = 159 := rfl; rw [ha, hb]; exact ⟨certK5_28, certK5_28_ok⟩
  | 29, _ => have ha : (rep2A ⟨29, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨29, by decide⟩).val = 160 := rfl; rw [ha, hb]; exact ⟨certK5_29, certK5_29_ok⟩
  | 30, _ => have ha : (rep2A ⟨30, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨30, by decide⟩).val = 161 := rfl; rw [ha, hb]; exact ⟨certK5_30, certK5_30_ok⟩
  | 31, _ => have ha : (rep2A ⟨31, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨31, by decide⟩).val = 163 := rfl; rw [ha, hb]; exact ⟨certK5_31, certK5_31_ok⟩
  | 32, _ => have ha : (rep2A ⟨32, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨32, by decide⟩).val = 167 := rfl; rw [ha, hb]; exact ⟨certK5_32, certK5_32_ok⟩
  | 33, _ => have ha : (rep2A ⟨33, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨33, by decide⟩).val = 175 := rfl; rw [ha, hb]; exact ⟨certK5_33, certK5_33_ok⟩
  | 34, _ => have ha : (rep2A ⟨34, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨34, by decide⟩).val = 191 := rfl; rw [ha, hb]; exact ⟨certK5_34, certK5_34_ok⟩
  | 35, _ => have ha : (rep2A ⟨35, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨35, by decide⟩).val = 192 := rfl; rw [ha, hb]; exact ⟨certK5_35, certK5_35_ok⟩
  | 36, _ => have ha : (rep2A ⟨36, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨36, by decide⟩).val = 193 := rfl; rw [ha, hb]; exact ⟨certK5_36, certK5_36_ok⟩
  | 37, _ => have ha : (rep2A ⟨37, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨37, by decide⟩).val = 195 := rfl; rw [ha, hb]; exact ⟨certK5_37, certK5_37_ok⟩
  | 38, _ => have ha : (rep2A ⟨38, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨38, by decide⟩).val = 199 := rfl; rw [ha, hb]; exact ⟨certK5_38, certK5_38_ok⟩
  | 39, _ => have ha : (rep2A ⟨39, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨39, by decide⟩).val = 207 := rfl; rw [ha, hb]; exact ⟨certK5_39, certK5_39_ok⟩
  | 40, _ => have ha : (rep2A ⟨40, by decide⟩).val = 0 := rfl; have hb : (rep2B ⟨40, by decide⟩).val = 223 := rfl; rw [ha, hb]; exact ⟨certK5_40, certK5_40_ok⟩
  | 41, _ => have ha : (rep2A ⟨41, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨41, by decide⟩).val = 33 := rfl; rw [ha, hb]; exact ⟨certK5_41, certK5_41_ok⟩
  | 42, _ => have ha : (rep2A ⟨42, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨42, by decide⟩).val = 34 := rfl; rw [ha, hb]; exact ⟨certK5_42, certK5_42_ok⟩
  | 43, _ => have ha : (rep2A ⟨43, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨43, by decide⟩).val = 35 := rfl; rw [ha, hb]; exact ⟨certK5_43, certK5_43_ok⟩
  | 44, _ => have ha : (rep2A ⟨44, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨44, by decide⟩).val = 36 := rfl; rw [ha, hb]; exact ⟨certK5_44, certK5_44_ok⟩
  | 45, _ => have ha : (rep2A ⟨45, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨45, by decide⟩).val = 37 := rfl; rw [ha, hb]; exact ⟨certK5_45, certK5_45_ok⟩
  | 46, _ => have ha : (rep2A ⟨46, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨46, by decide⟩).val = 38 := rfl; rw [ha, hb]; exact ⟨certK5_46, certK5_46_ok⟩
  | 47, _ => have ha : (rep2A ⟨47, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨47, by decide⟩).val = 39 := rfl; rw [ha, hb]; exact ⟨certK5_47, certK5_47_ok⟩
  | 48, _ => have ha : (rep2A ⟨48, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨48, by decide⟩).val = 44 := rfl; rw [ha, hb]; exact ⟨certK5_48, certK5_48_ok⟩
  | 49, _ => have ha : (rep2A ⟨49, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨49, by decide⟩).val = 45 := rfl; rw [ha, hb]; exact ⟨certK5_49, certK5_49_ok⟩
  | 50, _ => have ha : (rep2A ⟨50, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨50, by decide⟩).val = 46 := rfl; rw [ha, hb]; exact ⟨certK5_50, certK5_50_ok⟩
  | 51, _ => have ha : (rep2A ⟨51, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨51, by decide⟩).val = 47 := rfl; rw [ha, hb]; exact ⟨certK5_51, certK5_51_ok⟩
  | 52, _ => have ha : (rep2A ⟨52, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨52, by decide⟩).val = 96 := rfl; rw [ha, hb]; exact ⟨certK5_52, certK5_52_ok⟩
  | 53, _ => have ha : (rep2A ⟨53, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨53, by decide⟩).val = 97 := rfl; rw [ha, hb]; exact ⟨certK5_53, certK5_53_ok⟩
  | 54, _ => have ha : (rep2A ⟨54, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨54, by decide⟩).val = 99 := rfl; rw [ha, hb]; exact ⟨certK5_54, certK5_54_ok⟩
  | 55, _ => have ha : (rep2A ⟨55, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨55, by decide⟩).val = 103 := rfl; rw [ha, hb]; exact ⟨certK5_55, certK5_55_ok⟩
  | 56, _ => have ha : (rep2A ⟨56, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨56, by decide⟩).val = 111 := rfl; rw [ha, hb]; exact ⟨certK5_56, certK5_56_ok⟩
  | 57, _ => have ha : (rep2A ⟨57, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨57, by decide⟩).val = 127 := rfl; rw [ha, hb]; exact ⟨certK5_57, certK5_57_ok⟩
  | 58, _ => have ha : (rep2A ⟨58, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨58, by decide⟩).val = 128 := rfl; rw [ha, hb]; exact ⟨certK5_58, certK5_58_ok⟩
  | 59, _ => have ha : (rep2A ⟨59, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨59, by decide⟩).val = 129 := rfl; rw [ha, hb]; exact ⟨certK5_59, certK5_59_ok⟩
  | 60, _ => have ha : (rep2A ⟨60, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨60, by decide⟩).val = 131 := rfl; rw [ha, hb]; exact ⟨certK5_60, certK5_60_ok⟩
  | 61, _ => have ha : (rep2A ⟨61, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨61, by decide⟩).val = 135 := rfl; rw [ha, hb]; exact ⟨certK5_61, certK5_61_ok⟩
  | 62, _ => have ha : (rep2A ⟨62, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨62, by decide⟩).val = 143 := rfl; rw [ha, hb]; exact ⟨certK5_62, certK5_62_ok⟩
  | 63, _ => have ha : (rep2A ⟨63, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨63, by decide⟩).val = 159 := rfl; rw [ha, hb]; exact ⟨certK5_63, certK5_63_ok⟩
  | 64, _ => have ha : (rep2A ⟨64, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨64, by decide⟩).val = 160 := rfl; rw [ha, hb]; exact ⟨certK5_64, certK5_64_ok⟩
  | 65, _ => have ha : (rep2A ⟨65, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨65, by decide⟩).val = 161 := rfl; rw [ha, hb]; exact ⟨certK5_65, certK5_65_ok⟩
  | 66, _ => have ha : (rep2A ⟨66, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨66, by decide⟩).val = 163 := rfl; rw [ha, hb]; exact ⟨certK5_66, certK5_66_ok⟩
  | 67, _ => have ha : (rep2A ⟨67, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨67, by decide⟩).val = 167 := rfl; rw [ha, hb]; exact ⟨certK5_67, certK5_67_ok⟩
  | 68, _ => have ha : (rep2A ⟨68, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨68, by decide⟩).val = 175 := rfl; rw [ha, hb]; exact ⟨certK5_68, certK5_68_ok⟩
  | 69, _ => have ha : (rep2A ⟨69, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨69, by decide⟩).val = 191 := rfl; rw [ha, hb]; exact ⟨certK5_69, certK5_69_ok⟩
  | 70, _ => have ha : (rep2A ⟨70, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨70, by decide⟩).val = 192 := rfl; rw [ha, hb]; exact ⟨certK5_70, certK5_70_ok⟩
  | 71, _ => have ha : (rep2A ⟨71, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨71, by decide⟩).val = 193 := rfl; rw [ha, hb]; exact ⟨certK5_71, certK5_71_ok⟩
  | 72, _ => have ha : (rep2A ⟨72, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨72, by decide⟩).val = 195 := rfl; rw [ha, hb]; exact ⟨certK5_72, certK5_72_ok⟩
  | 73, _ => have ha : (rep2A ⟨73, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨73, by decide⟩).val = 199 := rfl; rw [ha, hb]; exact ⟨certK5_73, certK5_73_ok⟩
  | 74, _ => have ha : (rep2A ⟨74, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨74, by decide⟩).val = 207 := rfl; rw [ha, hb]; exact ⟨certK5_74, certK5_74_ok⟩
  | 75, _ => have ha : (rep2A ⟨75, by decide⟩).val = 32 := rfl; have hb : (rep2B ⟨75, by decide⟩).val = 223 := rfl; rw [ha, hb]; exact ⟨certK5_75, certK5_75_ok⟩
  | 76, _ => have ha : (rep2A ⟨76, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨76, by decide⟩).val = 35 := rfl; rw [ha, hb]; exact ⟨certK5_76, certK5_76_ok⟩
  | 77, _ => have ha : (rep2A ⟨77, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨77, by decide⟩).val = 37 := rfl; rw [ha, hb]; exact ⟨certK5_77, certK5_77_ok⟩
  | 78, _ => have ha : (rep2A ⟨78, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨78, by decide⟩).val = 38 := rfl; rw [ha, hb]; exact ⟨certK5_78, certK5_78_ok⟩
  | 79, _ => have ha : (rep2A ⟨79, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨79, by decide⟩).val = 44 := rfl; rw [ha, hb]; exact ⟨certK5_79, certK5_79_ok⟩
  | 80, _ => have ha : (rep2A ⟨80, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨80, by decide⟩).val = 45 := rfl; rw [ha, hb]; exact ⟨certK5_80, certK5_80_ok⟩
  | 81, _ => have ha : (rep2A ⟨81, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨81, by decide⟩).val = 96 := rfl; rw [ha, hb]; exact ⟨certK5_81, certK5_81_ok⟩
  | 82, _ => have ha : (rep2A ⟨82, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨82, by decide⟩).val = 97 := rfl; rw [ha, hb]; exact ⟨certK5_82, certK5_82_ok⟩
  | 83, _ => have ha : (rep2A ⟨83, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨83, by decide⟩).val = 99 := rfl; rw [ha, hb]; exact ⟨certK5_83, certK5_83_ok⟩
  | 84, _ => have ha : (rep2A ⟨84, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨84, by decide⟩).val = 103 := rfl; rw [ha, hb]; exact ⟨certK5_84, certK5_84_ok⟩
  | 85, _ => have ha : (rep2A ⟨85, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨85, by decide⟩).val = 111 := rfl; rw [ha, hb]; exact ⟨certK5_85, certK5_85_ok⟩
  | 86, _ => have ha : (rep2A ⟨86, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨86, by decide⟩).val = 127 := rfl; rw [ha, hb]; exact ⟨certK5_86, certK5_86_ok⟩
  | 87, _ => have ha : (rep2A ⟨87, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨87, by decide⟩).val = 128 := rfl; rw [ha, hb]; exact ⟨certK5_87, certK5_87_ok⟩
  | 88, _ => have ha : (rep2A ⟨88, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨88, by decide⟩).val = 129 := rfl; rw [ha, hb]; exact ⟨certK5_88, certK5_88_ok⟩
  | 89, _ => have ha : (rep2A ⟨89, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨89, by decide⟩).val = 131 := rfl; rw [ha, hb]; exact ⟨certK5_89, certK5_89_ok⟩
  | 90, _ => have ha : (rep2A ⟨90, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨90, by decide⟩).val = 135 := rfl; rw [ha, hb]; exact ⟨certK5_90, certK5_90_ok⟩
  | 91, _ => have ha : (rep2A ⟨91, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨91, by decide⟩).val = 143 := rfl; rw [ha, hb]; exact ⟨certK5_91, certK5_91_ok⟩
  | 92, _ => have ha : (rep2A ⟨92, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨92, by decide⟩).val = 159 := rfl; rw [ha, hb]; exact ⟨certK5_92, certK5_92_ok⟩
  | 93, _ => have ha : (rep2A ⟨93, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨93, by decide⟩).val = 160 := rfl; rw [ha, hb]; exact ⟨certK5_93, certK5_93_ok⟩
  | 94, _ => have ha : (rep2A ⟨94, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨94, by decide⟩).val = 161 := rfl; rw [ha, hb]; exact ⟨certK5_94, certK5_94_ok⟩
  | 95, _ => have ha : (rep2A ⟨95, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨95, by decide⟩).val = 163 := rfl; rw [ha, hb]; exact ⟨certK5_95, certK5_95_ok⟩
  | 96, _ => have ha : (rep2A ⟨96, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨96, by decide⟩).val = 167 := rfl; rw [ha, hb]; exact ⟨certK5_96, certK5_96_ok⟩
  | 97, _ => have ha : (rep2A ⟨97, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨97, by decide⟩).val = 175 := rfl; rw [ha, hb]; exact ⟨certK5_97, certK5_97_ok⟩
  | 98, _ => have ha : (rep2A ⟨98, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨98, by decide⟩).val = 191 := rfl; rw [ha, hb]; exact ⟨certK5_98, certK5_98_ok⟩
  | 99, _ => have ha : (rep2A ⟨99, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨99, by decide⟩).val = 192 := rfl; rw [ha, hb]; exact ⟨certK5_99, certK5_99_ok⟩
  | 100, _ => have ha : (rep2A ⟨100, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨100, by decide⟩).val = 193 := rfl; rw [ha, hb]; exact ⟨certK5_100, certK5_100_ok⟩
  | 101, _ => have ha : (rep2A ⟨101, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨101, by decide⟩).val = 195 := rfl; rw [ha, hb]; exact ⟨certK5_101, certK5_101_ok⟩
  | 102, _ => have ha : (rep2A ⟨102, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨102, by decide⟩).val = 199 := rfl; rw [ha, hb]; exact ⟨certK5_102, certK5_102_ok⟩
  | 103, _ => have ha : (rep2A ⟨103, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨103, by decide⟩).val = 207 := rfl; rw [ha, hb]; exact ⟨certK5_103, certK5_103_ok⟩
  | 104, _ => have ha : (rep2A ⟨104, by decide⟩).val = 34 := rfl; have hb : (rep2B ⟨104, by decide⟩).val = 223 := rfl; rw [ha, hb]; exact ⟨certK5_104, certK5_104_ok⟩
  | 105, _ => have ha : (rep2A ⟨105, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨105, by decide⟩).val = 97 := rfl; rw [ha, hb]; exact ⟨certK5_105, certK5_105_ok⟩
  | 106, _ => have ha : (rep2A ⟨106, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨106, by decide⟩).val = 99 := rfl; rw [ha, hb]; exact ⟨certK5_106, certK5_106_ok⟩
  | 107, _ => have ha : (rep2A ⟨107, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨107, by decide⟩).val = 103 := rfl; rw [ha, hb]; exact ⟨certK5_107, certK5_107_ok⟩
  | 108, _ => have ha : (rep2A ⟨108, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨108, by decide⟩).val = 111 := rfl; rw [ha, hb]; exact ⟨certK5_108, certK5_108_ok⟩
  | 109, _ => have ha : (rep2A ⟨109, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨109, by decide⟩).val = 127 := rfl; rw [ha, hb]; exact ⟨certK5_109, certK5_109_ok⟩
  | 110, _ => have ha : (rep2A ⟨110, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨110, by decide⟩).val = 128 := rfl; rw [ha, hb]; exact ⟨certK5_110, certK5_110_ok⟩
  | 111, _ => have ha : (rep2A ⟨111, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨111, by decide⟩).val = 129 := rfl; rw [ha, hb]; exact ⟨certK5_111, certK5_111_ok⟩
  | 112, _ => have ha : (rep2A ⟨112, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨112, by decide⟩).val = 131 := rfl; rw [ha, hb]; exact ⟨certK5_112, certK5_112_ok⟩
  | 113, _ => have ha : (rep2A ⟨113, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨113, by decide⟩).val = 135 := rfl; rw [ha, hb]; exact ⟨certK5_113, certK5_113_ok⟩
  | 114, _ => have ha : (rep2A ⟨114, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨114, by decide⟩).val = 143 := rfl; rw [ha, hb]; exact ⟨certK5_114, certK5_114_ok⟩
  | 115, _ => have ha : (rep2A ⟨115, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨115, by decide⟩).val = 159 := rfl; rw [ha, hb]; exact ⟨certK5_115, certK5_115_ok⟩
  | 116, _ => have ha : (rep2A ⟨116, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨116, by decide⟩).val = 160 := rfl; rw [ha, hb]; exact ⟨certK5_116, certK5_116_ok⟩
  | 117, _ => have ha : (rep2A ⟨117, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨117, by decide⟩).val = 161 := rfl; rw [ha, hb]; exact ⟨certK5_117, certK5_117_ok⟩
  | 118, _ => have ha : (rep2A ⟨118, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨118, by decide⟩).val = 163 := rfl; rw [ha, hb]; exact ⟨certK5_118, certK5_118_ok⟩
  | 119, _ => have ha : (rep2A ⟨119, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨119, by decide⟩).val = 167 := rfl; rw [ha, hb]; exact ⟨certK5_119, certK5_119_ok⟩
  | 120, _ => have ha : (rep2A ⟨120, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨120, by decide⟩).val = 175 := rfl; rw [ha, hb]; exact ⟨certK5_120, certK5_120_ok⟩
  | 121, _ => have ha : (rep2A ⟨121, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨121, by decide⟩).val = 191 := rfl; rw [ha, hb]; exact ⟨certK5_121, certK5_121_ok⟩
  | 122, _ => have ha : (rep2A ⟨122, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨122, by decide⟩).val = 192 := rfl; rw [ha, hb]; exact ⟨certK5_122, certK5_122_ok⟩
  | 123, _ => have ha : (rep2A ⟨123, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨123, by decide⟩).val = 193 := rfl; rw [ha, hb]; exact ⟨certK5_123, certK5_123_ok⟩
  | 124, _ => have ha : (rep2A ⟨124, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨124, by decide⟩).val = 195 := rfl; rw [ha, hb]; exact ⟨certK5_124, certK5_124_ok⟩
  | 125, _ => have ha : (rep2A ⟨125, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨125, by decide⟩).val = 199 := rfl; rw [ha, hb]; exact ⟨certK5_125, certK5_125_ok⟩
  | 126, _ => have ha : (rep2A ⟨126, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨126, by decide⟩).val = 207 := rfl; rw [ha, hb]; exact ⟨certK5_126, certK5_126_ok⟩
  | 127, _ => have ha : (rep2A ⟨127, by decide⟩).val = 96 := rfl; have hb : (rep2B ⟨127, by decide⟩).val = 223 := rfl; rw [ha, hb]; exact ⟨certK5_127, certK5_127_ok⟩
  | 128, _ => have ha : (rep2A ⟨128, by decide⟩).val = 128 := rfl; have hb : (rep2B ⟨128, by decide⟩).val = 129 := rfl; rw [ha, hb]; exact ⟨certK5_128, certK5_128_ok⟩
  | 129, _ => have ha : (rep2A ⟨129, by decide⟩).val = 128 := rfl; have hb : (rep2B ⟨129, by decide⟩).val = 131 := rfl; rw [ha, hb]; exact ⟨certK5_129, certK5_129_ok⟩
  | 130, _ => have ha : (rep2A ⟨130, by decide⟩).val = 128 := rfl; have hb : (rep2B ⟨130, by decide⟩).val = 135 := rfl; rw [ha, hb]; exact ⟨certK5_130, certK5_130_ok⟩
  | 131, _ => have ha : (rep2A ⟨131, by decide⟩).val = 128 := rfl; have hb : (rep2B ⟨131, by decide⟩).val = 143 := rfl; rw [ha, hb]; exact ⟨certK5_131, certK5_131_ok⟩
  | 132, _ => have ha : (rep2A ⟨132, by decide⟩).val = 128 := rfl; have hb : (rep2B ⟨132, by decide⟩).val = 159 := rfl; rw [ha, hb]; exact ⟨certK5_132, certK5_132_ok⟩
  | 133, _ => have ha : (rep2A ⟨133, by decide⟩).val = 128 := rfl; have hb : (rep2B ⟨133, by decide⟩).val = 160 := rfl; rw [ha, hb]; exact ⟨certK5_133, certK5_133_ok⟩
  | 134, _ => have ha : (rep2A ⟨134, by decide⟩).val = 128 := rfl; have hb : (rep2B ⟨134, by decide⟩).val = 161 := rfl; rw [ha, hb]; exact ⟨certK5_134, certK5_134_ok⟩
  | 135, _ => have ha : (rep2A ⟨135, by decide⟩).val = 128 := rfl; have hb : (rep2B ⟨135, by decide⟩).val = 163 := rfl; rw [ha, hb]; exact ⟨certK5_135, certK5_135_ok⟩
  | 136, _ => have ha : (rep2A ⟨136, by decide⟩).val = 128 := rfl; have hb : (rep2B ⟨136, by decide⟩).val = 167 := rfl; rw [ha, hb]; exact ⟨certK5_136, certK5_136_ok⟩
  | 137, _ => have ha : (rep2A ⟨137, by decide⟩).val = 128 := rfl; have hb : (rep2B ⟨137, by decide⟩).val = 175 := rfl; rw [ha, hb]; exact ⟨certK5_137, certK5_137_ok⟩
  | 138, _ => have ha : (rep2A ⟨138, by decide⟩).val = 128 := rfl; have hb : (rep2B ⟨138, by decide⟩).val = 191 := rfl; rw [ha, hb]; exact ⟨certK5_138, certK5_138_ok⟩
  | 139, _ => have ha : (rep2A ⟨139, by decide⟩).val = 128 := rfl; have hb : (rep2B ⟨139, by decide⟩).val = 192 := rfl; rw [ha, hb]; exact ⟨certK5_139, certK5_139_ok⟩
  | 140, _ => have ha : (rep2A ⟨140, by decide⟩).val = 128 := rfl; have hb : (rep2B ⟨140, by decide⟩).val = 193 := rfl; rw [ha, hb]; exact ⟨certK5_140, certK5_140_ok⟩
  | 141, _ => have ha : (rep2A ⟨141, by decide⟩).val = 128 := rfl; have hb : (rep2B ⟨141, by decide⟩).val = 195 := rfl; rw [ha, hb]; exact ⟨certK5_141, certK5_141_ok⟩
  | 142, _ => have ha : (rep2A ⟨142, by decide⟩).val = 128 := rfl; have hb : (rep2B ⟨142, by decide⟩).val = 199 := rfl; rw [ha, hb]; exact ⟨certK5_142, certK5_142_ok⟩
  | 143, _ => have ha : (rep2A ⟨143, by decide⟩).val = 128 := rfl; have hb : (rep2B ⟨143, by decide⟩).val = 207 := rfl; rw [ha, hb]; exact ⟨certK5_143, certK5_143_ok⟩
  | 144, _ => have ha : (rep2A ⟨144, by decide⟩).val = 128 := rfl; have hb : (rep2B ⟨144, by decide⟩).val = 223 := rfl; rw [ha, hb]; exact ⟨certK5_144, certK5_144_ok⟩
  | 145, _ => have ha : (rep2A ⟨145, by decide⟩).val = 160 := rfl; have hb : (rep2B ⟨145, by decide⟩).val = 161 := rfl; rw [ha, hb]; exact ⟨certK5_145, certK5_145_ok⟩
  | 146, _ => have ha : (rep2A ⟨146, by decide⟩).val = 160 := rfl; have hb : (rep2B ⟨146, by decide⟩).val = 163 := rfl; rw [ha, hb]; exact ⟨certK5_146, certK5_146_ok⟩
  | 147, _ => have ha : (rep2A ⟨147, by decide⟩).val = 160 := rfl; have hb : (rep2B ⟨147, by decide⟩).val = 167 := rfl; rw [ha, hb]; exact ⟨certK5_147, certK5_147_ok⟩
  | 148, _ => have ha : (rep2A ⟨148, by decide⟩).val = 160 := rfl; have hb : (rep2B ⟨148, by decide⟩).val = 175 := rfl; rw [ha, hb]; exact ⟨certK5_148, certK5_148_ok⟩
  | 149, _ => have ha : (rep2A ⟨149, by decide⟩).val = 160 := rfl; have hb : (rep2B ⟨149, by decide⟩).val = 191 := rfl; rw [ha, hb]; exact ⟨certK5_149, certK5_149_ok⟩
  | 150, _ => have ha : (rep2A ⟨150, by decide⟩).val = 160 := rfl; have hb : (rep2B ⟨150, by decide⟩).val = 192 := rfl; rw [ha, hb]; exact ⟨certK5_150, certK5_150_ok⟩
  | 151, _ => have ha : (rep2A ⟨151, by decide⟩).val = 160 := rfl; have hb : (rep2B ⟨151, by decide⟩).val = 193 := rfl; rw [ha, hb]; exact ⟨certK5_151, certK5_151_ok⟩
  | 152, _ => have ha : (rep2A ⟨152, by decide⟩).val = 160 := rfl; have hb : (rep2B ⟨152, by decide⟩).val = 195 := rfl; rw [ha, hb]; exact ⟨certK5_152, certK5_152_ok⟩
  | 153, _ => have ha : (rep2A ⟨153, by decide⟩).val = 160 := rfl; have hb : (rep2B ⟨153, by decide⟩).val = 199 := rfl; rw [ha, hb]; exact ⟨certK5_153, certK5_153_ok⟩
  | 154, _ => have ha : (rep2A ⟨154, by decide⟩).val = 160 := rfl; have hb : (rep2B ⟨154, by decide⟩).val = 207 := rfl; rw [ha, hb]; exact ⟨certK5_154, certK5_154_ok⟩
  | 155, _ => have ha : (rep2A ⟨155, by decide⟩).val = 160 := rfl; have hb : (rep2B ⟨155, by decide⟩).val = 223 := rfl; rw [ha, hb]; exact ⟨certK5_155, certK5_155_ok⟩
  | 156, _ => have ha : (rep2A ⟨156, by decide⟩).val = 161 := rfl; have hb : (rep2B ⟨156, by decide⟩).val = 162 := rfl; rw [ha, hb]; exact ⟨certK5_156, certK5_156_ok⟩
  | 157, _ => have ha : (rep2A ⟨157, by decide⟩).val = 161 := rfl; have hb : (rep2B ⟨157, by decide⟩).val = 174 := rfl; rw [ha, hb]; exact ⟨certK5_157, certK5_157_ok⟩
  | 158, _ => have ha : (rep2A ⟨158, by decide⟩).val = 161 := rfl; have hb : (rep2B ⟨158, by decide⟩).val = 193 := rfl; rw [ha, hb]; exact ⟨certK5_158, certK5_158_ok⟩
  | 159, _ => have ha : (rep2A ⟨159, by decide⟩).val = 161 := rfl; have hb : (rep2B ⟨159, by decide⟩).val = 194 := rfl; rw [ha, hb]; exact ⟨certK5_159, certK5_159_ok⟩
  | 160, _ => have ha : (rep2A ⟨160, by decide⟩).val = 161 := rfl; have hb : (rep2B ⟨160, by decide⟩).val = 206 := rfl; rw [ha, hb]; exact ⟨certK5_160, certK5_160_ok⟩
  | n + 161, h => exact False.elim (by omega)

private theorem no_T5_decomp_in_224_inj {R : Type} [Cyclo8Ring R] {k : Nat} (hk : k ≤ 5)
    (idx : Fin k → Fin 224) (hinj : ∀ j1 j2 : Fin k, idx j1 = idx j2 → j1 = j2)
    (c : Fin k → R)
    (hdecomp : ∀ x : Fin 32,
      sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (ray224Zi (idx j) x))) = tState 5 x) :
    False := by
  have hEO : ∀ x : Fin 32,
      sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (ray224Zi (idx j) x))) =
      Cyclo8Ring.add (Cyclo8Ring.ofZi (tState5E x)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (tState5O x))) :=
    fun x => (hdecomp x).trans (tState5_eq_EO x)
  match k, hk, idx, hinj, c, hdecomp, hEO with
  | 0, _, idx, _, c, _, hEO =>
    let w : Fin 32 → Nat := fun x => if x.val = 0 then 1 else 0
    have hres := dual_orthogonal_of_decomp (by omega) (fun j => ray224Zi (idx j)) c tState5E tState5O
      (fun j x => ray224Zi_l1 (idx j) x) hEO w (fun j => Fin.elim0 j)
    have h1 : dotF 32 w (fun x => Zi.phi (tState5E x)) = 1 := by decide
    rw [h1] at hres; cases hres.1
  | 1, _, idx, _, c, _, hEO =>
    let s0 := ray224Zi (idx ⟨0, by omega⟩)
    cases Decidable.em (Zi.phi (s0 ⟨0, by decide⟩) = 0) with
    | inl hz0 =>
      let w : Fin 32 → Nat := fun x => if x.val = 0 then 1 else 0
      have horth : ∀ j : Fin 1, dotF 32 w (fun x => Zi.phi (ray224Zi (idx j) x)) = 0 := by
        intro j; have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega); subst hj
        unfold dotF; rw [sumF_single 32 ⟨0, by decide⟩]
        · simp only [w, ↓reduceIte, Nat.one_mul]; rw [hz0]; rfl
        · intro x hne; have hxv : x.val ≠ 0 := fun hv => hne (Fin.ext hv); simp only [w, hxv, ↓reduceIte, Nat.zero_mul]; rfl
      have hres := dual_orthogonal_of_decomp (by omega) (fun j => ray224Zi (idx j)) c tState5E tState5O
        (fun j x => ray224Zi_l1 (idx j) x) hEO w horth
      have h1 : dotF 32 w (fun x => Zi.phi (tState5E x)) = 1 := by decide
      rw [h1] at hres; cases hres.1
    | inr hnz0 =>
      let a0 := Zi.phi (s0 ⟨0, by decide⟩)
      let a1 := Zi.phi (s0 ⟨1, by decide⟩)
      let w : Fin 32 → Nat := fun x => if x.val = 0 then a1 else if x.val = 1 then P - a0 else 0
      have ha0_lt : a0 < P := Zi.phi_lt _
      have horth : ∀ j : Fin 1, dotF 32 w (fun x => Zi.phi (ray224Zi (idx j) x)) = 0 := by
        intro j; have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega); subst hj
        unfold dotF
        have h2 : sumF 32 (fun x => (w x * Zi.phi (s0 x)) % P) = ((a1 * a0) % P + ((P - a0) * a1) % P) % P := by
          have hsplit : ∀ f : Fin 32 → Nat, (∀ x : Fin 32, x.val ≠ 0 → x.val ≠ 1 → f x = 0) →
              sumF 32 f = (f ⟨0, by decide⟩ % P + f ⟨1, by decide⟩ % P) % P := by
            intro f hf
            have hrec : ∀ m (hm : 2 ≤ m) (hle : m ≤ 32),
                sumF m (fun x : Fin m => f ⟨x.val, by omega⟩) = (f ⟨0, by decide⟩ % P + f ⟨1, by decide⟩ % P) % P := by
              intro m hm hle; induction m with
              | zero => exact False.elim (by omega)
              | succ r ih =>
                cases Decidable.em (r = 1) with
                | inl hr1 => subst hr1; change ((0 + f ⟨0, by decide⟩) % P + f ⟨1, by decide⟩) % P = _; rw [Nat.zero_add, Nat.add_mod, Nat.mod_mod]
                | inr hr1 =>
                  have hr2 : 2 ≤ r := by omega
                  have hfr : f ⟨r, by omega⟩ = 0 := hf ⟨r, by omega⟩ (show r ≠ 0 by omega) (show r ≠ 1 by omega)
                  change (sumF r (fun x : Fin r => f ⟨x.val, by omega⟩) + f ⟨r, by omega⟩) % P = _
                  rw [ih hr2 (by omega), hfr, Nat.add_zero, Nat.mod_mod]
            exact hrec 32 (by omega) (by omega)
          rw [hsplit _ (fun x h0 h1 => by simp only [w, h0, h1, ↓reduceIte, Nat.zero_mul]; rfl)]
          simp only [w, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, Nat.mod_mod]; rfl
        change sumF 32 (fun x => (w x * Zi.phi (s0 x)) % P) = 0; rw [h2]
        rw [← Nat.add_mod, Nat.mul_comm a1 a0, ← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt ha0_lt), Nat.mul_mod_right]
      have hres := dual_orthogonal_of_decomp (by omega) (fun j => ray224Zi (idx j)) c tState5E tState5O
        (fun j x => ray224Zi_l1 (idx j) x) hEO w horth
      have hO : dotF 32 w (fun x => Zi.phi (tState5O x)) = P - a0 := by
        unfold dotF; rw [sumF_single 32 ⟨1, by decide⟩]
        · simp only [w, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
          have ho1 : Zi.phi (tState5O ⟨1, by decide⟩) = 1 := rfl
          have ha0_pos : 0 < a0 := Nat.pos_of_ne_zero hnz0
          rw [ho1, Nat.mul_one, Nat.mod_mod]
          exact Nat.mod_eq_of_lt (show P - a0 < P by omega)
        · intro x hne
          cases Decidable.em (x.val = 0) with
          | inl hx0 =>
            have hx : x = ⟨0, by decide⟩ := Fin.ext hx0; subst hx
            have ho0 : Zi.phi (tState5O ⟨0, by decide⟩) = 0 := rfl
            dsimp only; rw [ho0, Nat.mul_zero]; rfl
          | inr hx0 =>
            have hx1 : x.val ≠ 1 := fun hv => hne (Fin.ext hv)
            simp only [w, hx0, hx1, ↓reduceIte, Nat.zero_mul]; rfl
      rw [hO] at hres; have : P - a0 = 0 := hres.2; omega
  | 2, _, idx, hinj, c, _, hEO =>
    exact checkHexCert_sound (N := 32) (k := 2) (m := 1) (nC := 224) (by omega) rfl
      (fun j => ray224Zi (idx j)) c tState5E tState5O (fun j x => ray224Zi_l1 (idx j) x) hEO
      E5Hex E5Hex O5Hex cands224Hex certK2 E5Hex_eq O5Hex_eq
      (fun w horth i => by
        have hi : i.val = 0 := by omega
        have h1 := (dual_orthogonal_of_decomp (by omega) (fun j => ray224Zi (idx j)) c tState5E tState5O (fun j x => ray224Zi_l1 (idx j) x) hEO w horth).1
        change dotF 32 w (@toVecF 32 (sliceAt E5Hex 544 mask544 i.val)) = 0
        rw [hi, sliceAt_single E5Hex E5Hex_lt]
        have hf : @toVecF 32 E5Hex = fun x => Zi.phi (tState5E x) := funext E5Hex_eq
        rw [hf]; exact h1)
      (fun j => (idx j).val) (fun j => (idx j).isLt)
      (fun j1 j2 h => hinj j1 j2 (Fin.ext h))
      (fun j x => cands224Hex_eq (idx j) x) certK2_ok
  | 3, _, idx, hinj, c, _, hEO =>
    exact checkHexCert_sound (N := 32) (k := 3) (m := 2) (nC := 224) (by omega) rfl
      (fun j => ray224Zi (idx j)) c tState5E tState5O (fun j x => ray224Zi_l1 (idx j) x) hEO
      (packBasis2 E5Hex O5Hex) E5Hex O5Hex cands224Hex certK3 E5Hex_eq O5Hex_eq
      (fun w horth i => by
        have hd := dual_orthogonal_of_decomp (by omega) (fun j => ray224Zi (idx j)) c tState5E tState5O (fun j x => ray224Zi_l1 (idx j) x) hEO w horth
        change dotF 32 w (@toVecF 32 (sliceAt (packBasis2 E5Hex O5Hex) 544 mask544 i.val)) = 0
        rcases i with ⟨iv, hiv⟩; unfold packBasis2
        match iv, hiv with
        | 0, _ => rw [sliceAt_cons_zero E5Hex O5Hex E5Hex_lt]; have hf : @toVecF 32 E5Hex = fun x => Zi.phi (tState5E x) := funext E5Hex_eq; rw [hf]; exact hd.1
        | 1, _ => rw [sliceAt_cons_succ E5Hex O5Hex 0 E5Hex_lt, sliceAt_single O5Hex O5Hex_lt]; have hf : @toVecF 32 O5Hex = fun x => Zi.phi (tState5O x) := funext O5Hex_eq; rw [hf]; exact hd.2)
      (fun j => (idx j).val) (fun j => (idx j).isLt)
      (fun j1 j2 h => hinj j1 j2 (Fin.ext h))
      (fun j x => cands224Hex_eq (idx j) x) certK3_ok
  | 4, _, idx, hinj, c, hdecomp, _ =>
    let w1 := word1 (idx ⟨0, by omega⟩)
    let r := rep1Of (idx ⟨0, by omega⟩)
    rcases applyPackedWord_decomp w1 idx c hdecomp with ⟨c1, hc1⟩
    let idx1 : Fin 4 → Fin 224 := fun j => applyPackedWord w1 (idx j)
    have hEO1 : ∀ x : Fin 32, sumR 4 (fun j => Cyclo8Ring.mul (c1 j) (Cyclo8Ring.ofZi (ray224Zi (idx1 j) x))) =
        Cyclo8Ring.add (Cyclo8Ring.ofZi (tState5E x)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (tState5O x))) :=
      fun x => (hc1 x).trans (tState5_eq_EO x)
    have hhit0 : idx1 ⟨0, by omega⟩ = rep1Idx r := word1_hits_rep1 (idx ⟨0, by omega⟩)
    rcases certK4_dispatch r with ⟨cert, hcert⟩
    exact checkHexCert_sound (N := 32) (k := 4) (m := 3) (nC := 224) (by omega) rfl
      (fun j => ray224Zi (idx1 j)) c1 tState5E tState5O (fun j x => ray224Zi_l1 (idx1 j) x) hEO1
      (packBasis3 E5Hex O5Hex (ray224Hex (rep1Idx r).val)) E5Hex O5Hex cands224Hex cert E5Hex_eq O5Hex_eq
      (fun w horth i => by
        have hd := dual_orthogonal_of_decomp (by omega) (fun j => ray224Zi (idx1 j)) c1 tState5E tState5O (fun j x => ray224Zi_l1 (idx1 j) x) hEO1 w horth
        change dotF 32 w (@toVecF 32 (sliceAt (packBasis3 E5Hex O5Hex (ray224Hex (rep1Idx r).val)) 544 mask544 i.val)) = 0
        rcases i with ⟨iv, hiv⟩; unfold packBasis3
        match iv, hiv with
        | 0, _ => rw [sliceAt_cons_zero _ _ E5Hex_lt]; have hf : @toVecF 32 E5Hex = fun x => Zi.phi (tState5E x) := funext E5Hex_eq; rw [hf]; exact hd.1
        | 1, _ => rw [sliceAt_cons_succ _ _ 0 E5Hex_lt, sliceAt_cons_zero _ _ O5Hex_lt]; have hf : @toVecF 32 O5Hex = fun x => Zi.phi (tState5O x) := funext O5Hex_eq; rw [hf]; exact hd.2
        | 2, _ =>
          rw [sliceAt_cons_succ _ _ 1 E5Hex_lt, sliceAt_cons_succ _ _ 0 O5Hex_lt, sliceAt_single _ (ray224Hex_lt _)]
          have h0 := horth ⟨0, by omega⟩; rw [hhit0] at h0
          have hf : @toVecF 32 (ray224Hex (rep1Idx r).val) = fun x => Zi.phi (ray224Zi (rep1Idx r) x) := funext (cands224Hex_eq (rep1Idx r))
          rw [hf]; exact h0)
      (fun j => (idx1 j).val) (fun j => (idx1 j).isLt)
      (fun j1 j2 h => hinj j1 j2 (applyPackedWord_inj w1 (Fin.ext h)))
      (fun j x => cands224Hex_eq (idx1 j) x) hcert
  | 5, _, idx, hinj, c, hdecomp, _ =>
    let w1 := word1 (idx ⟨0, by omega⟩)
    let r := rep1Of (idx ⟨0, by omega⟩)
    rcases applyPackedWord_decomp w1 idx c hdecomp with ⟨c1, hc1⟩
    let idx1 : Fin 5 → Fin 224 := fun j => applyPackedWord w1 (idx j)
    have hhit0 : idx1 ⟨0, by omega⟩ = rep1Idx r := word1_hits_rep1 (idx ⟨0, by omega⟩)
    have hne1 : rep1Idx r ≠ idx1 ⟨1, by omega⟩ := by
      intro he; rw [← hhit0] at he
      have h01 := hinj ⟨0, by omega⟩ ⟨1, by omega⟩ (applyPackedWord_inj w1 he)
      cases h01
    let w2 := word2 r (idx1 ⟨1, by omega⟩)
    let p := rep2Of r (idx1 ⟨1, by omega⟩)
    rcases applyPackedWord_decomp w2 idx1 c1 hc1 with ⟨c2, hc2⟩
    let idx2 : Fin 5 → Fin 224 := fun j => applyPackedWord w2 (idx1 j)
    have hEO2 : ∀ x : Fin 32, sumR 5 (fun j => Cyclo8Ring.mul (c2 j) (Cyclo8Ring.ofZi (ray224Zi (idx2 j) x))) =
        Cyclo8Ring.add (Cyclo8Ring.ofZi (tState5E x)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (tState5O x))) :=
      fun x => (hc2 x).trans (tState5_eq_EO x)
    have hhit2 := word2_hits_rep2 r (idx1 ⟨1, by omega⟩) hne1
    rw [← hhit0] at hhit2
    rcases certK5_dispatch p with ⟨cert, hcert⟩
    exact checkHexCert_sound (N := 32) (k := 5) (m := 4) (nC := 224) (by omega) rfl
      (fun j => ray224Zi (idx2 j)) c2 tState5E tState5O (fun j x => ray224Zi_l1 (idx2 j) x) hEO2
      (packBasis4 E5Hex O5Hex (ray224Hex (rep2A p).val) (ray224Hex (rep2B p).val)) E5Hex O5Hex cands224Hex cert E5Hex_eq O5Hex_eq
      (fun w horth i => by
        have hd := dual_orthogonal_of_decomp (by omega) (fun j => ray224Zi (idx2 j)) c2 tState5E tState5O (fun j x => ray224Zi_l1 (idx2 j) x) hEO2 w horth
        change dotF 32 w (@toVecF 32 (sliceAt (packBasis4 E5Hex O5Hex (ray224Hex (rep2A p).val) (ray224Hex (rep2B p).val)) 544 mask544 i.val)) = 0
        rcases i with ⟨iv, hiv⟩; unfold packBasis4
        match iv, hiv with
        | 0, _ => rw [sliceAt_cons_zero _ _ E5Hex_lt]; have hf : @toVecF 32 E5Hex = fun x => Zi.phi (tState5E x) := funext E5Hex_eq; rw [hf]; exact hd.1
        | 1, _ => rw [sliceAt_cons_succ _ _ 0 E5Hex_lt, sliceAt_cons_zero _ _ O5Hex_lt]; have hf : @toVecF 32 O5Hex = fun x => Zi.phi (tState5O x) := funext O5Hex_eq; rw [hf]; exact hd.2
        | 2, _ =>
          rw [sliceAt_cons_succ _ _ 1 E5Hex_lt, sliceAt_cons_succ _ _ 0 O5Hex_lt, sliceAt_cons_zero _ _ (ray224Hex_lt _)]
          have h0 := horth ⟨0, by omega⟩; have h1 := horth ⟨1, by omega⟩
          have hf : @toVecF 32 (ray224Hex (rep2A p).val) = fun x => Zi.phi (ray224Zi (rep2A p) x) := funext (cands224Hex_eq (rep2A p))
          rw [hf]
          rcases hhit2 with ⟨ha, _⟩ | ⟨_, ha⟩
          · change idx2 ⟨0, by omega⟩ = rep2A p at ha; rw [ha] at h0; exact h0
          · change idx2 ⟨1, by omega⟩ = rep2A p at ha; rw [ha] at h1; exact h1
        | 3, _ =>
          rw [sliceAt_cons_succ _ _ 2 E5Hex_lt, sliceAt_cons_succ _ _ 1 O5Hex_lt, sliceAt_cons_succ _ _ 0 (ray224Hex_lt _), sliceAt_single _ (ray224Hex_lt _)]
          have h0 := horth ⟨0, by omega⟩; have h1 := horth ⟨1, by omega⟩
          have hf : @toVecF 32 (ray224Hex (rep2B p).val) = fun x => Zi.phi (ray224Zi (rep2B p) x) := funext (cands224Hex_eq (rep2B p))
          rw [hf]
          rcases hhit2 with ⟨_, hb⟩ | ⟨hb, _⟩
          · change idx2 ⟨1, by omega⟩ = rep2B p at hb; rw [hb] at h1; exact h1
          · change idx2 ⟨0, by omega⟩ = rep2B p at hb; rw [hb] at h0; exact h0)
      (fun j => (idx2 j).val) (fun j => (idx2 j).isLt)
      (fun j1 j2 h => hinj j1 j2 (applyPackedWord_inj w1 (applyPackedWord_inj w2 (Fin.ext h))))
      (fun j x => cands224Hex_eq (idx2 j) x) hcert
  | _ + 6, hk, _, _, _, _, _ => exact False.elim (by omega)

private theorem sumR_merge_dup {R : Type} [Cyclo8Ring R] {k : Nat}
    (j1 j2 : Fin (k + 1)) (hlt : j1.val < j2.val)
    (f : Fin (k + 1) → R) (v : Fin (k + 1) → R) (hveq : v j1 = v j2) :
    sumR (k + 1) (fun j => Cyclo8Ring.mul (f j) (v j)) =
    sumR k (fun j : Fin k =>
      let j' : Fin (k + 1) := if j.val < j2.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
      Cyclo8Ring.mul (if j'.val = j1.val then Cyclo8Ring.add (f j1) (f j2) else f j') (v j')) := by
  -- Use `sumR_split` by induction on `k`? Even simpler: prove via `sumR_drop` + `sumR_add_at`!
  have hdrop : ∀ (n : Nat) (p : Fin (n + 1)) (g : Fin (n + 1) → R),
      sumR (n + 1) g = Cyclo8Ring.add (g p) (sumR n (fun j : Fin n =>
        g (if j.val < p.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩))) := by
    intro n; induction n with
    | zero =>
      intro p g; have hp : p = ⟨0, by omega⟩ := Fin.ext (by omega); subst hp
      change Cyclo8Ring.add Cyclo8Ring.zero (g ⟨0, by omega⟩) = Cyclo8Ring.add (g ⟨0, by omega⟩) Cyclo8Ring.zero
      rw [Cyclo8Ring.zero_add, Cyclo8Ring.add_zero]
    | succ m ih =>
      intro p g
      cases Decidable.em (p.val = m + 1) with
      | inl hlast =>
        have hp : p = ⟨m + 1, by omega⟩ := Fin.ext hlast; rw [hp]
        change Cyclo8Ring.add (sumR (m + 1) (fun j => g ⟨j.val, by omega⟩)) (g ⟨m + 1, by omega⟩) = _
        rw [Cyclo8Ring.add_comm]; congr 1; apply sumR_congr; intro j
        simp only [j.isLt, ↓reduceIte]
      | inr hnot =>
        let p' : Fin (m + 1) := ⟨p.val, by omega⟩
        change Cyclo8Ring.add (sumR (m + 1) (fun j => g ⟨j.val, by omega⟩)) (g ⟨m + 1, by omega⟩) = _
        rw [ih p' (fun j => g ⟨j.val, by omega⟩), Cyclo8Ring.add_assoc]
        congr 1
        change Cyclo8Ring.add (sumR m _) (g ⟨m + 1, by omega⟩) =
               Cyclo8Ring.add (sumR m _) (g (if m < p.val then ⟨m, by omega⟩ else ⟨m + 1, by omega⟩))
        have hmp : ¬(m < p.val) := by omega
        simp only [hmp, ↓reduceIte]; congr 1; apply sumR_congr; intro j
        cases Decidable.em (j.val < p.val) with
        | inl h => simp only [h, ↓reduceIte, p']
        | inr h => simp only [h, ↓reduceIte, p']
  let j1' : Fin k := ⟨j1.val, by omega⟩
  cases k with
  | zero => exact False.elim (by omega)
  | succ k' =>
    have hdropL := hdrop (k' + 1) j2 (fun j => Cyclo8Ring.mul (f j) (v j))
    rw [hdropL]
    have hdrop1L := hdrop k' j1' (fun j : Fin (k' + 1) =>
      let j' : Fin (k' + 2) := if j.val < j2.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
      Cyclo8Ring.mul (f j') (v j'))
    have hdrop1R := hdrop k' j1' (fun j : Fin (k' + 1) =>
      let j' : Fin (k' + 2) := if j.val < j2.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
      Cyclo8Ring.mul (if j'.val = j1.val then Cyclo8Ring.add (f j1) (f j2) else f j') (v j'))
    rw [hdrop1L, hdrop1R, ← Cyclo8Ring.add_assoc]
    congr 1
    · dsimp only [j1']; simp only [hlt, ↓reduceIte]
      rw [← hveq, Cyclo8Ring.add_comm, Cyclo8Ring.right_distrib]
    · apply sumR_congr; intro t
      dsimp only; split
      · rename_i hlt_t
        have hlt_t' : t.val < j1.val := hlt_t
        have htj2 : t.val < j2.val := by omega
        have hne1 : (if t.val < j2.val then (⟨t.val, by omega⟩ : Fin (k' + 2)) else ⟨t.val + 1, by omega⟩).val ≠ j1.val := by
          simp only [htj2, ↓reduceIte]; omega
        simp only [hne1, ↓reduceIte]
      · rename_i hge_t
        have hge_t' : ¬(t.val < j1.val) := hge_t
        have hne1 : (if t.val + 1 < j2.val then (⟨t.val + 1, by omega⟩ : Fin (k' + 2)) else ⟨t.val + 1 + 1, by omega⟩).val ≠ j1.val := by
          split <;> (dsimp only; omega)
        simp only [hne1, ↓reduceIte]

/-- **Exhaustive 5-Term Exclusion on the 224 Surviving 5-Qubit Rays:**
    NO `k`-term (`k ≤ 5`) decomposition of `tState 5` using rays from `ray224Zi`
    exists over ANY `Cyclo8Ring R`! -/
theorem no_T5_decomp_in_224 {R : Type} [Cyclo8Ring R] {k : Nat} (hk : k ≤ 5)
    (idx : Fin k → Fin 224) (c : Fin k → R)
    (hdecomp : ∀ x : Fin 32,
      sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (ray224Zi (idx j) x))) = tState 5 x) :
    False := by
  induction k with
  | zero => exact no_T5_decomp_in_224_inj hk idx (fun j1 => Fin.elim0 j1) c hdecomp
  | succ m ih =>
    cases hf : (List.finRange (m + 1)).findSome? (fun j1 =>
      (List.finRange (m + 1)).findSome? (fun j2 =>
        if j1.val < j2.val ∧ idx j1 = idx j2 then some (j1, j2) else none)) with
    | none =>
      apply no_T5_decomp_in_224_inj hk idx _ c hdecomp
      intro j1 j2 heq
      have hnone : ∀ {α β : Type} (l : List α) (g : α → Option β),
          l.findSome? g = none → ∀ a ∈ l, g a = none := by
        intro α β l g; induction l with
        | nil => intro _ _ h; cases h
        | cons x xs ih =>
          intro h a ha; dsimp only [List.findSome?] at h
          cases hx : g x with
          | some _ => rw [hx] at h; cases h
          | none => rw [hx] at h; cases ha with | head => exact hx | tail _ hm => exact ih h a hm
      cases Nat.lt_trichotomy j1.val j2.val with
      | inl hlt =>
        have h1 := hnone _ _ hf j1 (List.mem_finRange j1)
        have h2 := hnone _ _ h1 j2 (List.mem_finRange j2)
        simp only [hlt, heq, and_self, ↓reduceIte] at h2; cases h2
      | inr hge =>
        cases hge with
        | inl he => exact Fin.ext he
        | inr hgt =>
          have h1 := hnone _ _ hf j2 (List.mem_finRange j2)
          have h2 := hnone _ _ h1 j1 (List.mem_finRange j1)
          simp only [hgt, heq.symm, and_self, ↓reduceIte] at h2; cases h2
    | some p =>
      have hmem : ∀ {α β : Type} (l : List α) (g : α → Option β) (b : β),
          l.findSome? g = some b → ∃ a ∈ l, g a = some b := by
        intro α β l g b; induction l with
        | nil => intro h; cases h
        | cons x xs ih =>
          intro h; dsimp only [List.findSome?] at h
          cases hx : g x with
          | some b' => rw [hx] at h; injection h with he; subst he; exact ⟨x, List.Mem.head _, hx⟩
          | none => rw [hx] at h; rcases ih h with ⟨a, hm, ha⟩; exact ⟨a, List.Mem.tail _ hm, ha⟩
      rcases hmem _ _ _ hf with ⟨j1, _, hj1⟩
      rcases hmem _ _ _ hj1 with ⟨j2, _, hj2⟩
      cases Decidable.em (j1.val < j2.val ∧ idx j1 = idx j2) with
      | inr hno => simp only [hno, ↓reduceIte] at hj2; cases hj2
      | inl hyes =>
        let drop : Fin m → Fin (m + 1) := fun j => if j.val < j2.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
        let idx' : Fin m → Fin 224 := fun j => idx (drop j)
        let c' : Fin m → R := fun j => if (drop j).val = j1.val then Cyclo8Ring.add (c j1) (c j2) else c (drop j)
        apply ih (by omega) idx' c'
        intro x
        have hm := sumR_merge_dup j1 j2 hyes.1 c (fun j => Cyclo8Ring.ofZi (ray224Zi (idx j) x)) (by rw [hyes.2])
        exact hm.symm.trans (hdecomp x)

end Wirkung.ExactStabilizerRankT5T6.Final224
