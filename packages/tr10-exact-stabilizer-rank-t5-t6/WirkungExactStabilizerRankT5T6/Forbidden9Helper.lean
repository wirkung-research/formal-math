import WirkungExactStabilizerRankT5T6.Core
import WirkungExactStabilizerRankT5T6.Galois65537
import WirkungExactStabilizerRankT5T6.QuotientDual
import WirkungExactStabilizerRankT5T6.PauliProj
import WirkungExactStabilizerRankT5T6.RaysCanon
import WirkungExactStabilizerRankT5T6.HexBucket
import WirkungExactStabilizerRankT5T6.Final224Orbits
import WirkungExactStabilizerRankT5T6.Clifford3
import WirkungExactStabilizerRankT5T6.Rays34Enum
import WirkungExactStabilizerRankT5T6.Forbidden9Certs1
import WirkungExactStabilizerRankT5T6.Forbidden9Certs2
import WirkungExactStabilizerRankT5T6.Forbidden9Certs3

/-!
# Shared Proof Engine for the 9 Forbidden 5-Qubit Pauli Types (`Forbidden9Helper`)

Provides:
1. Exact `{0, ±1, ±i}` left-inverse `decodeF` of `Zi.phi` (`decodeF (Zi.phi z) = z` for `l1 z ≤ 1`).
2. `ray3Zi : Fin 1080 → Fin 8 → Zi` and `survRayZi` lifting `HexBucket` / `Clifford3`
   certificates directly to arbitrary `CanonRay 3` and surviving `CanonRay 4` families.
3. Unified 60-orbit `rep3E / rep3O / orbCert_ok` dispatcher across `Forbidden9Certs1..3`.
4. Pure-`Nat` `F_65537` cover-table checker (`checkCoverEntry`) + soundness (`checkCoverEntry_sound`).
5. Constant-shift `checkChunk` (`4,080`-ray witness chunks) + soundness (`checkChunk_sound`).
6. Master 4-qubit type refutation theorem `no_4q_decomp_of_type_data`, instantiated once per
   type in `Forbidden9Types1..3`.
-/

set_option maxRecDepth 65536
set_option exponentiation.threshold 600

namespace Wirkung.ExactStabilizerRankT5T6.Forbidden9Helper

open Wirkung.ExactStabilizerRankT5T6
open Wirkung.ExactStabilizerRankT5T6.Galois65537
open Wirkung.ExactStabilizerRankT5T6.QuotientDual
open Wirkung.ExactStabilizerRankT5T6.PauliProj
open Wirkung.ExactStabilizerRankT5T6.RaysCanon
open Wirkung.ExactStabilizerRankT5T6.HexBucket
open Wirkung.ExactStabilizerRankT5T6.Final224Orbits
open Wirkung.ExactStabilizerRankT5T6.Clifford3
open Wirkung.ExactStabilizerRankT5T6.Rays34Enum
open Wirkung.ExactStabilizerRankT5T6.Forbidden9Certs1
open Wirkung.ExactStabilizerRankT5T6.Forbidden9Certs2
open Wirkung.ExactStabilizerRankT5T6.Forbidden9Certs3

def mask100 : Nat := (1 <<< 100) - 1

/-! ### Exact `F_65537 → {0, ±1, ±i}` Left-Inverse `decodeF` -/

def decodeF (v : Nat) : Zi :=
  if Nat.beq v 1 then ⟨1, 0⟩
  else if Nat.beq v 256 then ⟨0, 1⟩
  else if Nat.beq v 65536 then ⟨-1, 0⟩
  else if Nat.beq v 65281 then ⟨0, -1⟩
  else ⟨0, 0⟩

def isUnitOrZeroF (v : Nat) : Bool :=
  Nat.beq v 0 || Nat.beq v 1 || Nat.beq v 256 || Nat.beq v 65281 || Nat.beq v 65536

theorem decodeF_l1 (v : Nat) : Zi.l1 (decodeF v) ≤ 1 := by
  unfold decodeF
  split
  · decide
  · split
    · decide
    · split
      · decide
      · split <;> decide

theorem decodeF_phi_of_l1 (z : Zi) (hl : Zi.l1 z ≤ 1) : decodeF (Zi.phi z) = z := by
  rcases z with ⟨a, b⟩
  change a.natAbs + b.natAbs ≤ 1 at hl
  cases a with
  | ofNat m =>
    cases m with
    | zero =>
      cases b with
      | ofNat n =>
        cases n with
        | zero => decide
        | succ n' =>
          cases n' with
          | zero => decide
          | succ _ => change 0 + ( _ + 2) ≤ 1 at hl; omega
      | negSucc n =>
        cases n with
        | zero => decide
        | succ _ => change 0 + (_ + 2) ≤ 1 at hl; omega
    | succ m' =>
      cases m' with
      | zero =>
        cases b with
        | ofNat n =>
          cases n with
          | zero => decide
          | succ _ => change 1 + (_ + 1) ≤ 1 at hl; omega
        | negSucc _ => change 1 + (_ + 1) ≤ 1 at hl; omega
      | succ _ => change (_ + 2) + b.natAbs ≤ 1 at hl; omega
  | negSucc m =>
    cases m with
    | zero =>
      cases b with
      | ofNat n =>
        cases n with
        | zero => decide
        | succ _ => change 1 + (_ + 1) ≤ 1 at hl; omega
      | negSucc _ => change 1 + (_ + 1) ≤ 1 at hl; omega
    | succ _ => change (_ + 2) + b.natAbs ≤ 1 at hl; omega

theorem phi_decodeF_of_unit (v : Nat) (hu : isUnitOrZeroF v = true) : Zi.phi (decodeF v) = v := by
  unfold isUnitOrZeroF at hu
  simp only [Bool.or_eq_true] at hu
  rcases hu with (((h | h) | h) | h) | h <;> (have hv := Nat.eq_of_beq_eq_true h; subst hv; decide)

theorem canonVec_l1 (n : Nat) (r : CanonRay n) (x : Fin (2 ^ n)) : Zi.l1 (canonVec n r x) ≤ 1 := by
  unfold canonVec; dsimp only
  split
  · rw [Zi.powI_l1]; decide
  · decide

private theorem cands3Hex_unit :
    forAllLT 1080 (fun i =>
      forAllLT 8 (fun x =>
        isUnitOrZeroF (Nat.land (Nat.shiftRight cands3Hex (Nat.add (Nat.mul i 136) (Nat.mul x 17))) 0x1ffff))) = true := by
  decide

private theorem slice_unit_eq (hex stride mask _nC _N i x : Nat)
    (hmask : mask = 2 ^ stride - 1) (hx_bound : x * 17 + 17 ≤ stride) :
    (sliceAt hex stride mask i >>> (x * 17)) &&& 0x1ffff =
    Nat.land (Nat.shiftRight hex (Nat.add (Nat.mul i stride) (Nat.mul x 17))) 0x1ffff := by
  unfold sliceAt
  rw [hmask, and_two_pow_sub_one_eq_mod_c]
  change (((hex >>> (i * stride)) % 2 ^ stride) >>> (x * 17)) &&& (2 ^ 17 - 1) =
         (hex >>> (i * stride + x * 17)) &&& (2 ^ 17 - 1)
  rw [and_two_pow_sub_one_eq_mod_c, and_two_pow_sub_one_eq_mod_c,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hsplit : stride = x * 17 + (17 + (stride - x * 17 - 17)) := by omega
  have h1 : hex / 2 ^ (i * stride + x * 17) = (hex / 2 ^ (i * stride)) / 2 ^ (x * 17) := by
    rw [Nat.pow_add, Nat.div_div_eq_div_mul]
  rw [h1]
  generalize hex / 2 ^ (i * stride) = u
  have h2 : u % 2 ^ stride / 2 ^ (x * 17) % 2 ^ 17 = u / 2 ^ (x * 17) % 2 ^ 17 := by
    have hp1 : 2 ^ stride = 2 ^ (x * 17) * (2 ^ 17 * 2 ^ (stride - x * 17 - 17)) := by
      conv => lhs; rw [hsplit]
      rw [Nat.pow_add, Nat.pow_add]
    rw [hp1, mod_mul_right_div_self_c, Nat.mod_mul_right_mod]
  exact h2

def ray3Zi (i : Fin 1080) (x : Fin 8) : Zi :=
  decodeF (@toVecF 8 (sliceAt cands3Hex 136 mask136 i.val) x)

theorem ray3Zi_l1 (i : Fin 1080) (x : Fin 8) : Zi.l1 (ray3Zi i x) ≤ 1 :=
  decodeF_l1 _

theorem phi_ray3Zi (i : Fin 1080) (x : Fin 8) :
    @toVecF 8 (sliceAt cands3Hex 136 mask136 i.val) x = Zi.phi (ray3Zi i x) := by
  unfold ray3Zi
  have hu := forAllLT_spec (forAllLT_spec cands3Hex_unit i.val i.isLt) x.val x.isLt
  have hmask : mask136 = 2 ^ 136 - 1 := by unfold mask136; rw [Nat.shiftLeft_eq, Nat.one_mul]
  have heq := slice_unit_eq cands3Hex 136 mask136 1080 8 i.val x.val hmask (by have := x.isLt; omega)
  change ((sliceAt cands3Hex 136 mask136 i.val >>> (x.val * 17)) &&& 0x1ffff) =
    Zi.phi (decodeF ((sliceAt cands3Hex 136 mask136 i.val >>> (x.val * 17)) &&& 0x1ffff))
  rw [heq]; exact (phi_decodeF_of_unit _ hu).symm

theorem canonRay3_eq_ray3Zi (r : CanonRay 3) (x : Fin 8) :
    canonVec 3 r x = ray3Zi ⟨canonRay3IdxVal r, (canonRay3_in_cands3 r).1⟩ x := by
  unfold ray3Zi
  rw [(canonRay3_in_cands3 r).2 x, decodeF_phi_of_l1 _ (canonVec_l1 3 r x)]

/-! ### Unified 60-Orbit 3-Qubit `HexCert` Dispatcher -/

def rep3E (oid : Nat) : Nat :=
  match oid with
  | 0 => rep3E_0 | 1 => rep3E_1 | 2 => rep3E_2 | 3 => rep3E_3 | 4 => rep3E_4 | 5 => rep3E_5
  | 6 => rep3E_6 | 7 => rep3E_7 | 8 => rep3E_8 | 9 => rep3E_9 | 10 => rep3E_10 | 11 => rep3E_11
  | 12 => rep3E_12 | 13 => rep3E_13 | 14 => rep3E_14 | 15 => rep3E_15 | 16 => rep3E_16 | 17 => rep3E_17
  | 18 => rep3E_18 | 19 => rep3E_19 | 20 => rep3E_20 | 21 => rep3E_21 | 22 => rep3E_22 | 23 => rep3E_23
  | 24 => rep3E_24 | 25 => rep3E_25 | 26 => rep3E_26 | 27 => rep3E_27 | 28 => rep3E_28 | 29 => rep3E_29
  | 30 => rep3E_30 | 31 => rep3E_31 | 32 => rep3E_32 | 33 => rep3E_33 | 34 => rep3E_34 | 35 => rep3E_35
  | 36 => rep3E_36 | 37 => rep3E_37 | 38 => rep3E_38 | 39 => rep3E_39 | 40 => rep3E_40 | 41 => rep3E_41
  | 42 => rep3E_42 | 43 => rep3E_43 | 44 => rep3E_44 | 45 => rep3E_45 | 46 => rep3E_46 | 47 => rep3E_47
  | 48 => rep3E_48 | 49 => rep3E_49 | 50 => rep3E_50 | 51 => rep3E_51 | 52 => rep3E_52 | 53 => rep3E_53
  | 54 => rep3E_54 | 55 => rep3E_55 | 56 => rep3E_56 | 57 => rep3E_57 | 58 => rep3E_58 | 59 => rep3E_59
  | _ => 0

def rep3O (oid : Nat) : Nat :=
  match oid with
  | 0 => rep3O_0 | 1 => rep3O_1 | 2 => rep3O_2 | 3 => rep3O_3 | 4 => rep3O_4 | 5 => rep3O_5
  | 6 => rep3O_6 | 7 => rep3O_7 | 8 => rep3O_8 | 9 => rep3O_9 | 10 => rep3O_10 | 11 => rep3O_11
  | 12 => rep3O_12 | 13 => rep3O_13 | 14 => rep3O_14 | 15 => rep3O_15 | 16 => rep3O_16 | 17 => rep3O_17
  | 18 => rep3O_18 | 19 => rep3O_19 | 20 => rep3O_20 | 21 => rep3O_21 | 22 => rep3O_22 | 23 => rep3O_23
  | 24 => rep3O_24 | 25 => rep3O_25 | 26 => rep3O_26 | 27 => rep3O_27 | 28 => rep3O_28 | 29 => rep3O_29
  | 30 => rep3O_30 | 31 => rep3O_31 | 32 => rep3O_32 | 33 => rep3O_33 | 34 => rep3O_34 | 35 => rep3O_35
  | 36 => rep3O_36 | 37 => rep3O_37 | 38 => rep3O_38 | 39 => rep3O_39 | 40 => rep3O_40 | 41 => rep3O_41
  | 42 => rep3O_42 | 43 => rep3O_43 | 44 => rep3O_44 | 45 => rep3O_45 | 46 => rep3O_46 | 47 => rep3O_47
  | 48 => rep3O_48 | 49 => rep3O_49 | 50 => rep3O_50 | 51 => rep3O_51 | 52 => rep3O_52 | 53 => rep3O_53
  | 54 => rep3O_54 | 55 => rep3O_55 | 56 => rep3O_56 | 57 => rep3O_57 | 58 => rep3O_58 | 59 => rep3O_59
  | _ => 0

theorem rep3E_lt (oid : Nat) (h : oid < 60) : rep3E oid < 2 ^ 136 := by
  have hb : forAllLT 60 (fun i => Nat.blt (rep3E i) (1 <<< 136)) = true := by decide
  have h1 := Nat.le_of_ble_eq_true (forAllLT_spec hb oid h)
  rw [Nat.shiftLeft_eq, Nat.one_mul] at h1; exact h1

theorem rep3O_lt (oid : Nat) (h : oid < 60) : rep3O oid < 2 ^ 136 := by
  have hb : forAllLT 60 (fun i => Nat.blt (rep3O i) (1 <<< 136)) = true := by decide
  have h1 := Nat.le_of_ble_eq_true (forAllLT_spec hb oid h)
  rw [Nat.shiftLeft_eq, Nat.one_mul] at h1; exact h1

theorem orbCert_ok (oid : Nat) (h : oid < 60) :
    ∃ cert : HexCert,
      checkHexCert 8 2 1080 (rep3E oid + (rep3O oid <<< 136)) (rep3E oid) (rep3O oid) cands3Hex cert = true := by
  match oid, h with
  | 0, _ => exact ⟨cert3_0, cert3_0_ok⟩ | 1, _ => exact ⟨cert3_1, cert3_1_ok⟩ | 2, _ => exact ⟨cert3_2, cert3_2_ok⟩
  | 3, _ => exact ⟨cert3_3, cert3_3_ok⟩ | 4, _ => exact ⟨cert3_4, cert3_4_ok⟩ | 5, _ => exact ⟨cert3_5, cert3_5_ok⟩
  | 6, _ => exact ⟨cert3_6, cert3_6_ok⟩ | 7, _ => exact ⟨cert3_7, cert3_7_ok⟩ | 8, _ => exact ⟨cert3_8, cert3_8_ok⟩
  | 9, _ => exact ⟨cert3_9, cert3_9_ok⟩ | 10, _ => exact ⟨cert3_10, cert3_10_ok⟩ | 11, _ => exact ⟨cert3_11, cert3_11_ok⟩
  | 12, _ => exact ⟨cert3_12, cert3_12_ok⟩ | 13, _ => exact ⟨cert3_13, cert3_13_ok⟩ | 14, _ => exact ⟨cert3_14, cert3_14_ok⟩
  | 15, _ => exact ⟨cert3_15, cert3_15_ok⟩ | 16, _ => exact ⟨cert3_16, cert3_16_ok⟩ | 17, _ => exact ⟨cert3_17, cert3_17_ok⟩
  | 18, _ => exact ⟨cert3_18, cert3_18_ok⟩ | 19, _ => exact ⟨cert3_19, cert3_19_ok⟩ | 20, _ => exact ⟨cert3_20, cert3_20_ok⟩
  | 21, _ => exact ⟨cert3_21, cert3_21_ok⟩ | 22, _ => exact ⟨cert3_22, cert3_22_ok⟩ | 23, _ => exact ⟨cert3_23, cert3_23_ok⟩
  | 24, _ => exact ⟨cert3_24, cert3_24_ok⟩ | 25, _ => exact ⟨cert3_25, cert3_25_ok⟩ | 26, _ => exact ⟨cert3_26, cert3_26_ok⟩
  | 27, _ => exact ⟨cert3_27, cert3_27_ok⟩ | 28, _ => exact ⟨cert3_28, cert3_28_ok⟩ | 29, _ => exact ⟨cert3_29, cert3_29_ok⟩
  | 30, _ => exact ⟨cert3_30, cert3_30_ok⟩ | 31, _ => exact ⟨cert3_31, cert3_31_ok⟩ | 32, _ => exact ⟨cert3_32, cert3_32_ok⟩
  | 33, _ => exact ⟨cert3_33, cert3_33_ok⟩ | 34, _ => exact ⟨cert3_34, cert3_34_ok⟩ | 35, _ => exact ⟨cert3_35, cert3_35_ok⟩
  | 36, _ => exact ⟨cert3_36, cert3_36_ok⟩ | 37, _ => exact ⟨cert3_37, cert3_37_ok⟩ | 38, _ => exact ⟨cert3_38, cert3_38_ok⟩
  | 39, _ => exact ⟨cert3_39, cert3_39_ok⟩ | 40, _ => exact ⟨cert3_40, cert3_40_ok⟩ | 41, _ => exact ⟨cert3_41, cert3_41_ok⟩
  | 42, _ => exact ⟨cert3_42, cert3_42_ok⟩ | 43, _ => exact ⟨cert3_43, cert3_43_ok⟩ | 44, _ => exact ⟨cert3_44, cert3_44_ok⟩
  | 45, _ => exact ⟨cert3_45, cert3_45_ok⟩ | 46, _ => exact ⟨cert3_46, cert3_46_ok⟩ | 47, _ => exact ⟨cert3_47, cert3_47_ok⟩
  | 48, _ => exact ⟨cert3_48, cert3_48_ok⟩ | 49, _ => exact ⟨cert3_49, cert3_49_ok⟩ | 50, _ => exact ⟨cert3_50, cert3_50_ok⟩
  | 51, _ => exact ⟨cert3_51, cert3_51_ok⟩ | 52, _ => exact ⟨cert3_52, cert3_52_ok⟩ | 53, _ => exact ⟨cert3_53, cert3_53_ok⟩
  | 54, _ => exact ⟨cert3_54, cert3_54_ok⟩ | 55, _ => exact ⟨cert3_55, cert3_55_ok⟩ | 56, _ => exact ⟨cert3_56, cert3_56_ok⟩
  | 57, _ => exact ⟨cert3_57, cert3_57_ok⟩ | 58, _ => exact ⟨cert3_58, cert3_58_ok⟩ | 59, _ => exact ⟨cert3_59, cert3_59_ok⟩
  | _ + 60, h => exact False.elim (by omega)

/-! ### `S_3` Decoding + Pure-`Nat` `F_65537` Pauli Projection & `Cliff3` Evaluator -/

def perm3OfCode (c : Nat) : Fin 3 → Fin 3 :=
  match c with
  | 0 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
  | 1 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨2, by decide⟩ | _ => ⟨1, by decide⟩
  | 2 => fun i => match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | _ => ⟨2, by decide⟩
  | 3 => fun i => match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
  | 4 => fun i => match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | _ => ⟨1, by decide⟩
  | _ => fun i => match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩

def invPerm3OfCode (c : Nat) : Fin 3 → Fin 3 :=
  match c with
  | 3 => perm3OfCode 4
  | 4 => perm3OfCode 3
  | _ => perm3OfCode c

theorem perm3OfCode_left_inv (c : Nat) (i : Fin 3) :
    invPerm3OfCode c (perm3OfCode c i) = i := by
  have h : ∀ k : Fin 6, ∀ j : Fin 3, invPerm3OfCode k.val (perm3OfCode k.val j) = j := by decide
  cases Decidable.em (c < 6) with
  | inl hc => exact h ⟨c, hc⟩ i
  | inr hc =>
    have hc5 : ∀ j : Fin 3, invPerm3OfCode c (perm3OfCode c j) = invPerm3OfCode 5 (perm3OfCode 5 j) := by
      intro j; unfold invPerm3OfCode perm3OfCode
      have h0 : c ≠ 0 := by omega
      have h1 : c ≠ 1 := by omega
      have h2 : c ≠ 2 := by omega
      have h3 : c ≠ 3 := by omega
      have h4 : c ≠ 4 := by omega
      match c, h0, h1, h2, h3, h4 with | _ + 5, _, _, _, _, _ => rfl
    rw [hc5]; exact h ⟨5, by decide⟩ i

theorem perm3OfCode_right_inv (c : Nat) (i : Fin 3) :
    perm3OfCode c (invPerm3OfCode c i) = i := by
  have h : ∀ k : Fin 6, ∀ j : Fin 3, perm3OfCode k.val (invPerm3OfCode k.val j) = j := by decide
  cases Decidable.em (c < 6) with
  | inl hc => exact h ⟨c, hc⟩ i
  | inr hc =>
    have hc5 : ∀ j : Fin 3, perm3OfCode c (invPerm3OfCode c j) = perm3OfCode 5 (invPerm3OfCode 5 j) := by
      intro j; unfold invPerm3OfCode perm3OfCode
      have h0 : c ≠ 0 := by omega
      have h1 : c ≠ 1 := by omega
      have h2 : c ≠ 2 := by omega
      have h3 : c ≠ 3 := by omega
      have h4 : c ≠ 4 := by omega
      match c, h0, h1, h2, h3, h4 with | _ + 5, _, _, _, _, _ => rfl
    rw [hc5]; exact h ⟨5, by decide⟩ i

def cliff3OfWord (w : Nat) : Cliff3 :=
  let pc := (w >>> 17) &&& 7
  { perm := perm3OfCode pc,
    invPerm := invPerm3OfCode pc,
    left_inv := perm3OfCode_left_inv pc,
    right_inv := perm3OfCode_right_inv pc,
    xmask := (w >>> 20) &&& 7,
    s0 := (w >>> 23) &&& 3,
    s1 := (w >>> 25) &&& 3,
    s2 := (w >>> 27) &&& 3,
    cz01 := (((w >>> 29) &&& 1) == 1),
    cz02 := (((w >>> 30) &&& 1) == 1),
    cz12 := (((w >>> 31) &&& 1) == 1) }

def powIF (q : Nat) : Nat :=
  match q % 4 with
  | 0 => 1
  | 1 => 256
  | 2 => 65536
  | _ => 65281

theorem phi_powI_eq (q : Nat) : Zi.phi (Zi.powI q) = powIF q := by
  unfold Zi.powI powIF
  have h : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> decide

def proj3F (a4 b4 s4 p4 V4Hex y : Nat) : Nat :=
  if Nat.beq a4 0 then
    @toVecF 16 V4Hex ⟨zMinusCoord 3 b4 s4 p4 y % 16, Nat.mod_lt _ (by decide)⟩
  else
    let x0 := insBit p4 0 y
    let x1 := (x0 ^^^ a4) % 16
    let v0 := @toVecF 16 V4Hex ⟨x0 % 16, Nat.mod_lt _ (by decide)⟩
    let v1 := @toVecF 16 V4Hex ⟨x1, Nat.mod_lt _ (by decide)⟩
    let ph := powIF (pauliPhase 4 a4 b4 s4 x0)
    (v0 + (P - (ph * v1) % P)) % P

theorem proj3F_eq_phi (a4 b4 s4 p4 : Nat) (hp : p4 ≤ 3) (V4Hex : Nat) (V4 : Fin 16 → Zi)
    (hV : ∀ x : Fin 16, @toVecF 16 V4Hex x = Zi.phi (V4 x)) (y : Fin 8) :
    proj3F a4 b4 s4 p4 V4Hex y.val = Zi.phi (projMinusZi 3 a4 b4 s4 p4 hp V4 y) := by
  unfold proj3F projMinusZi
  cases ha : Nat.beq a4 0 with
  | true =>
    have ha2 : (a4 == 0) = true := ha
    simp only [ha2, ↓reduceIte]
    have hlt : zMinusCoord 3 b4 s4 p4 y.val < 16 := zMinusCoord_lt hp y.isLt
    have hmod : zMinusCoord 3 b4 s4 p4 y.val % 16 = zMinusCoord 3 b4 s4 p4 y.val := Nat.mod_eq_of_lt hlt
    have hfin : (⟨zMinusCoord 3 b4 s4 p4 y.val % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) =
        ⟨zMinusCoord 3 b4 s4 p4 y.val, hlt⟩ := Fin.ext hmod
    rw [hfin, hV]
  | false =>
    have ha2 : (a4 == 0) = false := ha
    simp only [ha2, Bool.false_eq_true, ↓reduceIte]
    have hlt0 : insBit p4 0 y.val < 16 := insBit_lt hp y.isLt
    have hmod0 : insBit p4 0 y.val % 16 = insBit p4 0 y.val := Nat.mod_eq_of_lt hlt0
    have hfin0 : (⟨insBit p4 0 y.val % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) =
        ⟨insBit p4 0 y.val, hlt0⟩ := Fin.ext hmod0
    rw [hfin0, hV, hV, Zi.phi_add, Zi.phi_neg, Zi.phi_mul, phi_powI_eq]
    generalize Zi.phi (V4 ⟨insBit p4 0 y.val, hlt0⟩) = u0
    generalize (powIF (pauliPhase 4 a4 b4 s4 (insBit p4 0 y.val)) * Zi.phi (V4 ⟨(insBit p4 0 y.val ^^^ a4) % 16, Nat.mod_lt _ (by decide)⟩)) % P = u1
    rw [Nat.add_mod u0 ((P - u1) % P), Nat.mod_mod, ← Nat.add_mod]

def cliff3F (M : Cliff3) (f : Nat → Nat) (x : Nat) : Nat :=
  (powIF (M.phase x) * f ((permBits3 M.perm x ^^^ (M.xmask % 8)) % 8)) % P

theorem cliff3F_eq_phi (M : Cliff3) (f : Nat → Nat) (v : Fin 8 → Zi)
    (hf : ∀ y : Fin 8, f y.val = Zi.phi (v y)) (x : Fin 8) :
    cliff3F M f x.val = Zi.phi (M.actZi v x) := by
  unfold cliff3F Cliff3.actZi
  rw [Zi.phi_mul, phi_powI_eq, ← hf ⟨(permBits3 M.perm x.val ^^^ (M.xmask % 8)) % 8, Nat.mod_lt _ (by decide)⟩]

def checkCoverEntry (E4Hex O4Hex w : Nat) : Bool :=
  let a4 := w &&& 0xf
  let b4 := (w >>> 4) &&& 0xf
  let s4 := (w >>> 8) &&& 1
  let p4 := (w >>> 9) &&& 3
  let oid := (w >>> 11) &&& 0x3f
  let pc := (w >>> 17) &&& 7
  let a00 := (w >>> 32) &&& 0x1ffff
  let a01 := (w >>> 49) &&& 0x1ffff
  let a10 := (w >>> 66) &&& 0x1ffff
  let a11 := (w >>> 83) &&& 0x1ffff
  let pivOk := if Nat.beq a4 0 then b4.testBit p4 else a4.testBit p4
  if Bool.not (pivOk && Nat.blt oid 60 && Nat.blt pc 6) then false else
  let M := cliff3OfWord w
  let rE := rep3E oid
  let rO := rep3O oid
  forAllLT 8 (fun x =>
    let me := cliff3F M (proj3F a4 b4 s4 p4 E4Hex) x
    let mo := cliff3F M (proj3F a4 b4 s4 p4 O4Hex) x
    Nat.beq ((a00 * me + a01 * mo) % P) ((rE >>> (x * 17)) &&& 0x1ffff) &&
    Nat.beq ((a10 * me + a11 * mo) % P) ((rO >>> (x * 17)) &&& 0x1ffff))

/-- **Universal 3-Qubit Cover Refutation:**
    If `checkCoverEntry E4Hex O4Hex w = true`, then NO `k`-term (`k ≤ 3`) 3-qubit stabilizer
    decomposition of `projMinusZi 3 a4 b4 s4 p4 (E4, O4)` exists over ANY `Cyclo8Ring R`! -/
theorem checkCoverEntry_sound {R : Type} [Cyclo8Ring R]
    (E4Hex O4Hex w : Nat) (E4 O4 : Fin 16 → Zi)
    (hE4 : ∀ x : Fin 16, @toVecF 16 E4Hex x = Zi.phi (E4 x))
    (hO4 : ∀ x : Fin 16, @toVecF 16 O4Hex x = Zi.phi (O4 x))
    (hchk : checkCoverEntry E4Hex O4Hex w = true) :
    let a4 := w &&& 0xf
    let b4 := (w >>> 4) &&& 0xf
    let s4 := (w >>> 8) &&& 1
    let p4 := (w >>> 9) &&& 3
    ∃ (hp4 : p4 ≤ 3),
      ((a4 = 0 ∧ b4.testBit p4 = true) ∨ (a4 ≠ 0 ∧ a4.testBit p4 = true)) ∧
      ∀ {k : Nat} (_ : k ≤ 3) (sv : Fin k → Fin 8 → Zi) (c : Fin k → R),
        (∀ j, IsStabilizerState 3 (sv j)) →
        (∀ y : Fin 8,
          sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (sv j y))) =
          Cyclo8Ring.add (Cyclo8Ring.ofZi (projMinusZi 3 a4 b4 s4 p4 hp4 E4 y))
            (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (projMinusZi 3 a4 b4 s4 p4 hp4 O4 y)))) →
        False := by
  dsimp only
  have hp4 : ((w >>> 9) &&& 3) ≤ 3 := by
    have h3 : (3 : Nat) = 2 ^ 2 - 1 := rfl
    rw [h3, and_two_pow_sub_one_eq_mod_c]; have := Nat.mod_lt (w >>> 9) (by decide : 0 < 2 ^ 2); omega
  unfold checkCoverEntry at hchk; dsimp only at hchk
  generalize w &&& 0xf = a4 at hchk ⊢
  generalize (w >>> 4) &&& 0xf = b4 at hchk ⊢
  generalize (w >>> 8) &&& 1 = s4 at hchk ⊢
  generalize (w >>> 9) &&& 3 = p4 at hp4 hchk ⊢
  generalize (w >>> 11) &&& 0x3f = oid at hchk
  generalize (w >>> 17) &&& 7 = pc at hchk
  cases hcond : ((if Nat.beq a4 0 then b4.testBit p4 else a4.testBit p4) && Nat.blt oid 60 && Nat.blt pc 6) with
  | false => rw [hcond] at hchk; simp at hchk
  | true =>
    rw [hcond] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    rw [Bool.and_eq_true, Bool.and_eq_true] at hcond
    have hpiv : (a4 = 0 ∧ b4.testBit p4 = true) ∨ (a4 ≠ 0 ∧ a4.testBit p4 = true) := by
      cases ha : Nat.beq a4 0 with
      | true => rw [ha] at hcond; exact Or.inl ⟨Nat.eq_of_beq_eq_true ha, hcond.1.1⟩
      | false =>
        rw [ha] at hcond; refine Or.inr ⟨(fun he => by rw [he] at ha; cases ha), hcond.1.1⟩
    have hoid : oid < 60 := Nat.le_of_ble_eq_true hcond.1.2
    refine ⟨hp4, hpiv, ?_⟩
    intro k hk sv c hstab hdecomp
    let M := cliff3OfWord w
    let E3 := projMinusZi 3 a4 b4 s4 p4 hp4 E4
    let O3 := projMinusZi 3 a4 b4 s4 p4 hp4 O4
    rcases M.transport_decomp sv c E3 O3 hstab hdecomp with ⟨hstabM, hdecompM⟩
    -- Canonicalize each 3-qubit stabilizer state `M.actZi (sv j)` into `Fin 1080` without `Classical.choice`!
    have hcanon : ∀ (m : Nat) (F : Fin m → Fin 8 → Zi), (∀ j, IsStabilizerState 3 (F j)) →
        ∃ (idx : Fin m → Fin 1080) (ph : Fin m → Nat),
          ∀ j x, F j x = Zi.powI (ph j) * ray3Zi (idx j) x := by
      intro m; induction m with
      | zero => intro _ _; exact ⟨Fin.elim0, Fin.elim0, fun j => Fin.elim0 j⟩
      | succ r ih =>
        intro F hF
        rcases ih (fun j => F ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (fun j => hF _) with ⟨idx, ph, hprev⟩
        rcases stabilizerState_canonical (n := 3) (F ⟨r, Nat.lt_succ_self r⟩) (hF _) with ⟨q, cr, hcr⟩
        refine ⟨fun j => if h : j.val < r then idx ⟨j.val, h⟩ else ⟨canonRay3IdxVal cr, (canonRay3_in_cands3 cr).1⟩,
                fun j => if h : j.val < r then ph ⟨j.val, h⟩ else q.val, ?_⟩
        intro j x
        cases Decidable.em (j.val < r) with
        | inl h => simp only [h, ↓reduceDIte]; exact hprev ⟨j.val, h⟩ x
        | inr h =>
          simp only [h, ↓reduceDIte]
          have hj : j = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
          rw [hj, hcr x, canonRay3_eq_ray3Zi cr x]
    rcases hcanon k (fun j => M.actZi (sv j)) hstabM with ⟨idx, ph, hidx_eq⟩
    let c' : Fin k → R := fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (Zi.powI (ph j)))
    have hdecomp' : ∀ x : Fin 8,
        sumR k (fun j => Cyclo8Ring.mul (c' j) (Cyclo8Ring.ofZi (ray3Zi (idx j) x))) =
        Cyclo8Ring.add (Cyclo8Ring.ofZi (M.actZi E3 x)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (M.actZi O3 x))) := by
      intro x; rw [← hdecompM x]; apply sumR_congr; intro j
      dsimp only [c']; rw [hidx_eq j x, Cyclo8Ring.ofZi_mul, Cyclo8Ring.mul_assoc]
    -- Reduce `k ≤ 3` to exact injective `K = 3` via `Clifford3.no_decomp_of_fixed_K`!
    apply no_decomp_of_fixed_K (K := 3) (nC := 1080) (by decide) ray3Zi
      (fun x => Cyclo8Ring.add (Cyclo8Ring.ofZi (M.actZi E3 x)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (M.actZi O3 x))))
      _ hk idx c' hdecomp'
    intro idx3 c3 hinj3 hdecomp3
    rcases orbCert_ok oid hoid with ⟨cert, hcert⟩
    apply checkHexCert_sound_span2 (N := 8) (nC := 1080)
      (fun j => ray3Zi (idx3 j)) c3 (M.actZi E3) (M.actZi O3)
      (fun j x => ray3Zi_l1 (idx3 j) x) hdecomp3
      (rep3E oid) (rep3O oid) cands3Hex
      ((w >>> 32) &&& 0x1ffff) ((w >>> 49) &&& 0x1ffff) ((w >>> 66) &&& 0x1ffff) ((w >>> 83) &&& 0x1ffff)
      cert (rep3E_lt oid hoid) (rep3O_lt oid hoid)
      (fun x => by
        have hx := forAllLT_spec hchk x.val x.isLt
        rw [Bool.and_eq_true] at hx
        have he := (Nat.eq_of_beq_eq_true hx.1).symm
        change ((rep3E oid >>> (x.val * 17)) &&& 0x1ffff) = _
        rw [he, cliff3F_eq_phi M _ E3 (fun y => proj3F_eq_phi a4 b4 s4 p4 hp4 E4Hex E4 hE4 y) x,
            cliff3F_eq_phi M _ O3 (fun y => proj3F_eq_phi a4 b4 s4 p4 hp4 O4Hex O4 hO4 y) x])
      (fun x => by
        have hx := forAllLT_spec hchk x.val x.isLt
        rw [Bool.and_eq_true] at hx
        have ho := (Nat.eq_of_beq_eq_true hx.2).symm
        change ((rep3O oid >>> (x.val * 17)) &&& 0x1ffff) = _
        rw [ho, cliff3F_eq_phi M _ E3 (fun y => proj3F_eq_phi a4 b4 s4 p4 hp4 E4Hex E4 hE4 y) x,
            cliff3F_eq_phi M _ O3 (fun y => proj3F_eq_phi a4 b4 s4 p4 hp4 O4Hex O4 hO4 y) x])
      (fun j => (idx3 j).val)
      (fun j => (idx3 j).isLt)
      (fun j1 j2 h => hinj3 j1 j2 (Fin.ext h))
      (fun j x => by
        have h136 : (1 <<< (8 * 17)) - 1 = mask136 := rfl
        rw [h136]; exact phi_ray3Zi (idx3 j) x)
      hcert

/-! ### Zero-Struct Tail-Recursive Fast 4-Qubit Pauli Checker (`checkRay4Fast`) & `checkChunkFast` -/

def checkK0Fast (shift a b s : Nat) : Bool :=
  if Nat.beq a 0 then
    Nat.beq (Nat.land (Nat.add (Nat.mul 2 s) (Nat.mul 2 (pop4 (Nat.land b shift)))) 3) 0
  else false

def checkK1Fast (p0 b0 shift lm a b s : Nat) : Bool :=
  let c0 := bitN a p0
  let u := if Nat.beq c0 1 then b0 else 0
  if Nat.beq u a then
    let l0 := Nat.land lm 3
    let r0 := Nat.land (Nat.mul c0 l0) 1
    if Nat.beq (Nat.land (pop4 (Nat.land b b0)) 1) r0 then
      let th := Nat.land (Nat.mul c0 l0) 3
      let tot := Nat.add (Nat.add (Nat.mul 2 s) (Nat.mul 3 (pop4 (Nat.land a b))))
                         (Nat.add (Nat.mul 2 (pop4 (Nat.land b shift))) th)
      Nat.beq (Nat.land tot 3) 0
    else false
  else false

def checkK2Fast (p0 p1 b0 b1 shift lm qm a b s : Nat) : Bool :=
  let c0 := bitN a p0
  let c1 := bitN a p1
  let u0 := if Nat.beq c0 1 then b0 else 0
  let u := if Nat.beq c1 1 then Nat.xor u0 b1 else u0
  if Nat.beq u a then
    let l0 := Nat.land lm 3
    let l1 := Nat.land (Nat.shiftRight lm 2) 3
    let q01 := Nat.land qm 1
    let r0 := Nat.land (Nat.add (Nat.mul c0 l0) (Nat.mul c1 q01)) 1
    if Nat.beq (Nat.land (pop4 (Nat.land b b0)) 1) r0 then
      let r1 := Nat.land (Nat.add (Nat.mul c1 l1) (Nat.mul c0 q01)) 1
      if Nat.beq (Nat.land (pop4 (Nat.land b b1)) 1) r1 then
        let lp := Nat.add (Nat.mul c0 l0) (Nat.mul c1 l1)
        let qp := Nat.mul q01 (Nat.mul c0 c1)
        let th := Nat.land (Nat.add lp (Nat.mul 2 qp)) 3
        let tot := Nat.add (Nat.add (Nat.mul 2 s) (Nat.mul 3 (pop4 (Nat.land a b))))
                           (Nat.add (Nat.mul 2 (pop4 (Nat.land b shift))) th)
        Nat.beq (Nat.land tot 3) 0
      else false
    else false
  else false

def checkK3Fast (p0 p1 p2 b0 b1 b2 shift lm qm a b s : Nat) : Bool :=
  let c0 := bitN a p0
  let c1 := bitN a p1
  let c2 := bitN a p2
  let u0 := if Nat.beq c0 1 then b0 else 0
  let u1 := if Nat.beq c1 1 then Nat.xor u0 b1 else u0
  let u := if Nat.beq c2 1 then Nat.xor u1 b2 else u1
  if Nat.beq u a then
    let l0 := Nat.land lm 3
    let l1 := Nat.land (Nat.shiftRight lm 2) 3
    let l2 := Nat.land (Nat.shiftRight lm 4) 3
    let q01 := Nat.land qm 1
    let q02 := Nat.land (Nat.shiftRight qm 1) 1
    let q12 := Nat.land (Nat.shiftRight qm 2) 1
    let r0 := Nat.land (Nat.add (Nat.mul c0 l0) (Nat.add (Nat.mul c1 q01) (Nat.mul c2 q02))) 1
    if Nat.beq (Nat.land (pop4 (Nat.land b b0)) 1) r0 then
      let r1 := Nat.land (Nat.add (Nat.mul c1 l1) (Nat.add (Nat.mul c0 q01) (Nat.mul c2 q12))) 1
      if Nat.beq (Nat.land (pop4 (Nat.land b b1)) 1) r1 then
        let r2 := Nat.land (Nat.add (Nat.mul c2 l2) (Nat.add (Nat.mul c0 q02) (Nat.mul c1 q12))) 1
        if Nat.beq (Nat.land (pop4 (Nat.land b b2)) 1) r2 then
          let lp := Nat.add (Nat.add (Nat.mul c0 l0) (Nat.mul c1 l1)) (Nat.mul c2 l2)
          let qp := Nat.add (Nat.add (Nat.mul q01 (Nat.mul c0 c1)) (Nat.mul q02 (Nat.mul c0 c2)))
                            (Nat.mul q12 (Nat.mul c1 c2))
          let th := Nat.land (Nat.add lp (Nat.mul 2 qp)) 3
          let tot := Nat.add (Nat.add (Nat.mul 2 s) (Nat.mul 3 (pop4 (Nat.land a b))))
                             (Nat.add (Nat.mul 2 (pop4 (Nat.land b shift))) th)
          Nat.beq (Nat.land tot 3) 0
        else false
      else false
    else false
  else false

def checkK4Fast (lm qm a b s : Nat) : Bool :=
  let c0 := Nat.land a 1
  let c1 := Nat.land (Nat.shiftRight a 1) 1
  let c2 := Nat.land (Nat.shiftRight a 2) 1
  let c3 := Nat.land (Nat.shiftRight a 3) 1
  let l0 := Nat.land lm 3
  let l1 := Nat.land (Nat.shiftRight lm 2) 3
  let l2 := Nat.land (Nat.shiftRight lm 4) 3
  let l3 := Nat.land (Nat.shiftRight lm 6) 3
  let q01 := Nat.land qm 1
  let q02 := Nat.land (Nat.shiftRight qm 1) 1
  let q03 := Nat.land (Nat.shiftRight qm 2) 1
  let q12 := Nat.land (Nat.shiftRight qm 3) 1
  let q13 := Nat.land (Nat.shiftRight qm 4) 1
  let q23 := Nat.land (Nat.shiftRight qm 5) 1
  let r0 := Nat.land (Nat.add (Nat.mul c0 l0) (Nat.add (Nat.add (Nat.mul c1 q01) (Nat.mul c2 q02)) (Nat.mul c3 q03))) 1
  if Nat.beq (Nat.land b 1) r0 then
    let r1 := Nat.land (Nat.add (Nat.mul c1 l1) (Nat.add (Nat.add (Nat.mul c0 q01) (Nat.mul c2 q12)) (Nat.mul c3 q13))) 1
    if Nat.beq (Nat.land (Nat.shiftRight b 1) 1) r1 then
      let r2 := Nat.land (Nat.add (Nat.mul c2 l2) (Nat.add (Nat.add (Nat.mul c0 q02) (Nat.mul c1 q12)) (Nat.mul c3 q23))) 1
      if Nat.beq (Nat.land (Nat.shiftRight b 2) 1) r2 then
        let r3 := Nat.land (Nat.add (Nat.mul c3 l3) (Nat.add (Nat.add (Nat.mul c0 q03) (Nat.mul c1 q13)) (Nat.mul c2 q23))) 1
        if Nat.beq (Nat.land (Nat.shiftRight b 3) 1) r3 then
          let lp := Nat.add (Nat.add (Nat.mul c0 l0) (Nat.mul c1 l1)) (Nat.add (Nat.mul c2 l2) (Nat.mul c3 l3))
          let qp := Nat.add (Nat.add (Nat.add (Nat.mul q01 (Nat.mul c0 c1)) (Nat.mul q02 (Nat.mul c0 c2)))
                                     (Nat.add (Nat.mul q03 (Nat.mul c0 c3)) (Nat.mul q12 (Nat.mul c1 c2))))
                            (Nat.add (Nat.mul q13 (Nat.mul c1 c3)) (Nat.mul q23 (Nat.mul c2 c3)))
          let th := Nat.land (Nat.add lp (Nat.mul 2 qp)) 3
          let tot := Nat.add (Nat.add (Nat.mul 2 s) (Nat.mul 3 (pop4 (Nat.land a b)))) th
          Nat.beq (Nat.land tot 3) 0
        else false
      else false
    else false
  else false

def checkRay4Fast (idx a b s : Nat) : Bool :=
  if Nat.blt idx 16 then
    checkK0Fast idx a b s
  else if Nat.blt idx 496 then
    let d := Nat.sub idx 16
    let b0 := Nat.add (Nat.shiftRight d 5) 1
    let p0 := msb4 b0
    let sr := Nat.land (Nat.shiftRight d 2) 7
    let l0 := Nat.land d 3
    checkK1Fast p0 b0 (insBit0N p0 sr) l0 a b s
  else if Nat.blt idx 4976 then
    let d := Nat.sub idx 496
    let bi := Nat.shiftRight d 7
    let w := Nat.land (Nat.shiftRight bases4K2Hex (Nat.mul bi 12)) 0xfff
    let p0 := Nat.land w 3; let p1 := Nat.land (Nat.shiftRight w 2) 3
    let b0 := Nat.land (Nat.shiftRight w 4) 0xf; let b1 := Nat.land (Nat.shiftRight w 8) 0xf
    let sr := Nat.land (Nat.shiftRight d 5) 3
    let lm := Nat.land (Nat.shiftRight d 1) 0xf; let q := Nat.land d 1
    checkK2Fast p0 p1 b0 b1 (insBit0N p1 (insBit0N p0 sr)) lm q a b s
  else if Nat.blt idx 20336 then
    let d := Nat.sub idx 4976
    let bi := Nat.shiftRight d 10
    let w := Nat.land (Nat.shiftRight bases4K3Hex (Nat.mul bi 20)) 0xfffff
    let p0 := Nat.land w 3; let p1 := Nat.land (Nat.shiftRight w 2) 3; let p2 := Nat.land (Nat.shiftRight w 4) 3
    let b0 := Nat.land (Nat.shiftRight w 6) 0xf; let b1 := Nat.land (Nat.shiftRight w 10) 0xf; let b2 := Nat.land (Nat.shiftRight w 14) 0xf
    let f := Nat.land (Nat.shiftRight w 18) 3
    let sb := Nat.land (Nat.shiftRight d 9) 1
    let lm := Nat.land (Nat.shiftRight d 3) 0x3f; let qm := Nat.land d 7
    checkK3Fast p0 p1 p2 b0 b1 b2 (Nat.shiftLeft sb f) lm qm a b s
  else
    let d := Nat.sub idx 20336
    checkK4Fast (Nat.shiftRight d 6) (Nat.land d 0x3f) a b s

private theorem bit1_if (v : Nat) : (if Nat.beq (Nat.land v 1) 1 then 1 else 0) = Nat.land v 1 := by
  have h : Nat.land v 1 < 2 := by
    have hm : (1 : Nat) = 2 ^ 1 - 1 := rfl
    change v &&& 1 < 2; rw [hm, and_two_pow_sub_one_eq_mod_c]; exact Nat.mod_lt _ (by decide)
  have hc : Nat.land v 1 = 0 ∨ Nat.land v 1 = 1 := by omega
  rcases hc with hz | ho
  · rw [hz]; decide
  · rw [ho]; decide

private theorem k4_u_eq_a : ∀ a : Fin 16,
    (let u0 := Nat.land a.val 1
     let u1 := if Nat.beq (Nat.land (Nat.shiftRight a.val 1) 1) 1 then Nat.xor u0 2 else u0
     let u2 := if Nat.beq (Nat.land (Nat.shiftRight a.val 2) 1) 1 then Nat.xor u1 4 else u1
     if Nat.beq (Nat.land (Nat.shiftRight a.val 3) 1) 1 then Nat.xor u2 8 else u2) = a.val := by decide

private theorem k4_pop_b : ∀ b : Fin 16,
    Nat.land (pop4 (Nat.land b.val 1)) 1 = Nat.land b.val 1 ∧
    Nat.land (pop4 (Nat.land b.val 2)) 1 = Nat.land (Nat.shiftRight b.val 1) 1 ∧
    Nat.land (pop4 (Nat.land b.val 4)) 1 = Nat.land (Nat.shiftRight b.val 2) 1 ∧
    Nat.land (pop4 (Nat.land b.val 8)) 1 = Nat.land (Nat.shiftRight b.val 3) 1 := by decide

private theorem checkK2Fast_sound (p0 p1 b0 b1 shift lm qm a b s : Nat)
    (h : checkK2Fast p0 p1 b0 b1 shift lm qm a b s = true) :
    checkPauli4Desc { k := 2, p0 := p0, p1 := p1, p2 := 0, p3 := 0,
                      b0 := b0, b1 := b1, b2 := 0, b3 := 0, shift := shift, lm := lm, qm := qm } a b s = true := by
  have hadd0 : ∀ x : Nat, Nat.add x 0 = x := Nat.add_zero
  have h0add : ∀ x : Nat, Nat.add 0 x = x := Nat.zero_add
  have hmul0 : ∀ x : Nat, Nat.mul x 0 = 0 := Nat.mul_zero
  have h0mul : ∀ x : Nat, Nat.mul 0 x = 0 := Nat.zero_mul
  have hshr0 : ∀ z : Nat, Nat.shiftRight z 0 = z := fun z => @Nat.shiftRight_zero z
  have hif : ∀ (p q : Bool), (if p = true then q else false) = true → p = true ∧ q = true := by
    intro p q hpq; cases p <;> simp at hpq ⊢; exact hpq
  unfold checkK2Fast at h
  unfold checkPauli4Desc desc4Quad desc4Lin
  simp only [show Nat.blt 0 2 = true from rfl, show Nat.blt 1 2 = true from rfl,
             show Nat.blt 2 2 = false from rfl, show Nat.blt 3 2 = false from rfl,
             show Nat.blt 0 1 = true from rfl, show Nat.blt 0 3 = true from rfl,
             show Nat.blt 1 3 = true from rfl, show Nat.blt 2 3 = true from rfl,
             show Nat.beq 0 1 = false from rfl,
             show Nat.mul 0 2 = 0 from rfl, show Nat.mul 1 2 = 2 from rfl,
             hshr0, bitN, bit1_if, Bool.false_eq_true, Bool.and_true, ↓reduceIte,
             hadd0, h0add, hmul0, h0mul] at h ⊢
  rcases hif _ _ h with ⟨hu, h⟩
  rcases hif _ _ h with ⟨hr0, h⟩
  rcases hif _ _ h with ⟨hr1, hres⟩
  cases hc0 : ((a.shiftRight p0).land 1).beq 1 <;> cases hc1 : ((a.shiftRight p1).land 1).beq 1 <;>
    simp only [hc0, hc1, Bool.false_eq_true, ↓reduceIte] at hu ⊢ <;>
    simp only [hu, hr0, hr1, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
    exact hres

private theorem checkK3Fast_sound (p0 p1 p2 b0 b1 b2 shift lm qm a b s : Nat)
    (h : checkK3Fast p0 p1 p2 b0 b1 b2 shift lm qm a b s = true) :
    checkPauli4Desc { k := 3, p0 := p0, p1 := p1, p2 := p2, p3 := 0,
                      b0 := b0, b1 := b1, b2 := b2, b3 := 0, shift := shift, lm := lm, qm := qm } a b s = true := by
  have hadd0 : ∀ x : Nat, Nat.add x 0 = x := Nat.add_zero
  have h0add : ∀ x : Nat, Nat.add 0 x = x := Nat.zero_add
  have hmul0 : ∀ x : Nat, Nat.mul x 0 = 0 := Nat.mul_zero
  have h0mul : ∀ x : Nat, Nat.mul 0 x = 0 := Nat.zero_mul
  have hshr0 : ∀ z : Nat, Nat.shiftRight z 0 = z := fun z => @Nat.shiftRight_zero z
  have hif : ∀ (p q : Bool), (if p = true then q else false) = true → p = true ∧ q = true := by
    intro p q hpq; cases p <;> simp at hpq ⊢; exact hpq
  unfold checkK3Fast at h
  unfold checkPauli4Desc desc4Quad desc4Lin
  simp only [show Nat.blt 0 3 = true from rfl, show Nat.blt 1 3 = true from rfl,
             show Nat.blt 2 3 = true from rfl, show Nat.blt 3 3 = false from rfl,
             show Nat.blt 0 1 = true from rfl, show Nat.blt 0 2 = true from rfl,
             show Nat.blt 1 2 = true from rfl, show Nat.beq 0 1 = false from rfl,
             show Nat.mul 0 2 = 0 from rfl, show Nat.mul 1 2 = 2 from rfl,
             show Nat.mul 2 2 = 4 from rfl,
             hshr0, bitN, bit1_if, Bool.false_eq_true, Bool.and_true, ↓reduceIte,
             hadd0, h0add, hmul0, h0mul] at h ⊢
  rcases hif _ _ h with ⟨hu, h⟩
  rcases hif _ _ h with ⟨hr0, h⟩
  rcases hif _ _ h with ⟨hr1, h⟩
  rcases hif _ _ h with ⟨hr2, hres⟩
  cases hc0 : ((a.shiftRight p0).land 1).beq 1 <;>
    cases hc1 : ((a.shiftRight p1).land 1).beq 1 <;>
    cases hc2 : ((a.shiftRight p2).land 1).beq 1 <;>
    simp only [hc0, hc1, hc2, Bool.false_eq_true, ↓reduceIte] at hu ⊢ <;>
    simp only [hu, hr0, hr1, hr2, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
    exact hres

private theorem checkRay4Fast_sound (idx a b s : Nat) (ha : a < 16) (hb : b < 16)
    (h : checkRay4Fast idx a b s = true) :
    checkPauli4Desc (idxToRay4Desc idx) a b s = true := by
  have hadd0 : ∀ x : Nat, Nat.add x 0 = x := Nat.add_zero
  have h0add : ∀ x : Nat, Nat.add 0 x = x := Nat.zero_add
  have hmul0 : ∀ x : Nat, Nat.mul x 0 = 0 := Nat.mul_zero
  have h0mul : ∀ x : Nat, Nat.mul 0 x = 0 := Nat.zero_mul
  have hshr0 : ∀ z : Nat, Nat.shiftRight z 0 = z := fun z => @Nat.shiftRight_zero z
  have hif : ∀ (p q : Bool), (if p = true then q else false) = true → p = true ∧ q = true := by
    intro p q hpq; cases p <;> simp at hpq ⊢; exact hpq
  unfold checkRay4Fast at h
  unfold idxToRay4Desc
  cases h0 : Nat.blt idx 16 with
  | true =>
    rw [h0] at h; simp only [↓reduceIte] at h ⊢
    unfold checkK0Fast at h
    rcases hif _ _ h with ⟨ha0, hres⟩
    have ha_eq : a = 0 := Nat.eq_of_beq_eq_true ha0
    subst ha_eq
    unfold checkPauli4Desc desc4Quad desc4Lin
    simp only [show Nat.blt 0 0 = false from rfl, show Nat.blt 1 0 = false from rfl,
               show Nat.blt 2 0 = false from rfl, show Nat.blt 3 0 = false from rfl,
               show Nat.beq 0 1 = false from rfl, show Nat.beq 0 0 = true from rfl,
               show Nat.land 0 b = 0 from Nat.zero_and b, show pop4 0 = 0 from rfl,
               Bool.false_eq_true, Bool.not_true, Bool.and_true, ↓reduceIte,
               hadd0, h0add, hmul0, h0mul, show Nat.land 0 3 = 0 from rfl]
    exact hres
  | false =>
    rw [h0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases h1 : Nat.blt idx 496 with
    | true =>
      rw [h1] at h; simp only [↓reduceIte] at h ⊢
      unfold checkK1Fast at h
      unfold checkPauli4Desc desc4Quad desc4Lin
      simp only [show Nat.blt 0 1 = true from rfl, show Nat.blt 1 1 = false from rfl,
                 show Nat.blt 2 1 = false from rfl, show Nat.blt 3 1 = false from rfl,
                 show Nat.beq 0 1 = false from rfl,
                 show Nat.mul 0 2 = 0 from rfl, hshr0,
                 Bool.false_eq_true, ↓reduceIte, hadd0, h0add, hmul0, h0mul] at h ⊢
      rcases hif _ _ h with ⟨hu, h⟩
      rcases hif _ _ h with ⟨hr0, hres⟩
      simp only [hu, hr0, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hres
    | false =>
      rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases h2 : Nat.blt idx 4976 with
      | true =>
        rw [h2] at h; simp only [↓reduceIte] at h ⊢
        exact checkK2Fast_sound _ _ _ _ _ _ _ _ _ _ h
      | false =>
        rw [h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases h3 : Nat.blt idx 20336 with
        | true =>
          rw [h3] at h; simp only [↓reduceIte] at h ⊢
          exact checkK3Fast_sound _ _ _ _ _ _ _ _ _ _ _ _ h
        | false =>
          rw [h3] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          unfold checkK4Fast at h
          unfold checkPauli4Desc desc4Quad desc4Lin
          have hu4 := k4_u_eq_a ⟨a, ha⟩
          have hb4 := k4_pop_b ⟨b, hb⟩
          have hu4b : Nat.beq
              (if Nat.beq (Nat.land (Nat.shiftRight a 3) 1) 1 then
                Nat.xor (if Nat.beq (Nat.land (Nat.shiftRight a 2) 1) 1 then
                  Nat.xor (if Nat.beq (Nat.land (Nat.shiftRight a 1) 1) 1 then
                    Nat.xor (Nat.land a 1) 2
                    else Nat.land a 1) 4
                  else (if Nat.beq (Nat.land (Nat.shiftRight a 1) 1) 1 then
                    Nat.xor (Nat.land a 1) 2
                    else Nat.land a 1)) 8
                else (if Nat.beq (Nat.land (Nat.shiftRight a 2) 1) 1 then
                  Nat.xor (if Nat.beq (Nat.land (Nat.shiftRight a 1) 1) 1 then
                    Nat.xor (Nat.land a 1) 2
                    else Nat.land a 1) 4
                  else (if Nat.beq (Nat.land (Nat.shiftRight a 1) 1) 1 then
                    Nat.xor (Nat.land a 1) 2
                    else Nat.land a 1))) a = true := by
            dsimp only at hu4; rw [hu4]; exact Nat.beq_refl a
          simp only [show Nat.blt 0 4 = true from rfl, show Nat.blt 1 4 = true from rfl,
                     show Nat.blt 2 4 = true from rfl, show Nat.blt 3 4 = true from rfl,
                     show Nat.blt 0 1 = true from rfl, show Nat.blt 0 2 = true from rfl,
                     show Nat.blt 0 3 = true from rfl, show Nat.blt 1 2 = true from rfl,
                     show Nat.blt 1 3 = true from rfl, show Nat.blt 2 3 = true from rfl,
                     show Nat.mul 0 2 = 0 from rfl, show Nat.mul 1 2 = 2 from rfl,
                     show Nat.mul 2 2 = 4 from rfl, show Nat.mul 3 2 = 6 from rfl,
                     show Nat.land b 0 = 0 from Nat.and_zero b, show pop4 0 = 0 from rfl,
                     hu4b, hb4.1, hb4.2.1, hb4.2.2.1, hb4.2.2.2,
                     bitN, hshr0, bit1_if, Bool.false_eq_true, Bool.not_true, Bool.and_true, ↓reduceIte,
                     hadd0, h0add, hmul0, h0mul] at h ⊢
          rcases hif _ _ h with ⟨hr0, h⟩
          rcases hif _ _ h with ⟨hr1, h⟩
          rcases hif _ _ h with ⟨hr2, h⟩
          rcases hif _ _ h with ⟨hr3, hres⟩
          simp only [hr0, hr1, hr2, hr3, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact hres

def checkDescMatchesSurv (d : Ray4Desc) (targetHex : Nat) : Bool :=
  forAllLT 16 (fun x =>
    Nat.beq (Nat.land (Nat.shiftRight targetHex (Nat.mul x 17)) 0x1ffff) (codeToF (desc4ToCanon d x)))

def checkChunkFast (coverP9 survHex : Nat) (nCov nSurv : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, idx, wCur =>
    let w := Nat.land wCur 0xff
    let ok :=
      if Nat.blt w nCov then
        let p9 := Nat.land (Nat.shiftRight coverP9 (Nat.mul w 9)) 0x1ff
        checkRay4Fast idx (Nat.land p9 0xf) (Nat.land (Nat.shiftRight p9 4) 0xf) (Nat.land (Nat.shiftRight p9 8) 1)
      else
        let si := Nat.sub w nCov
        if Nat.blt si nSurv then
          checkDescMatchesSurv (idxToRay4Desc idx) (sliceAt survHex 272 mask272 si)
        else false
    if ok then checkChunkFast coverP9 survHex nCov nSurv k (Nat.add idx 1) (Nat.shiftRight wCur 8)
    else false

theorem checkChunkFast_sound (coverP9 survHex nCov nSurv : Nat) :
    ∀ (cnt start wCur : Nat),
      checkChunkFast coverP9 survHex nCov nSurv cnt start wCur = true →
      ∀ (off : Nat), off < cnt →
        let idx := start + off
        let w := (wCur >>> (off * 8)) &&& 0xff
        (w < nCov ∧
          let p9 := Nat.land (Nat.shiftRight coverP9 (Nat.mul w 9)) 0x1ff
          checkRay4Fast idx (Nat.land p9 0xf) (Nat.land (Nat.shiftRight p9 4) 0xf) (Nat.land (Nat.shiftRight p9 8) 1) = true) ∨
        (nCov ≤ w ∧ w - nCov < nSurv ∧
          checkDescMatchesSurv (idxToRay4Desc idx) (sliceAt survHex 272 mask272 (w - nCov)) = true) := by
  intro cnt
  induction cnt with
  | zero => intro _ _ _ _ hoff; omega
  | succ m ih =>
    intro start wCur hchk off hoff
    unfold checkChunkFast at hchk
    dsimp only at hchk
    have hsplit : ∀ (b c : Bool), (if b = true then c else false) = true → b = true ∧ c = true := by
      intro b c hbc; cases b <;> simp at hbc ⊢; exact hbc
    rcases hsplit _ _ hchk with ⟨hhead, htail⟩
    cases off with
    | zero =>
      dsimp only
      have h0 : start + 0 = start := Nat.add_zero start
      have hs0 : (wCur >>> (0 * 8)) &&& 0xff = Nat.land wCur 0xff := rfl
      rw [h0, hs0]
      cases hlt : Nat.blt (Nat.land wCur 0xff) nCov with
      | true =>
        rw [hlt] at hhead; simp only [↓reduceIte] at hhead
        exact Or.inl ⟨Nat.le_of_ble_eq_true hlt, hhead⟩
      | false =>
        rw [hlt] at hhead; simp only [Bool.false_eq_true, ↓reduceIte] at hhead
        have hge : nCov ≤ Nat.land wCur 0xff := by
          cases Decidable.em (Nat.land wCur 0xff < nCov) with
          | inl h =>
            have h1 := Nat.ble_eq_true_of_le (show Nat.land wCur 0xff + 1 ≤ nCov by omega)
            change Nat.ble (Nat.land wCur 0xff + 1) nCov = false at hlt
            rw [h1] at hlt; cases hlt
          | inr h => omega
        rcases hsplit _ _ hhead with ⟨hlt2, hmatch⟩
        exact Or.inr ⟨hge, Nat.le_of_ble_eq_true hlt2, hmatch⟩
    | succ off' =>
      have hrec := ih (Nat.add start 1) (Nat.shiftRight wCur 8) htail off' (by omega)
      have hidx : Nat.add start 1 + off' = start + (off' + 1) := by change start + 1 + off' = _; omega
      have hsh : ((Nat.shiftRight wCur 8) >>> (off' * 8)) &&& 0xff = (wCur >>> ((off' + 1) * 8)) &&& 0xff := by
        change ((wCur >>> 8) >>> (off' * 8)) &&& 0xff = _
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            Nat.div_div_eq_div_mul, ← Nat.pow_add]
        congr 3; omega
      dsimp only at hrec ⊢
      rw [hidx, hsh] at hrec
      exact hrec

/-! ### Surviving 4-Qubit Ray Decoder & Master Type-Refutation Theorem -/

def survRayZi (survHex : Nat) (si : Nat) (x : Fin 16) : Zi :=
  decodeF (@toVecF 16 (sliceAt survHex 272 mask272 si) x)

theorem survRayZi_l1 (survHex si : Nat) (x : Fin 16) : Zi.l1 (survRayZi survHex si x) ≤ 1 :=
  decodeF_l1 _

def packBasis3_16 (v0 v1 v2 : Nat) : Nat :=
  v0 + (v1 <<< 272) + (v2 <<< 544)

private theorem sliceAt_272_0 (v0 v1 v2 : Nat) (h0 : v0 < 2 ^ 272) :
    sliceAt (packBasis3_16 v0 v1 v2) 272 mask272 0 = v0 := by
  unfold packBasis3_16 sliceAt mask272
  rw [Nat.zero_mul, Nat.shiftRight_zero, Nat.shiftLeft_eq 1 272, Nat.one_mul,
      and_two_pow_sub_one_eq_mod_c, Nat.shiftLeft_eq v1 272, Nat.shiftLeft_eq v2 544]
  have h544 : (2 : Nat) ^ 544 = 2 ^ 272 * 2 ^ 272 := by rw [← Nat.pow_add]
  rw [h544, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.add_mul,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0]

private theorem sliceAt_272_1 (v0 v1 v2 : Nat) (h0 : v0 < 2 ^ 272) (h1 : v1 < 2 ^ 272) :
    sliceAt (packBasis3_16 v0 v1 v2) 272 mask272 1 = v1 := by
  unfold packBasis3_16 sliceAt mask272
  rw [Nat.one_mul, Nat.shiftLeft_eq 1 272, Nat.one_mul, and_two_pow_sub_one_eq_mod_c,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq v1 272, Nat.shiftLeft_eq v2 544]
  have h544 : (2 : Nat) ^ 544 = 2 ^ 272 * 2 ^ 272 := by rw [← Nat.pow_add]
  rw [h544, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.add_mul,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos 272), Nat.div_eq_of_lt h0, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]

private theorem sliceAt_272_2 (v0 v1 v2 : Nat) (h0 : v0 < 2 ^ 272) (h1 : v1 < 2 ^ 272) (h2 : v2 < 2 ^ 272) :
    sliceAt (packBasis3_16 v0 v1 v2) 272 mask272 2 = v2 := by
  unfold packBasis3_16 sliceAt mask272
  rw [show 2 * 272 = 544 from rfl, Nat.shiftLeft_eq 1 272, Nat.one_mul, and_two_pow_sub_one_eq_mod_c,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq v1 272, Nat.shiftLeft_eq v2 544]
  have hlt : v0 + v1 * 2 ^ 272 < 2 ^ 544 := by
    have h544 : (2 : Nat) ^ 544 = 2 ^ 272 * 2 ^ 272 := by rw [← Nat.pow_add]
    have hmul : (v1 + 1) * 2 ^ 272 ≤ 2 ^ 272 * 2 ^ 272 := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos 544), Nat.div_eq_of_lt hlt, Nat.zero_add,
      Nat.mod_eq_of_lt h2]

private theorem slice272_lt (hex si : Nat) : sliceAt hex 272 mask272 si < 2 ^ 272 := by
  unfold sliceAt mask272
  have h : (1 <<< 272) - 1 = 2 ^ 272 - 1 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [h, and_two_pow_sub_one_eq_mod_c]
  exact Nat.mod_lt _ (Nat.two_pow_pos 272)

private theorem e4_o4_nonzero_refutes_k0 {R : Type} [Cyclo8Ring R]
    (E4 O4 : Fin 16 → Zi) (x0 : Fin 16)
    (hnz : Zi.phi (E4 x0) ≠ 0 ∨ Zi.phi (O4 x0) ≠ 0)
    (h0 : ∀ x : Fin 16,
      (Cyclo8Ring.zero : R) = Cyclo8Ring.add (Cyclo8Ring.ofZi (E4 x)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (O4 x)))) :
    False := by
  let w : Fin 16 → Nat := fun x => if x = x0 then 1 else 0
  have hd := dual_orthogonal_of_decomp (R := R) (N := 16) (k := 0) (by decide) Fin.elim0 Fin.elim0 E4 O4
    (fun j => Fin.elim0 j) (fun x => h0 x) w (fun j => Fin.elim0 j)
  have hdot : ∀ f : Fin 16 → Nat, (∀ x, f x < P) → dotF 16 w f = f x0 := by
    intro f hf
    -- Sum of `w x * f x` picks out `x0`!
    have hgo : ∀ (m : Nat) (hm : m ≤ 16),
        sumF m (fun x => (w ⟨x.val, by omega⟩ * f ⟨x.val, by omega⟩) % P) =
        if x0.val < m then f x0 else 0 := by
      intro m; induction m with
      | zero => intro _; simp [sumF]
      | succ r ih =>
        intro hm
        change (sumF r (fun x => (w ⟨x.val, by omega⟩ * f ⟨x.val, by omega⟩) % P) +
               (w ⟨r, by omega⟩ * f ⟨r, by omega⟩) % P) % P = _
        rw [ih (by omega)]
        cases Decidable.em (x0.val < r) with
        | inl hlt =>
          have hne : (⟨r, by omega⟩ : Fin 16) ≠ x0 := fun he => by have := congrArg Fin.val he; dsimp at this; omega
          have hlt2 : x0.val < r + 1 := by omega
          simp only [hlt, hlt2, ↓reduceIte, w, hne, Nat.zero_mul, Nat.zero_mod, Nat.add_zero]
          exact Nat.mod_eq_of_lt (hf x0)
        | inr hge =>
          cases Decidable.em (x0.val = r) with
          | inl heq =>
            have hfin : (⟨r, by omega⟩ : Fin 16) = x0 := Fin.ext heq.symm
            have hlt2 : x0.val < r + 1 := by omega
            simp only [hge, hlt2, ↓reduceIte, w, hfin, Nat.one_mul, Nat.zero_add, Nat.mod_mod]
            exact Nat.mod_eq_of_lt (hf x0)
          | inr hne' =>
            have hne : (⟨r, by omega⟩ : Fin 16) ≠ x0 := fun he => by have := congrArg Fin.val he; dsimp at this; omega
            have hge2 : ¬(x0.val < r + 1) := by omega
            simp only [hge, hge2, ↓reduceIte, w, hne, Nat.zero_mul, Nat.zero_mod, Nat.add_zero]
    have h16 := hgo 16 (Nat.le_refl 16)
    simp only [x0.isLt, ↓reduceIte] at h16
    exact h16
  have hphi_lt : ∀ z : Zi, Zi.phi z < P := fun z => by
    unfold Zi.phi P Zi.P; have := Int.emod_lt_of_pos (z.re + 256 * z.im) (by decide : (0 : Int) < 65537)
    have := Int.emod_nonneg (z.re + 256 * z.im) (by decide : (65537 : Int) ≠ 0); omega
  rcases hd with ⟨hE, hO⟩
  rw [hdot _ (fun x => hphi_lt (E4 x))] at hE
  rw [hdot _ (fun x => hphi_lt (O4 x))] at hO
  rcases hnz with h1 | h2
  · exact h1 hE
  · exact h2 hO

/-- **Master 4-Qubit Type Refutation Theorem (Zero `Classical.choice`):**
    Proves that NO `k`-term (`k ≤ 4`) 4-qubit stabilizer decomposition of `(E4, O4)` exists
    over ANY `Cyclo8Ring R`, handling BOTH `nSurv = 0` (`t ∈ {2, 3}`) and `nSurv ≥ 4`! -/
theorem no_4q_decomp_of_type_data {R : Type} [Cyclo8Ring R]
    (E4 O4 : Fin 16 → Zi) (E4Hex O4Hex coverHex coverP9 survHex : Nat) (nCov nSurv : Nat)
    (chunks : Fin 36 → Nat)
    (hE4_lt : E4Hex < 2 ^ 272) (hO4_lt : O4Hex < 2 ^ 272)
    (hE4 : ∀ x : Fin 16, @toVecF 16 E4Hex x = Zi.phi (E4 x))
    (hO4 : ∀ x : Fin 16, @toVecF 16 O4Hex x = Zi.phi (O4 x))
    (x0 : Fin 16) (hnz : Zi.phi (E4 x0) ≠ 0 ∨ Zi.phi (O4 x0) ≠ 0)
    (hcover : forAllLT nCov (fun ci => checkCoverEntry E4Hex O4Hex (sliceAt coverHex 100 mask100 ci)) = true)
    (hcoverP9 : forAllLT nCov (fun ci =>
      Nat.beq (Nat.land (Nat.shiftRight coverP9 (Nat.mul ci 9)) 0x1ff)
              (Nat.land (sliceAt coverHex 100 mask100 ci) 0x1ff)) = true)
    (hsurvUnit : forAllLT nSurv (fun si =>
      forAllLT 16 (fun x =>
        isUnitOrZeroF (Nat.land (Nat.shiftRight survHex (Nat.add (Nat.mul si 272) (Nat.mul x 17))) 0x1ffff))) = true)
    (hchunks : ∀ c : Fin 36, checkChunkFast coverP9 survHex nCov nSurv 1020 (c.val * 1020) (chunks c) = true)
    (hcerts4 : ∀ si : Fin nSurv, ∃ cert : HexCert,
      checkHexCert 16 3 nSurv (packBasis3_16 E4Hex O4Hex (sliceAt survHex 272 mask272 si.val)) E4Hex O4Hex survHex cert = true)
    (hnsurv_ok : nSurv = 0 ∨ 4 ≤ nSurv) :
    ∀ {k : Nat} (_ : k ≤ 4) (sv : Fin k → Fin 16 → Zi) (c : Fin k → R),
      (∀ j, IsStabilizerState 4 (sv j)) →
      (∀ x : Fin 16,
        sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (sv j x))) =
        Cyclo8Ring.add (Cyclo8Ring.ofZi (E4 x)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (O4 x)))) →
      False := by
  intro k hk sv c hstab hdecomp
  cases k with
  | zero => exact e4_o4_nonzero_refutes_k0 E4 O4 x0 hnz hdecomp
  | succ m =>
    -- Every ray `sv j` is canonicalized to `cr : CanonRay 4` and classified via `checkChunkFast_sound`!
    have hclassify : ∀ j : Fin (m + 1),
        ∃ (si : Fin nSurv) (q : Nat), ∀ x : Fin 16, sv j x = Zi.powI q * survRayZi survHex si.val x := by
      intro j
      rcases stabilizerState_canonical (n := 4) (sv j) (hstab j) with ⟨q, cr, hcr⟩
      rcases canonRay4_idx_spec cr with ⟨hidx_lt, hdesc_eq⟩
      let idx := canonRay4IdxVal cr
      have hc_lt : idx / 1020 < 36 := by omega
      have hoff_lt : idx % 1020 < 1020 := Nat.mod_lt _ (by decide)
      have hcs := checkChunkFast_sound coverP9 survHex nCov nSurv 1020 ((idx / 1020) * 1020) (chunks ⟨idx / 1020, hc_lt⟩)
        (hchunks ⟨idx / 1020, hc_lt⟩) (idx % 1020) hoff_lt
      have hidx_rec : (idx / 1020) * 1020 + idx % 1020 = idx := by omega
      dsimp only at hcs; rw [hidx_rec] at hcs
      rcases hcs with ⟨hw_lt, hfast⟩ | ⟨_, hsi_lt, hmatch⟩
      · -- Killed by cover Pauli `w < nCov` → drop `sv j` and contradict `checkCoverEntry_sound`!
        exfalso
        let w := (chunks ⟨idx / 1020, hc_lt⟩ >>> (idx % 1020 * 8)) &&& 0xff
        let cw := sliceAt coverHex 100 mask100 w
        have hcov_w := forAllLT_spec hcover w hw_lt
        have hp9_eq : Nat.land (Nat.shiftRight coverP9 (Nat.mul w 9)) 0x1ff = Nat.land cw 0x1ff :=
          Nat.eq_of_beq_eq_true (forAllLT_spec hcoverP9 w hw_lt)
        have ha4_eq : Nat.land (Nat.land (Nat.shiftRight coverP9 (Nat.mul w 9)) 0x1ff) 0xf = (cw &&& 0xf) := by
          rw [hp9_eq]; change (cw &&& 0x1ff) &&& 0xf = cw &&& 0xf
          rw [Nat.and_assoc]; rfl
        have hb4_eq : Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight coverP9 (Nat.mul w 9)) 0x1ff) 4) 0xf = ((cw >>> 4) &&& 0xf) := by
          rw [hp9_eq]
          change ((cw &&& (2 ^ 9 - 1)) >>> 4) &&& (2 ^ 4 - 1) = (cw >>> 4) &&& (2 ^ 4 - 1)
          rw [and_two_pow_sub_one_eq_mod_c, and_two_pow_sub_one_eq_mod_c, and_two_pow_sub_one_eq_mod_c,
              Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          have h512 : 2 ^ 9 = 2 ^ 4 * (2 ^ 4 * 2) := by decide
          rw [h512]
          have hdiv := Nat.div_add_mod cw (2 ^ 4 * (2 ^ 4 * 2))
          have hlt := Nat.mod_lt cw (by decide : 0 < 2 ^ 4 * (2 ^ 4 * 2))
          omega
        have hs4_eq : Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight coverP9 (Nat.mul w 9)) 0x1ff) 8) 1 = ((cw >>> 8) &&& 1) := by
          rw [hp9_eq]
          change ((cw &&& (2 ^ 9 - 1)) >>> 8) &&& (2 ^ 1 - 1) = (cw >>> 8) &&& (2 ^ 1 - 1)
          rw [and_two_pow_sub_one_eq_mod_c, and_two_pow_sub_one_eq_mod_c, and_two_pow_sub_one_eq_mod_c,
              Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          have h512 : 2 ^ 9 = 2 ^ 8 * 2 := by decide
          rw [h512]
          have hdiv := Nat.div_add_mod cw (2 ^ 8 * 2)
          have hlt := Nat.mod_lt cw (by decide : 0 < 2 ^ 8 * 2)
          omega
        rw [ha4_eq, hb4_eq, hs4_eq] at hfast
        rcases checkCoverEntry_sound (R := R) E4Hex O4Hex cw E4 O4 hE4 hO4 hcov_w with ⟨hp4, hpiv, hno3⟩
        have ha4_lt : (cw &&& 0xf) < 16 := by
          have hf : (0xf : Nat) = 2 ^ 4 - 1 := rfl; rw [hf, and_two_pow_sub_one_eq_mod_c]; exact Nat.mod_lt _ (by decide)
        have hb4_lt : ((cw >>> 4) &&& 0xf) < 16 := by
          have hf : (0xf : Nat) = 2 ^ 4 - 1 := rfl; rw [hf, and_two_pow_sub_one_eq_mod_c]; exact Nat.mod_lt _ (by decide)
        have hs4_lt : ((cw >>> 8) &&& 1) < 2 := by
          have h1 : (1 : Nat) = 2 ^ 1 - 1 := rfl; rw [h1, and_two_pow_sub_one_eq_mod_c]; exact Nat.mod_lt _ (by decide)
        have hpauli : checkPauli4Desc (canonRay4ToDesc cr) (cw &&& 0xf) ((cw >>> 4) &&& 0xf) ((cw >>> 8) &&& 1) = true := by
          rw [← hdesc_eq]; exact checkRay4Fast_sound idx _ _ _ ha4_lt hb4_lt hfast
        have heig_c : PauliEigen 4 (cw &&& 0xf) ((cw >>> 4) &&& 0xf) ((cw >>> 8) &&& 1) (canonVec 4 cr) :=
          checkPauli4Desc_sound cr _ _ _ ha4_lt hb4_lt hs4_lt hpauli
        have heig_j : PauliEigen 4 (cw &&& 0xf) ((cw >>> 4) &&& 0xf) ((cw >>> 8) &&& 1) (sv j) := by
          intro x; rw [hcr x, hcr _, heig_c x, ← Zi.mul_assoc, Zi.mul_comm (Zi.powI q.val), Zi.mul_assoc]
        rcases projMinus_decomp_drop 3 m (cw &&& 0xf) ((cw >>> 4) &&& 0xf) ((cw >>> 8) &&& 1)
            ((cw >>> 9) &&& 3) hp4 ha4_lt hpiv E4 O4 sv c hstab hdecomp j heig_j with
          ⟨sv', c', hstab', hdecomp'⟩
        exact hno3 (by omega) sv' c' hstab' hdecomp'
      · -- Surviving ray `si < nSurv`!
        rw [hdesc_eq] at hmatch
        let si := ((chunks ⟨idx / 1020, hc_lt⟩ >>> (idx % 1020 * 8)) &&& 0xff) - nCov
        refine ⟨⟨si, hsi_lt⟩, q.val, fun x => ?_⟩
        rw [hcr x]; congr 1
        have hm := forAllLT_spec hmatch x.val x.isLt
        have hEq := Nat.eq_of_beq_eq_true hm
        unfold survRayZi
        have htv : @toVecF 16 (sliceAt survHex 272 mask272 si) x =
            Nat.land (Nat.shiftRight (sliceAt survHex 272 mask272 si) (Nat.mul x.val 17)) 0x1ffff := rfl
        rw [htv, hEq]
        have hcd_lt : desc4ToCanon (canonRay4ToDesc cr) x.val < 5 := by
          unfold desc4ToCanon; dsimp only
          have h3 : ∀ (b : Bool) (z : Nat), (if b = true then Nat.add 1 (Nat.land z 3) else 0) < 5 := fun b z => by
            cases b with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
            | true =>
              simp only [↓reduceIte]
              have hm : (3 : Nat) = 2 ^ 2 - 1 := rfl; change 1 + (z &&& 3) < 5
              rw [hm, and_two_pow_sub_one_eq_mod_c]; have := Nat.mod_lt z (by decide : 0 < 2 ^ 2); omega
          exact h3 _ _
        rw [← phi_decodeZi _ hcd_lt, ← canonVec4_eq_desc cr x, decodeF_phi_of_l1 _ (canonVec_l1 4 cr x)]
    -- If `nSurv = 0`, `hclassify ⟨0, _⟩` already yields `si : Fin 0` → `False`!
    rcases hnsurv_ok with h0 | h4le
    · rcases hclassify ⟨0, Nat.zero_lt_succ m⟩ with ⟨si, _, _⟩
      have := si.isLt; omega
    · -- Extract `idx : Fin (m + 1) → Fin nSurv` without `Classical.choice`!
      have hextract : ∀ (r : Nat) (hr : r ≤ m + 1),
          ∃ (idx : Fin r → Fin nSurv) (ph : Fin r → Nat),
            ∀ j x, sv ⟨j.val, by omega⟩ x = Zi.powI (ph j) * survRayZi survHex (idx j).val x := by
        intro r; induction r with
        | zero => intro _; exact ⟨Fin.elim0, Fin.elim0, fun j => Fin.elim0 j⟩
        | succ t ih =>
          intro ht
          rcases ih (by omega) with ⟨idx, ph, hprev⟩
          rcases hclassify ⟨t, by omega⟩ with ⟨sit, qt, hqt⟩
          refine ⟨fun j => if h : j.val < t then idx ⟨j.val, h⟩ else sit,
                  fun j => if h : j.val < t then ph ⟨j.val, h⟩ else qt, ?_⟩
          intro j x
          cases Decidable.em (j.val < t) with
          | inl h => simp only [h, ↓reduceDIte]; exact hprev ⟨j.val, h⟩ x
          | inr h =>
            simp only [h, ↓reduceDIte]
            have hj : (⟨j.val, by omega⟩ : Fin (m + 1)) = ⟨t, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
            rw [hj]; exact hqt x
      rcases hextract (m + 1) (Nat.le_refl _) with ⟨idx, ph, hidx_eq⟩
      let c' : Fin (m + 1) → R := fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (Zi.powI (ph j)))
      have hdecomp' : ∀ x : Fin 16,
          sumR (m + 1) (fun j => Cyclo8Ring.mul (c' j) (Cyclo8Ring.ofZi (survRayZi survHex (idx j).val x))) =
          Cyclo8Ring.add (Cyclo8Ring.ofZi (E4 x)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (O4 x))) := by
        intro x; rw [← hdecomp x]; apply sumR_congr; intro j
        dsimp only [c']; rw [hidx_eq j x, Cyclo8Ring.ofZi_mul, Cyclo8Ring.mul_assoc]
      -- Reduce `m + 1 ≤ 4` to exact injective `K = 4` via `Clifford3.no_decomp_of_fixed_K`!
      apply no_decomp_of_fixed_K (K := 4) (nC := nSurv) h4le (fun si => survRayZi survHex si.val)
        (fun x => Cyclo8Ring.add (Cyclo8Ring.ofZi (E4 x)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (O4 x))))
        _ hk idx c' hdecomp'
      intro idx4 c4 hinj4 hdecomp4
      rcases hcerts4 (idx4 ⟨0, by decide⟩) with ⟨cert, hcert⟩
      have hphi_surv : ∀ (si : Fin nSurv) (x : Fin 16),
          @toVecF 16 (sliceAt survHex 272 mask272 si.val) x = Zi.phi (survRayZi survHex si.val x) := by
        intro si x
        have hu := forAllLT_spec (forAllLT_spec hsurvUnit si.val si.isLt) x.val x.isLt
        have hmask : mask272 = 2 ^ 272 - 1 := by unfold mask272; rw [Nat.shiftLeft_eq, Nat.one_mul]
        have heq := slice_unit_eq survHex 272 mask272 nSurv 16 si.val x.val hmask (by have := x.isLt; omega)
        unfold survRayZi
        change ((sliceAt survHex 272 mask272 si.val >>> (x.val * 17)) &&& 0x1ffff) =
          Zi.phi (decodeF ((sliceAt survHex 272 mask272 si.val >>> (x.val * 17)) &&& 0x1ffff))
        rw [heq]; exact (phi_decodeF_of_unit _ hu).symm
      apply checkHexCert_sound (N := 16) (k := 4) (m := 3) (nC := nSurv)
        (by decide) rfl (fun j => survRayZi survHex (idx4 j).val) c4 E4 O4
        (fun j x => survRayZi_l1 survHex (idx4 j).val x) hdecomp4
        (packBasis3_16 E4Hex O4Hex (sliceAt survHex 272 mask272 (idx4 ⟨0, by decide⟩).val))
        E4Hex O4Hex survHex cert hE4 hO4
        (fun w horth i => by
          have h272 : (1 <<< (16 * 17)) - 1 = mask272 := rfl
          rw [h272]
          rcases i with ⟨iv, hiv⟩
          match iv, hiv with
          | 0, _ =>
            rw [sliceAt_272_0 _ _ _ hE4_lt]
            have h1 : @toVecF 16 E4Hex = fun x => Zi.phi (E4 x) := funext hE4
            rw [h1]; exact (dual_orthogonal_of_decomp (by decide) _ c4 E4 O4 (fun j x => survRayZi_l1 _ _ x) hdecomp4 w horth).1
          | 1, _ =>
            rw [sliceAt_272_1 _ _ _ hE4_lt hO4_lt]
            have h1 : @toVecF 16 O4Hex = fun x => Zi.phi (O4 x) := funext hO4
            rw [h1]; exact (dual_orthogonal_of_decomp (by decide) _ c4 E4 O4 (fun j x => survRayZi_l1 _ _ x) hdecomp4 w horth).2
          | 2, _ =>
            rw [sliceAt_272_2 _ _ _ hE4_lt hO4_lt (slice272_lt _ _)]
            have h1 : @toVecF 16 (sliceAt survHex 272 mask272 (idx4 ⟨0, by decide⟩).val) =
                fun x => Zi.phi (survRayZi survHex (idx4 ⟨0, by decide⟩).val x) := funext (hphi_surv _)
            rw [h1]; exact horth ⟨0, by decide⟩)
        (fun j => (idx4 j).val)
        (fun j => (idx4 j).isLt)
        (fun j1 j2 h => hinj4 j1 j2 (Fin.ext h))
        (fun j x => by
          have h272 : (1 <<< (16 * 17)) - 1 = mask272 := rfl
          rw [h272]; exact hphi_surv (idx4 j) x)
        hcert

end Wirkung.ExactStabilizerRankT5T6.Forbidden9Helper
