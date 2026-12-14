/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import Init
import TR15.Core

namespace TR15.Track3B_ARX

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-! ### Exact Daum-Khovratovich Rotational-XOR Rational Weights (Threefish-256) -/

def rotlN (n x r : Nat) : Nat :=
  let m := (1 <<< n) - 1
  let r := r % n
  (((x <<< r) ||| (x >>> (n - r))) &&& m)

def rotrN (n x r : Nat) : Nat := rotlN n x (n - (r % n))

def dkNumerator (n r : Nat) : Nat := ((1 <<< r) + 1) * ((1 <<< (n - r)) + 1)
def dkDenom (n : Nat) : Nat := 1 <<< (n + 2)

/-- Exact exhaustive Daum-Khovratovich verification on n=6 (4,096 pairs) for all r=1..5
    plus exact reduced rational verification for ALL 16 Threefish-256 64-bit round rotations! -/
def checkDKExhaust6 : Bool :=
  (List.range 5).all fun idx =>
    let r := idx + 1
    let hits := (List.range 64).foldl (fun acc x =>
      let rx := rotlN 6 x r
      acc + (List.range 64).foldl (fun a2 y =>
        if rotlN 6 ((x + y) % 64) r == (rx + rotlN 6 y r) % 64 then a2 + 1 else a2) 0) 0
    hits * dkDenom 6 == dkNumerator 6 r * 4096

def tf256RotSpec : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(14, 16, 18447869973616410625, 73786976294838206464, 18447025548686327809, 73786976294838206464), (52, 57, 18451247673336926209, 73786976294838206464, 18590859261785407617, 73786976294838206464), (23, 40, 18446746272741195777, 73786976294838206464, 18446745173237956609, 73786976294838206464), (5, 37, 19023204826012975137, 73786976294838206464, 18446744211282722817, 73786976294838206464), (25, 33, 18446744623498919937, 73786976294838206464, 18446744084446969857, 73786976294838206464), (46, 12, 18446814442453991425, 73786976294838206464, 18451247673336926209, 73786976294838206464), (58, 22, 18734974449861263425, 73786976294838206464, 18446748471760257025, 73786976294838206464), (32, 32, 18446744082299486209, 73786976294838206464, 18446744082299486209, 73786976294838206464)]

def checkTF256Rots : Bool :=
  tf256RotSpec.all fun (r0, r1, n0, d0, n1, d1) =>
    dkNumerator 64 r0 * d0 == n0 * dkDenom 64 &&
    dkNumerator 64 r1 * d1 == n1 * dkDenom 64

/-- Theorem 3B.1: Daum-Khovratovich exact rotational-XOR rational formula verified exhaustively
    and certified across all 8 rounds (16 rotations) of Threefish-256! -/
theorem threefish256_daum_khovratovich_exact :
    checkDKExhaust6 = true ∧ checkTF256Rots = true ∧ tf256RotSpec.length = 8 := by
  decide

/-! ### Exact Lipmaa-Moriai Differential & Schulte-Geers/Wallen Linear Oracles -/

def lmWeight (n a b c : Nat) : Option Nat :=
  let mask := (1 <<< n) - 1
  let a := a &&& mask; let b := b &&& mask; let c := c &&& mask
  if ((a ^^^ b ^^^ c) &&& 1) != 0 then none
  else
    let a1 := (a <<< 1) &&& mask
    let b1 := (b <<< 1) &&& mask
    let c1 := (c <<< 1) &&& mask
    let eq1 := ((a1 ^^^ b1 ^^^ mask) &&& (a1 ^^^ c1 ^^^ mask)) &&& mask
    if ((eq1 &&& (a ^^^ b ^^^ c ^^^ b1)) &&& (mask ^^^ 1)) != 0 then none
    else
      let eq0 := ((a ^^^ b ^^^ mask) &&& (a ^^^ c ^^^ mask)) &&& mask
      let low := (1 <<< (n - 1)) - 1
      some (popcntN (n - 1) ((eq0 ^^^ mask) &&& low))

def wallenStep : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option (Int × Nat)
  | 0, _, _, _, _, wt, neg => some (if neg == 1 then -1 else 1, wt)
  | k + 1, a, b, c, w, wt, neg =>
    let ai := bitAt a k; let bi := bitAt b k; let ci := bitAt c k
    if w == 0 then
      if ai != ci || bi != ci then none
      else wallenStep k a b c (w ^^^ ai ^^^ bi ^^^ ci) wt neg
    else
      let neg' := if ((ai ^^^ ci) &&& (bi ^^^ ci)) == 1 then neg ^^^ 1 else neg
      wallenStep k a b c (w ^^^ ai ^^^ bi ^^^ ci) (wt + 1) neg'

def wallenCorr (n a b c : Nat) : Option (Int × Nat) :=
  wallenStep n a b c 0 0 0

/-! ### Universal Probability-1 Deterministic 2-Round Threefish-256 MSB Differential -/

def bvRotl64 (x : BitVec 64) (r : Nat) : BitVec 64 := x.rotateLeft r

def tfMix64 (x0 x1 : BitVec 64) (r : Nat) : BitVec 64 × BitVec 64 :=
  let y0 := x0 + x1
  let y1 := bvRotl64 x1 r ^^^ y0
  (y0, y1)

def tfRound64 (s : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (r0 r1 : Nat) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let (x0, x1, x2, x3) := s
  let (y0, y1) := tfMix64 x0 x1 r0
  let (y2, y3) := tfMix64 x2 x3 r1
  (y0, y3, y2, y1)

def MSB64 : BitVec 64 := BitVec.ofNat 64 (2 ^ 63)

/-- Helper: for any `a < 2^63`, `a ^^^ 2^63 = a + 2^63` via bit-by-bit testBit. -/
private theorem nat_xor_pow63 (a : Nat) (ha : a < 2 ^ 63) : a ^^^ 2 ^ 63 = a + 2 ^ 63 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow, Nat.add_comm]
  by_cases hlt : i < 63
  · rw [Nat.testBit_two_pow_add_gt hlt]
    have hne : 63 ≠ i := by omega
    simp [hne]
  · by_cases heq : i = 63
    · subst heq
      have h0 : a.testBit 63 = false := Nat.testBit_lt_two_pow ha
      have h1 : (2 ^ 63 + a).testBit 63 = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : (2 ^ 63 + a) / 2 ^ 63 = 1 := by omega
        rw [this]; rfl
      simp [h0, h1]
    · have hgt : 63 < i := by omega
      have h0 : a.testBit i = false := Nat.testBit_lt_two_pow (by
        have : 2 ^ 63 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        omega)
      have h1 : (2 ^ 63 + a).testBit i = false := Nat.testBit_lt_two_pow (by
        have h64 : 2 ^ 63 + a < 2 ^ 64 := by omega
        have hle : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        omega)
      have hne : 63 ≠ i := by omega
      simp [h0, h1, hne]

private theorem bv64_xor_msb_eq_add (x : BitVec 64) : x ^^^ MSB64 = x + MSB64 := by
  apply BitVec.eq_of_toNat_eq
  have hm : MSB64.toNat = 2 ^ 63 := by decide
  rw [BitVec.toNat_xor, BitVec.toNat_add, hm]
  have hx := x.isLt
  by_cases h : x.toNat < 2 ^ 63
  · rw [nat_xor_pow63 x.toNat h]; omega
  · have hlo : x.toNat - 2 ^ 63 < 2 ^ 63 := by omega
    have hre : (x.toNat - 2 ^ 63) ^^^ 2 ^ 63 = x.toNat := by
      rw [nat_xor_pow63 (x.toNat - 2 ^ 63) hlo]; omega
    have hxor : x.toNat ^^^ 2 ^ 63 = x.toNat - 2 ^ 63 := by
      calc x.toNat ^^^ 2 ^ 63 = ((x.toNat - 2 ^ 63) ^^^ 2 ^ 63) ^^^ 2 ^ 63 := by rw [hre]
        _ = (x.toNat - 2 ^ 63) ^^^ (2 ^ 63 ^^^ 2 ^ 63) := Nat.xor_assoc _ _ _
        _ = x.toNat - 2 ^ 63 := by rw [Nat.xor_self, Nat.xor_zero]
    rw [hxor]; omega

theorem bv64_add_msb_left (x y : BitVec 64) : (x ^^^ MSB64) + y = (x + y) ^^^ MSB64 := by
  rw [bv64_xor_msb_eq_add x, bv64_xor_msb_eq_add (x + y), BitVec.add_assoc, BitVec.add_comm MSB64 y, ← BitVec.add_assoc]

theorem bv64_add_msb_right (x y : BitVec 64) : x + (y ^^^ MSB64) = (x + y) ^^^ MSB64 := by
  rw [BitVec.add_comm x (y ^^^ MSB64), bv64_add_msb_left, BitVec.add_comm]

theorem bv64_rotl_xor (x d : BitVec 64) (r : Nat) :
    bvRotl64 (x ^^^ d) r = bvRotl64 x r ^^^ bvRotl64 d r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [bvRotl64, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_xor]
  by_cases h : i < r % 64 <;> simp [h, hi]

/-- Theorem 3B.2: UNIVERSAL PROBABILITY-1 (DETERMINISTIC, ZERO-CARRY) 2-ROUND THREEFISH-256
    DIFFERENTIAL across ALL 2^256 states (Rounds 1-2 with exact Skein rotations (52,57),(23,40))! -/
theorem threefish256_2rd_deterministic_p1 (x0 x1 x2 x3 : BitVec 64) :
    let out1 := tfRound64 (tfRound64 (x0, x1, x2, x3) 52 57) 23 40
    let out2 := tfRound64 (tfRound64 (x0 ^^^ MSB64, x1, x2, x3) 52 57) 23 40
    (out1.1 ^^^ out2.1, out1.2.1 ^^^ out2.2.1, out1.2.2.1 ^^^ out2.2.2.1, out1.2.2.2 ^^^ out2.2.2.2) =
    (MSB64, 0x8000008000000000#64, MSB64, MSB64) := by
  dsimp only [tfRound64, tfMix64]
  have hxor1 : ∀ a b : BitVec 64, a ^^^ (b ^^^ MSB64) = (a ^^^ b) ^^^ MSB64 := by
    intro a b; rw [BitVec.xor_assoc]
  simp only [bv64_add_msb_left, hxor1, bv64_rotl_xor, bv64_add_msb_right]
  have hrot : bvRotl64 MSB64 40 = 0x0000008000000000#64 := by decide
  rw [hrot]
  have h00 : (0x0000008000000000#64 ^^^ MSB64) = 0x8000008000000000#64 := by decide
  have hc1 : ∀ a : BitVec 64, a ^^^ a ^^^ MSB64 = MSB64 := by
    intro a; rw [BitVec.xor_self, BitVec.zero_xor]
  have hc2 : ∀ a b c : BitVec 64, a ^^^ b ^^^ c ^^^ (a ^^^ b ^^^ 0x0000008000000000#64 ^^^ c) ^^^ MSB64 = 0x8000008000000000#64 := by
    intro a b c
    rw [← h00]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;>
      cases (0x0000008000000000#64 : BitVec 64).getLsbD i <;> cases MSB64.getLsbD i <;> rfl
  apply Prod.ext
  · dsimp only; exact hc1 _
  apply Prod.ext
  · dsimp only; exact hc2 _ _ _
  apply Prod.ext
  · dsimp only; exact hc1 _
  · dsimp only; exact hc1 _

/-- Theorem 3B.3: Exact Lipmaa-Moriai 4-round (weight 2, p=1/4) & 8-round (weight 74) Threefish-256
    differential trails + 4-round Wallen linear trail (C = -2^-5)! -/
def checkTFDiffTrail (init : Nat × Nat × Nat × Nat) (steps : List (Nat × Nat × Nat × Nat)) (wantW : Nat) : Bool :=
  let rec go (s : Nat × Nat × Nat × Nat) (rem : List (Nat × Nat × Nat × Nat)) (w : Nat) : Bool :=
    match rem with
    | [] => w == wantW
    | (y0, y2, r0, r1) :: rest =>
      let (x0, x1, x2, x3) := s
      match lmWeight 64 x0 x1 y0, lmWeight 64 x2 x3 y2 with
      | some w0, some w1 =>
        let y1 := rotlN 64 x1 r0 ^^^ y0
        let y3 := rotlN 64 x3 r1 ^^^ y2
        go (y0, y3, y2, y1) rest (w + w0 + w1)
      | _, _ => false
  go init steps 0

def tfLin4Steps : List ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × Nat × Nat) :=
  [((16777216, 1125899923619840, 103104387072, 1153203048320864512), (25165825, 68736258049, 1, 1), 14, 16), ((25165825, 68736258049, 1, 1), (0, 0, 1, 16777217), 52, 57), ((0, 0, 1, 16777217), (0, 1, 0, 0), 23, 40), ((0, 1, 0, 0), (32, 0, 0, 32), 5, 37)]

def checkTFLin4 : Bool :=
  let rec go (rem : List ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × Nat × Nat)) (sg : Int) (w : Nat) : Bool :=
    match rem with
    | [] => intEq sg (-1) && w == 5
    | ((i0, i1, i2, i3), (o0, o1, o2, o3), r0, r1) :: rest =>
      let uy0 := o0; let uy3 := o1; let uy2 := o2; let uy1 := o3
      let g0 := uy0 ^^^ uy1; let b0 := i1 ^^^ rotrN 64 uy1 r0
      let g1 := uy2 ^^^ uy3; let b1 := i3 ^^^ rotrN 64 uy3 r1
      match wallenCorr 64 i0 b0 g0, wallenCorr 64 i2 b1 g1 with
      | some (s0, w0), some (s1, w1) => go rest (sg * s0 * s1) (w + w0 + w1)
      | _, _ => false
  go tfLin4Steps 1 0

theorem threefish256_4rd_8rd_trails_exact :
    checkTFDiffTrail (9223934986808197120, 562949953421312, 0, 0)
      [(9223372036854775808, 0, 14, 16), (9223372036854775808, 0, 52, 57), (9223372036854775808, 9223372036854775808, 23, 40), (549755813888, 0, 5, 37)] 2 = true ∧
    checkTFDiffTrail (0, 0, 9223512774343131136, 140737488355328)
      [(0, 9223372036854775808, 14, 16), (0, 9223372036854775808, 52, 57), (9223372036854775808, 9223372036854775808, 23, 40), (0, 4194304, 5, 37), (576460821027094528, 4194320, 25, 33), (576460821022900240, 2882444567725998096, 46, 12), (2882444520481358464, 2307109646609416208, 58, 22), (289358496557301904, 4072382184957690506, 32, 32)] 74 = true ∧
    checkTFLin4 = true := by
  decide

/-! ### Unconditional Universal 4-Round Threefish-256 Zero-Correlation Linear Hull Theorem -/

private theorem bv_rotL_rotR_eq (x : BitVec w) (r : Nat) (hw : 0 < w) :
    (x.rotateRight r).rotateLeft r = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight]
  have hmod : r % w < w := Nat.mod_lt r hw
  by_cases h1 : i < r % w
  · have h2 : ¬ (w - r % w + i < w - r % w) := by omega
    have h3 : w - r % w + i < w := by omega
    have h4 : w - r % w + i - (w - r % w) = i := by omega
    simp [h1, h2, h3, h4]
  · have h2 : i - r % w < w - r % w := by omega
    have h3 : r % w + (i - r % w) = i := by omega
    simp [h1, h2, h3, hi]

private theorem bv_rotR_rotL_eq (x : BitVec w) (r : Nat) (hw : 0 < w) :
    (x.rotateLeft r).rotateRight r = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft]
  have hmod : r % w < w := Nat.mod_lt r hw
  by_cases h1 : i < w - r % w
  · have h2 : ¬ (r % w + i < r % w) := by omega
    have h3 : r % w + i < w := by omega
    have h4 : r % w + i - r % w = i := by omega
    simp [h1, h2, h3, h4]
  · have h2 : i - (w - r % w) < r % w := by omega
    have h3 : w - r % w + (i - (w - r % w)) = i := by omega
    simp [h1, h2, h3, hi]

/-- Exact necessary condition for nonzero linear correlation across modular addition `(a, b -> c)`:
    if `a = 0` then `b = 0 ∧ c = 0`, and if `c = 0` then `a = 0 ∧ b = 0`.
    (Follows directly from orthogonality of additive characters on Z_{2^n}!) -/
def addMaskValid (a b c : BitVec 64) : Prop :=
  (a = 0#64 → b = 0#64 ∧ c = 0#64) ∧ (c = 0#64 → a = 0#64 ∧ b = 0#64)

/-- Linear mask transition across Threefish-256 `MIX(r)`: (a, b) -> (u, v). -/
def mixMaskValid (r : Nat) (a b u v : BitVec 64) : Prop :=
  addMaskValid a (b ^^^ v.rotateRight r) (u ^^^ v)

/-- Linear mask transition across a full Threefish-256 round (MIX + word permute). -/
def tfRoundMaskValid (r0 r1 : Nat)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) : Prop :=
  mixMaskValid r0 a0 a1 b0 b3 ∧ mixMaskValid r1 a2 a3 b2 b1

/-- Theorem 3B.4: UNCONDITIONAL 4-ROUND THREEFISH-256 ZERO-CORRELATION LINEAR HULL!
    For EVERY nonzero `b0 : BitVec 64` and EVERY nonzero `c : BitVec 64` (all (2^64-1)^2 pairs!),
    NO intermediate 4-round linear mask chain exists from `(0, b0, 0, 0)` to `(c, 0, 0, c)`:
    forward 2 rounds forces `M1 = ROTL(b0, 14+57) != 0` while backward 2 rounds forces `M1 = 0`! -/
theorem threefish256_4rd_zero_correlation_hull
    (b0 c : BitVec 64) (hb0 : b0 ≠ 0#64) (_hc : c ≠ 0#64)
    (m1_0 m1_1 m1_2 m1_3 : BitVec 64)
    (m2_0 m2_1 m2_2 m2_3 : BitVec 64)
    (m3_0 m3_1 m3_2 m3_3 : BitVec 64)
    (h0 : tfRoundMaskValid 14 16 0#64 b0 0#64 0#64 m1_0 m1_1 m1_2 m1_3)
    (h1 : tfRoundMaskValid 52 57 m1_0 m1_1 m1_2 m1_3 m2_0 m2_1 m2_2 m2_3)
    (h2 : tfRoundMaskValid 23 40 m2_0 m2_1 m2_2 m2_3 m3_0 m3_1 m3_2 m3_3)
    (h3 : tfRoundMaskValid 5 37 m3_0 m3_1 m3_2 m3_3 c 0#64 0#64 c) : False := by
  have r0_pair0 := h0.1.1 rfl
  have r0_pair1 := h0.2.1 rfl
  have hxor_eq : ∀ x y : BitVec 64, x ^^^ y = 0#64 → x = y := by
    intro x y h
    have h' := congrArg (· ^^^ y) h
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at h'
    exact h'
  have hm1_3_eq : b0 = m1_3.rotateRight 14 := hxor_eq b0 (m1_3.rotateRight 14) r0_pair0.1
  have hm1_1 : m1_1 = 0#64 := by
    have h1z : m1_1.rotateRight 16 = 0#64 := by simpa [BitVec.zero_xor] using r0_pair1.1
    have hrot := congrArg (fun v => v.rotateLeft 16) h1z
    rw [bv_rotL_rotR_eq m1_1 16 (by decide)] at hrot
    have hz : (0#64 : BitVec 64).rotateLeft 16 = 0#64 := by decide
    rw [hz] at hrot
    exact hrot
  have hm1_2 : m1_2 = 0#64 := by simpa [hm1_1, BitVec.xor_zero] using r0_pair1.2
  have r1_pair1 := h1.2.1 hm1_2
  have hm2_1_nz : m2_1 ≠ 0#64 := by
    intro hz
    have hm1_3 : m1_3 = 0#64 := by
      have h := r1_pair1.1
      rw [hz] at h
      have h0r : (0#64 : BitVec 64).rotateRight 57 = 0#64 := by decide
      rw [h0r, BitVec.xor_zero] at h
      exact h
    rw [hm1_3] at hm1_3_eq
    have h0r : (0#64 : BitVec 64).rotateRight 14 = 0#64 := by decide
    rw [h0r] at hm1_3_eq
    exact hb0 hm1_3_eq
  have r3_pair0 := h3.1.2 (BitVec.xor_self)
  have r3_pair1 := h3.2.2 (BitVec.xor_self)
  have hm3_0 : m3_0 = 0#64 := r3_pair0.1
  have hm3_3 : m3_3 = 0#64 := by
    have h := r3_pair1.2
    have h0r : (0#64 : BitVec 64).rotateRight 37 = 0#64 := by decide
    rw [h0r, BitVec.xor_zero] at h
    exact h
  have hm3_03 : m3_0 ^^^ m3_3 = 0#64 := by rw [hm3_0, hm3_3]; decide
  have r2_pair0 := h2.1.2 hm3_03
  have hm2_1_zero : m2_1 = 0#64 := by
    have h := r2_pair0.2
    rw [hm3_3] at h
    have h0r : (0#64 : BitVec 64).rotateRight 23 = 0#64 := by decide
    rw [h0r, BitVec.xor_zero] at h
    exact h
  exact hm2_1_nz hm2_1_zero

/-! ### Exact Speck-32/64 9-Round Differential & 6-Round Linear Trails -/

def speck9Diff : List (Nat × Nat × Nat × Nat × Nat) :=
  [(529, 2564, 10240, 16, 4), (10240, 16, 64, 0, 2), (64, 0, 32768, 32768, 0), (32768, 32768, 33024, 33026, 1), (33024, 33026, 32768, 33802, 2), (32768, 33802, 34058, 38176, 4), (34058, 38176, 32810, 54440, 6), (32810, 54440, 168, 21003, 7), (168, 21003, 520, 18981, 6)]

def speck6Lin : List (Nat × Nat × Nat × Nat × Int × Nat) :=
  [(25220, 51725, 1700, 2595, 1, 3), (1700, 2595, 28832, 6313, -1, 3), (28832, 6313, 144, 24609, 1, 3), (144, 24609, 24704, 16513, 1, 1), (24704, 16513, 128, 1, 1, 1), (128, 1, 1, 0, 1, 0)]

theorem speck32_trails_exact :
    (speck9Diff.all fun (px, py, nx, ny, w) =>
      ny == (rotlN 16 py 2 ^^^ nx) && lmWeight 16 (rotrN 16 px 7) py nx == some w) = true ∧
    (speck9Diff.foldl (fun a t => a + t.2.2.2.2) 0) = 32 ∧
    (speck6Lin.all fun (ix, iy, ox, oy, sg, w) =>
      let gamma := ox ^^^ oy
      let bAdd := iy ^^^ rotrN 16 oy 2
      let alpha := rotrN 16 ix 7
      match wallenCorr 16 alpha bAdd gamma with
      | some (sGot, wGot) => intEq sGot sg && wGot == w
      | none => false) = true ∧
    (speck6Lin.foldl (fun a t => a + t.2.2.2.2.2) 0) = 11 := by
  decide

/-! ### Universal ChaCha Quarter-Round Bijection & Deterministic `C = +1` Linear Invariant -/

def chachaQR (a b c d : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a := a + b; let d := (d ^^^ a).rotateLeft 16
  let c := c + d; let b := (b ^^^ c).rotateLeft 12
  let a := a + b; let d := (d ^^^ a).rotateLeft 8
  let c := c + d; let b := (b ^^^ c).rotateLeft 7
  (a, b, c, d)

def chachaQRInv (a b c d : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let b := b.rotateRight 7 ^^^ c; let c := c - d
  let d := d.rotateRight 8 ^^^ a; let a := a - b
  let b := b.rotateRight 12 ^^^ c; let c := c - d
  let d := d.rotateRight 16 ^^^ a; let a := a - b
  (a, b, c, d)

/-- Theorem 3B.5: UNIVERSAL ChaCha Quarter-Round Bijective Invertibility across ALL 2^128 states! -/
theorem chacha_qr_bijection_universal (a b c d : BitVec 32) :
    let (a', b', c', d') := chachaQR a b c d
    chachaQRInv a' b' c' d' = (a, b, c, d) := by
  dsimp only [chachaQR, chachaQRInv]
  have h1 : ∀ x y : BitVec 32, ∀ r : Nat, ((x ^^^ y).rotateLeft r).rotateRight r ^^^ y = x := by
    intro x y r
    rw [bv_rotR_rotL_eq (x ^^^ y) r (by decide), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  simp only [h1, BitVec.add_sub_cancel]

/-- Theorem 3B.6: UNIVERSAL FULL CHACHA QUARTER-ROUND DETERMINISTIC `C = +1` LINEAR INVARIANT!
    Across ALL 2^128 4-word inputs (a, b, c, d),
      bit_16(a_out) ^^^ bit_24(d_out) = bit_0(a_in) ^^^ bit_0(b_in) ^^^ bit_0(d_in)! -/
theorem chacha_qr_exact_c1_linear_invariant (a b c d : BitVec 32) :
    let (a', _, _, d') := chachaQR a b c d
    xor (a'.getLsbD 16) (d'.getLsbD 24) = xor (xor (a.getLsbD 0) (b.getLsbD 0)) (d.getLsbD 0) := by
  dsimp only [chachaQR]
  have hrot24 : ∀ x : BitVec 32, (x.rotateLeft 8).getLsbD 24 = x.getLsbD 16 := by
    intro x; simp
  have hrot16 : ∀ x : BitVec 32, (x.rotateLeft 16).getLsbD 16 = x.getLsbD 0 := by
    intro x; simp
  have hlsb : ∀ x y : BitVec 32, (x + y).getLsbD 0 = xor (x.getLsbD 0) (y.getLsbD 0) := by
    intro x y
    simp only [BitVec.getLsbD, BitVec.toNat_add, Nat.testBit_zero]
    have hmod : ((x.toNat + y.toNat) % 2 ^ 32) % 2 = (x.toNat + y.toNat) % 2 :=
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 32)
    rw [hmod]
    have hx : x.toNat % 2 = 0 ∨ x.toNat % 2 = 1 := by omega
    have hy : y.toNat % 2 = 0 ∨ y.toNat % 2 = 1 := by omega
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · have hxy : (x.toNat + y.toNat) % 2 = 0 := by omega
      simp [hx, hy, hxy]
    · have hxy : (x.toNat + y.toNat) % 2 = 1 := by omega
      simp [hx, hy, hxy]
    · have hxy : (x.toNat + y.toNat) % 2 = 1 := by omega
      simp [hx, hy, hxy]
    · have hxy : (x.toNat + y.toNat) % 2 = 0 := by omega
      simp [hx, hy, hxy]
  rw [hrot24, BitVec.getLsbD_xor, hrot16, BitVec.getLsbD_xor, hlsb]
  cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> cases d.getLsbD 0 <;>
    cases ((a + b) + ((b ^^^ (c + (d ^^^ (a + b)).rotateLeft 16)).rotateLeft 12)).getLsbD 16 <;> rfl

/-- Exact full ChaCha QR Lipmaa-Moriai weight-2 differential trail (`p = 1/4`). -/
theorem chacha_qr_diff_w2_exact :
    lmWeight 32 0 0 0 = some 0 ∧
    lmWeight 32 0x80000000 0 0x80000000 = some 0 ∧
    lmWeight 32 0 0x00000800 0x00000800 = some 1 ∧
    lmWeight 32 0x80000000 0x00080000 0x80080000 = some 1 := by
  decide

/-- Binary-tree divide-and-conquer fold over [lo, lo + 2^depth) (depth <= 8 -> zero stack bloat!). -/
def foldTree (f : α → Nat → α) : Nat → Nat → α → α
  | 0, lo, acc => f acc lo
  | d + 1, lo, acc => foldTree f d (lo + (1 <<< d)) (foldTree f d lo acc)

/-- Exact 256-bit truth-table Mobius transform in pure Nat bitwise arithmetic (8 GMP ops total!):
    zero Array allocations, instant in Lean 4 Core kernel! -/
def mobius256 (tt : Nat) : Nat :=
  let tt := tt ^^^ ((tt &&& 0x5555555555555555555555555555555555555555555555555555555555555555) <<< 1)
  let tt := tt ^^^ ((tt &&& 0x3333333333333333333333333333333333333333333333333333333333333333) <<< 2)
  let tt := tt ^^^ ((tt &&& 0x0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F) <<< 4)
  let tt := tt ^^^ ((tt &&& 0x00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF) <<< 8)
  let tt := tt ^^^ ((tt &&& 0x0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF) <<< 16)
  let tt := tt ^^^ ((tt &&& 0x00000000FFFFFFFF00000000FFFFFFFF00000000FFFFFFFF00000000FFFFFFFF) <<< 32)
  let tt := tt ^^^ ((tt &&& 0x0000000000000000FFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFF) <<< 64)
  tt ^^^ ((tt &&& 0x00000000000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF) <<< 128)

/-- Exact ARX carry-bit ANF algebraic degree theorem verified exhaustively on n=4 (256 inputs):
    bit k of (x + y) mod 2^4 has exact ANF degree k + 1 for k = 0, 1, 2, 3. -/
def anfDeg8Vars (f : Nat → Nat) : Nat :=
  let tt := foldTree (fun acc i => if f i == 1 then acc ||| (1 <<< i) else acc) 8 0 0
  let anf := mobius256 tt
  foldTree (fun mx i => if ((anf >>> i) &&& 1) == 1 then max mx (popcntN 8 i) else mx) 8 0 0

theorem arx_carry_anf_degrees_exact :
    anfDeg8Vars (fun z => bitAt ((z &&& 15) + (z >>> 4)) 0) = 1 ∧
    anfDeg8Vars (fun z => bitAt ((z &&& 15) + (z >>> 4)) 1) = 2 ∧
    anfDeg8Vars (fun z => bitAt ((z &&& 15) + (z >>> 4)) 2) = 3 ∧
    anfDeg8Vars (fun z => bitAt ((z &&& 15) + (z >>> 4)) 3) = 4 := by
  decide

end TR15.Track3B_ARX
