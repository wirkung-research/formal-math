/-
  Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
  Pure Lean 4.36.0 Core (`import Init` only, zero Mathlib, zero Classical.choice):
    - Zero-loop SWAR F_5 quotient projection, phase scaling, and 6-generator G_4_tilde action
    - Block-streamed CHD peeled-orbit verifier (`checkWord64`, `AllOk`, `AllOk_join`)
    - Exact Z[i] 3-dimensional span witness verifier (`checkZiSpan3Packed`)
    - Raw chart word enumerator (`allChartRawWords`) bridging TR #08 `RayCoord` to `orbRay`
    - Constructive 4-vectors-in-3D-span linear dependence lemma over Z[i]
-/
import WirkungStabilizerRankT5.T4Base

set_option maxHeartbeats 800000
set_option maxRecDepth 200000

namespace Wirkung.StabilizerRankT5.Peel

open Wirkung.StabilizerRankT5
open Wirkung.StabilizerRankT5.Rays

-- ============================================================================
-- 1. ZERO-LOOP SWAR F_5 OPERATIONS & RAW 16-NIBBLE Z[i] DECODING
-- ============================================================================

def threeOnes : Nat := 0x3333333333333333
def eightOnes : Nat := 0x8888888888888888
def evenMask1 : Nat := 0x1001011001101001
def oddMask1  : Nat := 0x0110100110010110

def mod5Fast (x : Nat) : Nat :=
  Nat.sub x (Nat.mul 5 (Nat.shiftRight (Nat.land (Nat.add x threeOnes) eightOnes) 3))

def minNat (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => a
  | false => b

def nibFast (w x : Nat) : Nat := Nat.land (Nat.shiftRight w (Nat.mul 4 x)) 15

/-- Decode an F_5 residue encoding `{0,1,2,3,4}` losslessly to `{0, 1, i, -i, -1} ⊂ Z[i]`. -/
def ziOfF5 : Nat → Zi
  | 1 => ⟨1, 0⟩
  | 2 => ⟨0, 1⟩
  | 3 => ⟨0, -1⟩
  | 4 => ⟨-1, 0⟩
  | _ => ⟨0, 0⟩

def wordToZi (w : Nat) (x : Fin 16) : Zi := ziOfF5 (nibFast w x.val)

/-- Project a 16-nibble F_5 quotient word `q` modulo a fixed normalized representative
    (precomputed additive multiples `a1..a4` and pivot bit-shift `shift = 4 * piv`),
    returning the canonical minimal nonzero representative of its projective line in P(F_5^{13}). -/
def projKey (q a1 a2 a3 a4 shift : Nat) : Nat :=
  let c := Nat.land (Nat.shiftRight q shift) 15
  let add := match c with
    | 0 => 0
    | 1 => a1
    | 2 => a2
    | 3 => a3
    | _ => a4
  let d1 := mod5Fast (Nat.add q add)
  let e := mod5Fast (Nat.mul 2 d1)
  let f := mod5Fast (Nat.mul 2 e)
  let g := mod5Fast (Nat.mul 2 f)
  minNat (minNat d1 e) (minNat f g)

/-- Zero-loop SWAR scaling of a 16-nibble F_5 word by `i^p` (`p ∈ 0..3`, i.e., `1, 2, 4, 3 mod 5`). -/
def scaleRawFast (p w : Nat) : Nat :=
  match Nat.land p 3 with
  | 0 => w
  | 1 => mod5Fast (Nat.mul 2 w)
  | 2 => mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 w)))
  | _ => mod5Fast (Nat.add w (mod5Fast (Nat.mul 2 w)))

/-- Zero-loop SWAR conversion of a raw 16-nibble word `w` into the `invDiag`-rotated,
    `even`/`odd`-subtracted 14-coordinate quotient word `q14` (nibbles 0 and 1 equal 0). -/
def toQ14Fast (w : Nat) : Nat :=
  let w1 := Nat.land w 0x0000000F000F0FFF
  let w3 := Nat.land w 0x0FFFFFF0FFF0F000
  let w4 := Nat.land w 0xF000000000000000
  let r3 := mod5Fast (Nat.add w3 (mod5Fast (Nat.mul 2 w3)))
  let r4 := mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 w4)))
  let rot := Nat.add w1 (Nat.add r3 r4)
  let d0 := Nat.land rot 15
  let d1 := Nat.land (Nat.shiftRight rot 4) 15
  let s0 := match d0 with | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 2 | _ => 1
  let s1 := match d1 with | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 2 | _ => 1
  mod5Fast (Nat.add rot (Nat.add (Nat.mul s0 evenMask1) (Nat.mul s1 oddMask1)))

/-- Zero-loop SWAR unnormalized action of the 6 generators of `G_4_tilde` (order 1,536):
    0: swap qubits 0 and 1
    1: 4-cycle `(0 → 1 → 2 → 3 → 0)`
    2: `M_0 = S_0 X_0`
    3: `K X^⊗4`
    4: `Z^⊗4`
    5: `U_ent = CZ_complete · S^⊗4` -/
def applyGenFast (g w : Nat) : Nat :=
  match g with
  | 0 =>
    Nat.lor (Nat.land w 0xF00FF00FF00FF00F)
      (Nat.lor (Nat.shiftLeft (Nat.land w 0x00F000F000F000F0) 4)
               (Nat.shiftRight (Nat.land w 0x0F000F000F000F00) 4))
  | 1 =>
    let a := Nat.lor (Nat.land w 0xFFFF00000000FFFF)
      (Nat.lor (Nat.shiftLeft (Nat.land w 0x00000000FFFF0000) 16)
               (Nat.shiftRight (Nat.land w 0x0000FFFF00000000) 16))
    let b := Nat.lor (Nat.land a 0xFF0000FFFF0000FF)
      (Nat.lor (Nat.shiftLeft (Nat.land a 0x0000FF000000FF00) 8)
               (Nat.shiftRight (Nat.land a 0x00FF000000FF0000) 8))
    Nat.lor (Nat.land b 0xF00FF00FF00FF00F)
      (Nat.lor (Nat.shiftLeft (Nat.land b 0x00F000F000F000F0) 4)
               (Nat.shiftRight (Nat.land b 0x0F000F000F000F00) 4))
  | 2 =>
    let ev := Nat.shiftRight (Nat.land w 0xF0F0F0F0F0F0F0F0) 4
    let od := Nat.shiftLeft (Nat.land w 0x0F0F0F0F0F0F0F0F) 4
    Nat.lor ev (mod5Fast (Nat.mul 2 od))
  | 3 =>
    let a := Nat.lor (Nat.shiftLeft (Nat.land w 0x00000000FFFFFFFF) 32)
                     (Nat.shiftRight w 32)
    let b := Nat.lor (Nat.shiftLeft (Nat.land a 0x0000FFFF0000FFFF) 16)
                     (Nat.shiftRight (Nat.land a 0xFFFF0000FFFF0000) 16)
    let c := Nat.lor (Nat.shiftLeft (Nat.land b 0x00FF00FF00FF00FF) 8)
                     (Nat.shiftRight (Nat.land b 0xFF00FF00FF00FF00) 8)
    let r := Nat.lor (Nat.shiftLeft (Nat.land c 0x0F0F0F0F0F0F0F0F) 4)
                     (Nat.shiftRight (Nat.land c 0xF0F0F0F0F0F0F0F0) 4)
    Nat.xor r (Nat.shiftRight (Nat.land r 0x2222222222222222) 1)
  | 4 =>
    let ev := Nat.land w 0xF00F0FF00FF0F00F
    let od := Nat.land w 0x0FF0F00FF00F0FF0
    Nat.add ev (mod5Fast (Nat.mul 2 (mod5Fast (Nat.mul 2 od))))
  | _ =>
    let ev := Nat.land w 0xF00F0FF00FF0F00F
    let od := Nat.land w 0x0FF0F00FF00F0FF0
    Nat.add ev (mod5Fast (Nat.mul 2 od))

/-- Verify precomputed `projKey` additive table `(a1..a4)` against representative quotient word `qRep` and pivot `piv`. -/
def checkAddTbl (qRep piv a1 a2 a3 a4 : Nat) : Bool :=
  let v := nibFast qRep piv
  if Nat.beq v 0 then false else
  let iv := match v with | 1 => 1 | 2 => 3 | 3 => 2 | _ => 4
  let rec go (x : Nat) : Bool :=
    match x with
    | 0 => true
    | k + 1 =>
      let vn := Nat.mod (Nat.mul (nibFast qRep k) iv) 5
      let e1 := Nat.mod (Nat.sub 5 vn) 5
      let e2 := Nat.mod (Nat.sub 10 (Nat.mul 2 vn)) 5
      let e3 := Nat.mod (Nat.sub 15 (Nat.mul 3 vn)) 5
      let e4 := Nat.mod (Nat.sub 20 (Nat.mul 4 vn)) 5
      Nat.beq (nibFast a1 k) e1 && Nat.beq (nibFast a2 k) e2 &&
      Nat.beq (nibFast a3 k) e3 && Nat.beq (nibFast a4 k) e4 && go k
  go 16

-- ============================================================================
-- 2. RAW CHART ENUMERATOR (BRIDGES TR #08 `RayCoord` TO `orbRay`)
-- ============================================================================

def rawWordFromMasks (support lo hi : Nat) : Nat :=
  let a := Nat.xor support (Nat.lor lo hi)
  let b := Nat.land lo (Nat.xor ones hi)
  let c := Nat.land hi (Nat.xor ones lo)
  let d := Nat.land lo hi
  Nat.add a (Nat.add (Nat.mul 2 b) (Nat.add (Nat.mul 4 c) (Nat.mul 3 d)))

def enumerateRawQ (support lo : Nat) : List Nat → Nat → List Nat
  | [], hi => [rawWordFromMasks support lo hi]
  | q :: qs, hi => enumerateRawQ support lo qs hi ++ enumerateRawQ support lo qs (Nat.xor hi q)

def enumerateRawL (support : Nat) (quad : List Nat) : List Nat → Nat → Nat → List Nat
  | [], lo, hi => enumerateRawQ support lo quad hi
  | l :: ls, lo, hi =>
    let s := phaseShift lo hi l
    enumerateRawL support quad ls lo hi ++
    enumerateRawL support quad ls s.1 s.2 ++
    enumerateRawL support quad ls lo (Nat.xor hi l) ++
    enumerateRawL support quad ls s.1 (Nat.xor s.2 l)

def chartRawWords (rows : List Nat) (off : Nat) : List Nat :=
  let support := supportMask rows off (List.range (2 ^ rows.length))
  let lin := (List.range rows.length).map fun j =>
    supportMask rows off ((List.range (2 ^ rows.length)).filter fun y => (y >>> j) % 2 == 1)
  let quad := lin.zipIdx.flatMap fun (l, j) => (lin.take j).map (l &&& ·)
  enumerateRawL support quad lin 0 0

def allChartRawWords : List Nat :=
  charts.flatMap (fun (rows, off) => chartRawWords rows off)

-- ============================================================================
-- 3. EXACT Z[i] 3-DIMENSIONAL SPAN WITNESS CHECKER & SOUNDNESS
-- ============================================================================

def unpackS5 (p shift : Nat) : Int :=
  Int.sub (Int.ofNat (Nat.land (Nat.shiftRight p shift) 31)) (Int.ofNat 16)

def unpackZi (p shift : Nat) : Zi :=
  ⟨unpackS5 p shift, unpackS5 p (Nat.add shift 5)⟩

def checkZiCoord (d c0 c1 c2 : Zi) (u b0 b1 b2 : Nat) (x : Nat) : Bool :=
  let lhs := d * ziOfF5 (nibFast u x)
  let rhs := c0 * ziOfF5 (nibFast b0 x) + c1 * ziOfF5 (nibFast b1 x) + c2 * ziOfF5 (nibFast b2 x)
  decide (lhs = rhs)

def checkZiAll16 (d c0 c1 c2 : Zi) (u b0 b1 b2 : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => checkZiCoord d c0 c1 c2 u b0 b1 b2 k && checkZiAll16 d c0 c1 c2 u b0 b1 b2 k

def checkZiSpan3Packed (u b0 b1 b2 packed : Nat) : Bool :=
  let d  := unpackZi packed 0
  let c0 := unpackZi packed 10
  let c1 := unpackZi packed 20
  let c2 := unpackZi packed 30
  (decide (d ≠ (0 : Zi))) && checkZiAll16 d c0 c1 c2 u b0 b1 b2 16

private theorem checkZiAll16_sound {d c0 c1 c2 : Zi} {u b0 b1 b2 : Nat} :
    ∀ n, checkZiAll16 d c0 c1 c2 u b0 b1 b2 n = true →
      ∀ x < n, d * ziOfF5 (nibFast u x) =
        c0 * ziOfF5 (nibFast b0 x) + c1 * ziOfF5 (nibFast b1 x) + c2 * ziOfF5 (nibFast b2 x) := by
  intro n
  induction n with
  | zero => intro _ x hx; exact False.elim (Nat.not_lt_zero x hx)
  | succ k ih =>
    intro h x hx
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
    | inl hlt => exact ih h2 x hlt
    | inr heq => subst heq; exact of_decide_eq_true h1

theorem checkZiSpan3Packed_sound {u b0 b1 b2 packed : Nat}
    (h : checkZiSpan3Packed u b0 b1 b2 packed = true) :
    ∃ (d c0 c1 c2 : Zi), d ≠ 0 ∧ ∀ x : Fin 16,
      d * wordToZi u x =
        c0 * wordToZi b0 x + c1 * wordToZi b1 x + c2 * wordToZi b2 x := by
  dsimp only [checkZiSpan3Packed] at h
  obtain ⟨hd, hall⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨unpackZi packed 0, unpackZi packed 10, unpackZi packed 20, unpackZi packed 30,
          of_decide_eq_true hd, fun x => checkZiAll16_sound 16 hall x.val x.isLt⟩

-- ============================================================================
-- 4. RANGE & BLOCK-STREAMED VERIFICATION (ZERO TREE LOOKUP PER RAY!)
-- ============================================================================

def AllOk (P : Nat → Prop) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → P i

theorem AllOk_join {P : Nat → Prop} {a b c : Nat}
    (h1 : AllOk P a b) (h2 : AllOk P b c) : AllOk P a c := by
  intro i hlo hhi
  cases Nat.lt_or_ge i b with
  | inl hlt => exact h1 i hlo hlt
  | inr hge => exact h2 i hge hhi

def checkRange (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | i, k + 1 => f i && checkRange f (Nat.add i 1) k

private theorem nat_add_succ_comm (k m : Nat) : k + 1 + m = (k + m) + 1 := by omega
private theorem nat_add_assoc1 (a k : Nat) : a + 1 + k = a + (k + 1) := by omega

theorem checkRange_join {f : Nat → Bool} {a n m : Nat}
    (h1 : checkRange f a n = true) (h2 : checkRange f (a + n) m = true) :
    checkRange f a (n + m) = true := by
  induction n generalizing a with
  | zero => simpa only [Nat.zero_add, Nat.add_zero] using h2
  | succ k ih =>
    rw [nat_add_succ_comm]
    dsimp only [checkRange] at h1 ⊢
    obtain ⟨hf, hr⟩ := Bool.and_eq_true_iff.mp h1
    refine Bool.and_eq_true_iff.mpr ⟨hf, ih hr ?_⟩
    rw [nat_add_assoc1]; exact h2

theorem checkRange_get {f : Nat → Bool} {a n : Nat}
    (h : checkRange f a n = true) {i : Nat} (hlo : a ≤ i) (hhi : i < a + n) :
    f i = true := by
  induction n generalizing a with
  | zero => exact False.elim (Nat.not_lt.mpr hlo (by simpa only [Nat.add_zero] using hhi))
  | succ k ih =>
    dsimp only [checkRange] at h
    obtain ⟨hf, hr⟩ := Bool.and_eq_true_iff.mp h
    cases Nat.eq_or_lt_of_le hlo with
    | inl heq => subst heq; exact hf
    | inr hlt =>
      have hhi' : i < a + 1 + k := by rw [nat_add_assoc1]; exact hhi
      exact ih hr hlt hhi'

/-- Stream `len` consecutive 64-bit words packed inside a single `Nat` block `w`,
    starting at index `i`, shifting right by 64 bits per step (ZERO tree lookup!). -/
def checkWord64 (f : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | i, w, k + 1 =>
    f i (Nat.land w 0xffffffffffffffff) && checkWord64 f (Nat.add i 1) (Nat.shiftRight w 64) k

private theorem shiftRight_add_64 (w k : Nat) :
    Nat.shiftRight (Nat.shiftRight w (Nat.mul 64 k)) 64 =
      Nat.shiftRight w (Nat.mul 64 (Nat.add k 1)) := by
  change (w >>> (64 * k)) >>> 64 = w >>> (64 * (k + 1))
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have h : 64 * k + 64 = 64 * (k + 1) := by omega
  rw [h]

private theorem checkWord64_get_aux {f : Nat → Nat → Bool} {blk : Nat} :
    ∀ len off base,
      checkWord64 f base (Nat.shiftRight blk (Nat.mul 64 off)) len = true →
      ∀ j < len,
        f (base + j) (Nat.land (Nat.shiftRight blk (Nat.mul 64 (off + j))) 0xffffffffffffffff) = true := by
  intro len
  induction len with
  | zero => intro _ _ _ j hj; exact False.elim (Nat.not_lt_zero j hj)
  | succ k ih =>
    intro off base h j hj
    dsimp only [checkWord64] at h
    obtain ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp h
    cases j with
    | zero => simpa only [Nat.add_zero] using h0
    | succ j' =>
      rw [shiftRight_add_64] at hrest
      have hs := ih (off + 1) (base + 1) hrest j' (Nat.lt_of_succ_lt_succ hj)
      have hb : base + 1 + j' = base + (j' + 1) := by omega
      have ho : off + 1 + j' = off + (j' + 1) := by omega
      rwa [hb, ho] at hs

/-- Lift a single 64-entry packed-block check directly to `AllOk` over `getBlk (i / 64)`. -/
theorem checkWord64_allOk {f : Nat → Nat → Bool} {getBlk : Nat → Nat}
    {b off len : Nat} (hbound : off + len ≤ 64)
    (h : checkWord64 f (64 * b + off) (Nat.shiftRight (getBlk b) (Nat.mul 64 off)) len = true) :
    AllOk (fun i => f i (Nat.land (Nat.shiftRight (getBlk (Nat.div i 64)) (Nat.mul 64 (Nat.mod i 64))) 0xffffffffffffffff) = true)
      (64 * b + off) (64 * b + off + len) := by
  intro i hlo hhi
  have hj : i - (64 * b + off) < len := by omega
  have hget := checkWord64_get_aux len off (64 * b + off) h (i - (64 * b + off)) hj
  have hi_eq : 64 * b + off + (i - (64 * b + off)) = i := by omega
  have hdiv : Nat.div i 64 = b := by change i / 64 = b; omega
  have hmod : Nat.mod i 64 = off + (i - (64 * b + off)) := by change i % 64 = _; omega
  rw [hi_eq] at hget
  rw [hdiv, hmod]
  exact hget

/-- Stream up to `fuel` consecutive 64-entry blocks in one `:= rfl` chunk (pure structural recursion, zero WF overhead!). -/
def checkBlocks (f : Nat → Nat → Bool) (getBlk : Nat → Nat) : Nat → Nat → Nat → Bool
  | 0, _, n => Nat.beq n 0
  | fuel + 1, i, n =>
    if Nat.beq n 0 then true
    else
      let b := Nat.div i 64
      let off := Nat.mod i 64
      let avail := Nat.sub 64 off
      let take := minNat n avail
      checkWord64 f i (Nat.shiftRight (getBlk b) (Nat.mul 64 off)) take &&
      checkBlocks f getBlk fuel (Nat.add i take) (Nat.sub n take)

theorem checkBlocks_allOk {f : Nat → Nat → Bool} {getBlk : Nat → Nat} :
    ∀ fuel i n,
      checkBlocks f getBlk fuel i n = true →
      AllOk (fun j => f j (Nat.land (Nat.shiftRight (getBlk (Nat.div j 64)) (Nat.mul 64 (Nat.mod j 64))) 0xffffffffffffffff) = true)
        i (i + n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i n h j hlo hhi
    have hn : n = 0 := Nat.eq_of_beq_eq_true h
    omega
  | succ k ih =>
    intro i n h
    dsimp only [checkBlocks] at h
    cases hn : Nat.beq n 0 with
    | true =>
      have hn0 : n = 0 := Nat.eq_of_beq_eq_true hn
      intro j hlo hhi; omega
    | false =>
      simp only [hn, Bool.false_eq_true, ite_false] at h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      let b := i / 64
      let off := i % 64
      let avail := 64 - off
      let take := minNat n avail
      have hoff : off < 64 := Nat.mod_lt i (by decide)
      have htake_le_n : take ≤ n := by
        dsimp only [take, minNat]
        cases hle : Nat.ble n avail with
        | true => exact Nat.le_refl _
        | false =>
          have hgt : avail < n := Nat.lt_of_not_le (fun hle' => by rw [Nat.ble_eq.mpr hle'] at hle; cases hle)
          exact Nat.le_of_lt hgt
      have htake_le_av : take ≤ avail := by
        dsimp only [take, minNat]
        cases hle : Nat.ble n avail with
        | true => exact Nat.ble_eq.mp hle
        | false => exact Nat.le_refl _
      have hi_decomp : 64 * b + off = i := by dsimp only [b, off]; omega
      have hbound : off + take ≤ 64 := by dsimp only [avail] at htake_le_av; omega
      have h1' : checkWord64 f (64 * b + off) (Nat.shiftRight (getBlk b) (Nat.mul 64 off)) take = true := by
        change checkWord64 f (64 * b + off) (Nat.shiftRight (getBlk b) (Nat.mul 64 off)) take = true
        rw [hi_decomp]; exact h1
      have ha1 := checkWord64_allOk (f := f) (getBlk := getBlk) hbound h1'
      rw [hi_decomp] at ha1
      have ha2 := ih (i + take) (n - take) h2
      have hsum : i + take + (n - take) = i + n := by omega
      rw [hsum] at ha2
      exact AllOk_join ha1 ha2

/-- Also verify a `List Nat` slice against a checker `f : Nat → Nat → Bool` (for `ChartMapVerify`). -/
def checkListAt (f : Nat → Nat → Bool) : Nat → List Nat → Bool
  | _, [] => true
  | i, x :: xs => f i x && checkListAt f (Nat.add i 1) xs

theorem checkListAt_append {f : Nat → Nat → Bool} {i : Nat} {xs ys : List Nat}
    (hx : checkListAt f i xs = true) (hy : checkListAt f (i + xs.length) ys = true) :
    checkListAt f i (xs ++ ys) = true := by
  induction xs generalizing i with
  | nil => simpa only [List.nil_append, List.length_nil, Nat.add_zero] using hy
  | cons x xs ih =>
    dsimp only [checkListAt] at hx ⊢
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hx
    refine Bool.and_eq_true_iff.mpr ⟨h1, ih h2 ?_⟩
    have hidx : Nat.add i 1 + xs.length = i + (x :: xs).length := by
      change i + 1 + xs.length = i + (xs.length + 1); omega
    rwa [hidx]

theorem checkListAt_get {f : Nat → Nat → Bool} {i : Nat} {xs : List Nat}
    (h : checkListAt f i xs = true) {j x : Nat} (hj : xs[j]? = some x) :
    f (i + j) x = true := by
  induction xs generalizing i j with
  | nil => simp at hj
  | cons y ys ih =>
    dsimp only [checkListAt] at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    cases j with
    | zero =>
      have hyx : y = x := Option.some.inj hj
      subst hyx; simpa only [Nat.add_zero] using h1
    | succ j' =>
      have hrec := ih h2 hj
      have hidx : Nat.add i 1 + j' = i + (j' + 1) := by
        change i + 1 + j' = i + (j' + 1); omega
      rwa [hidx] at hrec

-- ============================================================================
-- 5. CONSTRUCTIVE SEQUENTIAL ELIMINATION: 4 VECTORS IN A 3D Z[i]-SPAN
-- ============================================================================

private theorem zi_mul_ne_zero {a b : Zi} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  rcases Zi.mul_eq_zero_iff a b hab with h | h
  · exact ha h
  · exact hb h

private theorem zi_neg_ne_zero {a : Zi} (ha : a ≠ 0) : -a ≠ 0 := by
  intro h
  cases a with | mk a1 a2 =>
  have h1 : -a1 = 0 ∧ -a2 = 0 := by
    injection h with hr hi; exact ⟨hr, hi⟩
  exact ha (by change (⟨a1, a2⟩ : Zi) = ⟨0, 0⟩; congr 1 <;> omega)

private theorem zi_neg_add (a b : Zi) : -(a + b) = (-a) + (-b) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  change (⟨-(a1 + b1), -(a2 + b2)⟩ : Zi) = ⟨-a1 + -b1, -a2 + -b2⟩; congr 1 <;> omega

private theorem zi_elim1_eq (a1 a2 d1 d2 u1 u2 b0 : Zi)
    (h1 : d1 * u1 = a1 * b0) (h2 : d2 * u2 = a2 * b0) :
    (a2 * d1) * u1 + (-(a1 * d2)) * u2 = 0 := by
  rw [Zi.mul_assoc, h1, Zi.neg_mul, Zi.mul_assoc, h2,
      ← Zi.mul_assoc, Zi.mul_comm a2 a1, Zi.mul_assoc, Zi.add_neg_self]

private theorem two_in_span1_dep {N : Nat}
    (u1 u2 B0 : Fin N → Zi) (d1 d2 a1 a2 : Zi) (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0)
    (h1 : ∀ x, d1 * u1 x = a1 * B0 x)
    (h2 : ∀ x, d2 * u2 x = a2 * B0 x) :
    ∃ k1 k2 : Zi, (k1 ≠ 0 ∨ k2 ≠ 0) ∧ ∀ x, k1 * u1 x + k2 * u2 x = 0 := by
  cases decEq a1 0 with
  | isTrue ha1 =>
    refine ⟨d1, 0, Or.inl hd1, fun x => ?_⟩
    rw [h1 x, ha1, Zi.zero_mul, Zi.zero_mul, Zi.add_zero]
  | isFalse ha1 =>
    refine ⟨a2 * d1, -(a1 * d2), Or.inr (zi_neg_ne_zero (zi_mul_ne_zero ha1 hd2)), fun x => ?_⟩
    exact zi_elim1_eq a1 a2 d1 d2 (u1 x) (u2 x) (B0 x) (h1 x) (h2 x)

private theorem zi_mk_eq {a b : Zi} (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by
  cases a; cases b; dsimp at hr hi; subst hr; subst hi; rfl
private theorem zi_re_add (a b : Zi) : (a + b).re = a.re + b.re := rfl
private theorem zi_im_add (a b : Zi) : (a + b).im = a.im + b.im := rfl

private theorem zi_rg4a (x0 x1 y0 y1 : Zi) : (x0 + x1) + (y0 + y1) = (x0 + y0) + (x1 + y1) :=
  zi_mk_eq (by simp only [zi_re_add]; omega) (by simp only [zi_im_add]; omega)

private theorem zi_rg4b (p1 p2 q2 q3 : Zi) : (p1 + p2) + q2 + q3 = (q2 + p1) + (q3 + p2) :=
  zi_mk_eq (by simp only [zi_re_add]; omega) (by simp only [zi_im_add]; omega)

private theorem zi_rg4c (q1 p1 p3 q3 : Zi) : q1 + (p1 + p3) + q3 = (q1 + p1) + (q3 + p3) :=
  zi_mk_eq (by simp only [zi_re_add]; omega) (by simp only [zi_im_add]; omega)

private theorem zi_rg6a (x0 x1 x2 y0 y1 y2 : Zi) :
    (x0 + x1 + x2) + (y0 + y1 + y2) = (x0 + y0) + (x1 + y1) + (x2 + y2) :=
  zi_mk_eq (by simp only [zi_re_add]; omega) (by simp only [zi_im_add]; omega)

private theorem zi_rg6b (p1 p2 p3 q2 q3 q4 : Zi) :
    ((p1 + p2 + p3) + q2 + q3 + q4) = ((q2 + p1) + (q3 + p2) + (q4 + p3)) :=
  zi_mk_eq (by simp only [zi_re_add]; omega) (by simp only [zi_im_add]; omega)

private theorem zi_sw4 (p q r s : Zi) : p + q + r + s = r + p + q + s :=
  zi_mk_eq (by simp only [zi_re_add]; omega) (by simp only [zi_im_add]; omega)

private theorem zi_elim2_step (p q a b c d u v b0 b1 : Zi)
    (h1 : p * u = a * b0 + b * b1) (h2 : q * v = c * b0 + d * b1) :
    (b * q) * v + (-(d * p)) * u = (b * c - d * a) * b0 := by
  rw [Zi.mul_assoc, h2, Zi.neg_mul, Zi.mul_assoc, h1]
  rw [Zi.mul_add, Zi.mul_add, zi_neg_add]
  have hz : b * (d * b1) + -(d * (b * b1)) = 0 := by
    rw [← Zi.mul_assoc, ← Zi.mul_assoc, Zi.mul_comm d b, Zi.add_neg_self]
  have h0 : b * (c * b0) + -(d * (a * b0)) = (b * c - d * a) * b0 := by
    rw [← Zi.mul_assoc, ← Zi.mul_assoc, ← Zi.neg_mul, ← Zi.add_mul, ← Zi.sub_eq_add_neg]
  rw [zi_rg4a, h0, hz, Zi.add_zero]

private theorem three_in_span2_dep {N : Nat}
    (u1 u2 u3 B0 B1 : Fin N → Zi) (d1 d2 d3 a1 b1 a2 b2 a3 b3 : Zi)
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hd3 : d3 ≠ 0)
    (h1 : ∀ x, d1 * u1 x = a1 * B0 x + b1 * B1 x)
    (h2 : ∀ x, d2 * u2 x = a2 * B0 x + b2 * B1 x)
    (h3 : ∀ x, d3 * u3 x = a3 * B0 x + b3 * B1 x) :
    ∃ k1 k2 k3 : Zi, (k1 ≠ 0 ∨ k2 ≠ 0 ∨ k3 ≠ 0) ∧
      ∀ x, k1 * u1 x + k2 * u2 x + k3 * u3 x = 0 := by
  cases decEq b1 0 with
  | isFalse hb1 =>
    let w2 : Fin N → Zi := fun x => (b1 * d2) * u2 x + (-(b2 * d1)) * u1 x
    let w3 : Fin N → Zi := fun x => (b1 * d3) * u3 x + (-(b3 * d1)) * u1 x
    have hw2 : ∀ x, (1 : Zi) * w2 x = (b1 * a2 - b2 * a1) * B0 x := fun x => by
      rw [Zi.one_mul]; exact zi_elim2_step d1 d2 a1 b1 a2 b2 (u1 x) (u2 x) (B0 x) (B1 x) (h1 x) (h2 x)
    have hw3 : ∀ x, (1 : Zi) * w3 x = (b1 * a3 - b3 * a1) * B0 x := fun x => by
      rw [Zi.one_mul]; exact zi_elim2_step d1 d3 a1 b1 a3 b3 (u1 x) (u3 x) (B0 x) (B1 x) (h1 x) (h3 x)
    have h1ne : (1 : Zi) ≠ 0 := by decide
    obtain ⟨m2, m3, hm, hrel⟩ := two_in_span1_dep w2 w3 B0 1 1 _ _ h1ne h1ne hw2 hw3
    refine ⟨m2 * (-(b2 * d1)) + m3 * (-(b3 * d1)), m2 * (b1 * d2), m3 * (b1 * d3), ?_, fun x => ?_⟩
    · rcases hm with hm2 | hm3
      · exact Or.inr (Or.inl (zi_mul_ne_zero hm2 (zi_mul_ne_zero hb1 hd2)))
      · exact Or.inr (Or.inr (zi_mul_ne_zero hm3 (zi_mul_ne_zero hb1 hd3)))
    · have hr := hrel x
      dsimp only [w2, w3] at hr
      rw [Zi.mul_add, Zi.mul_add] at hr
      have ma : ∀ a b c : Zi, a * (b * c) = (a * b) * c := fun a b c => (Zi.mul_assoc a b c).symm
      rw [ma m2 (b1 * d2), ma m2 (-(b2 * d1)), ma m3 (b1 * d3), ma m3 (-(b3 * d1))] at hr
      rw [Zi.add_mul, zi_rg4b]; exact hr
  | isTrue hb1 =>
    cases decEq b2 0 with
    | isTrue hb2 =>
      have h1' : ∀ x, d1 * u1 x = a1 * B0 x := fun x => by
        rw [h1 x, hb1, Zi.zero_mul, Zi.add_zero]
      have h2' : ∀ x, d2 * u2 x = a2 * B0 x := fun x => by
        rw [h2 x, hb2, Zi.zero_mul, Zi.add_zero]
      obtain ⟨k1, k2, hk, hrel⟩ := two_in_span1_dep u1 u2 B0 d1 d2 a1 a2 hd1 hd2 h1' h2'
      refine ⟨k1, k2, 0, ?_, fun x => ?_⟩
      · rcases hk with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
      · rw [Zi.zero_mul, Zi.add_zero]; exact hrel x
    | isFalse hb2 =>
      let w1 : Fin N → Zi := fun x => (b2 * d1) * u1 x + (-(b1 * d2)) * u2 x
      let w3 : Fin N → Zi := fun x => (b2 * d3) * u3 x + (-(b3 * d2)) * u2 x
      have hw1 : ∀ x, (1 : Zi) * w1 x = (b2 * a1 - b1 * a2) * B0 x := fun x => by
        rw [Zi.one_mul]; exact zi_elim2_step d2 d1 a2 b2 a1 b1 (u2 x) (u1 x) (B0 x) (B1 x) (h2 x) (h1 x)
      have hw3 : ∀ x, (1 : Zi) * w3 x = (b2 * a3 - b3 * a2) * B0 x := fun x => by
        rw [Zi.one_mul]; exact zi_elim2_step d2 d3 a2 b2 a3 b3 (u2 x) (u3 x) (B0 x) (B1 x) (h2 x) (h3 x)
      have h1ne : (1 : Zi) ≠ 0 := by decide
      obtain ⟨m1, m3, hm, hrel⟩ := two_in_span1_dep w1 w3 B0 1 1 _ _ h1ne h1ne hw1 hw3
      refine ⟨m1 * (b2 * d1), m1 * (-(b1 * d2)) + m3 * (-(b3 * d2)), m3 * (b2 * d3), ?_, fun x => ?_⟩
      · rcases hm with hm1 | hm3
        · exact Or.inl (zi_mul_ne_zero hm1 (zi_mul_ne_zero hb2 hd1))
        · exact Or.inr (Or.inr (zi_mul_ne_zero hm3 (zi_mul_ne_zero hb2 hd3)))
      · have hr := hrel x
        dsimp only [w1, w3] at hr
        rw [Zi.mul_add, Zi.mul_add] at hr
        have ma : ∀ a b c : Zi, a * (b * c) = (a * b) * c := fun a b c => (Zi.mul_assoc a b c).symm
        rw [ma m1 (b2 * d1), ma m1 (-(b1 * d2)), ma m3 (b2 * d3), ma m3 (-(b3 * d2))] at hr
        rw [Zi.add_mul, zi_rg4c]; exact hr

private theorem zi_elim3_step (p q a0 a1 a2 c0 c1 c2 u v b0 b1 b2 : Zi)
    (h1 : p * u = a0 * b0 + a1 * b1 + a2 * b2)
    (h2 : q * v = c0 * b0 + c1 * b1 + c2 * b2) :
    (a2 * q) * v + (-(c2 * p)) * u = (a2 * c0 - c2 * a0) * b0 + (a2 * c1 - c2 * a1) * b1 := by
  rw [Zi.mul_assoc, h2, Zi.neg_mul, Zi.mul_assoc, h1]
  rw [Zi.mul_add, Zi.mul_add, Zi.mul_add, Zi.mul_add, zi_neg_add, zi_neg_add]
  have hz : a2 * (c2 * b2) + -(c2 * (a2 * b2)) = 0 := by
    rw [← Zi.mul_assoc, ← Zi.mul_assoc, Zi.mul_comm c2 a2, Zi.add_neg_self]
  have h0 : a2 * (c0 * b0) + -(c2 * (a0 * b0)) = (a2 * c0 - c2 * a0) * b0 := by
    rw [← Zi.mul_assoc, ← Zi.mul_assoc, ← Zi.neg_mul, ← Zi.add_mul, ← Zi.sub_eq_add_neg]
  have h1e : a2 * (c1 * b1) + -(c2 * (a1 * b1)) = (a2 * c1 - c2 * a1) * b1 := by
    rw [← Zi.mul_assoc, ← Zi.mul_assoc, ← Zi.neg_mul, ← Zi.add_mul, ← Zi.sub_eq_add_neg]
  rw [zi_rg6a, h0, h1e, hz, Zi.add_zero]

private theorem four_in_span3_piv {N : Nat}
    (u1 u2 u3 u4 B0 B1 B2 : Fin N → Zi)
    (d1 d2 d3 d4 : Zi) (_hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hd3 : d3 ≠ 0) (hd4 : d4 ≠ 0)
    (a10 a11 a12 a20 a21 a22 a30 a31 a32 a40 a41 a42 : Zi)
    (hc1 : a12 ≠ 0)
    (h1 : ∀ x, d1 * u1 x = a10 * B0 x + a11 * B1 x + a12 * B2 x)
    (h2 : ∀ x, d2 * u2 x = a20 * B0 x + a21 * B1 x + a22 * B2 x)
    (h3 : ∀ x, d3 * u3 x = a30 * B0 x + a31 * B1 x + a32 * B2 x)
    (h4 : ∀ x, d4 * u4 x = a40 * B0 x + a41 * B1 x + a42 * B2 x) :
    ∃ k1 k2 k3 k4 : Zi, (k1 ≠ 0 ∨ k2 ≠ 0 ∨ k3 ≠ 0 ∨ k4 ≠ 0) ∧
      ∀ x, k1 * u1 x + k2 * u2 x + k3 * u3 x + k4 * u4 x = 0 := by
  let w2 : Fin N → Zi := fun x => (a12 * d2) * u2 x + (-(a22 * d1)) * u1 x
  let w3 : Fin N → Zi := fun x => (a12 * d3) * u3 x + (-(a32 * d1)) * u1 x
  let w4 : Fin N → Zi := fun x => (a12 * d4) * u4 x + (-(a42 * d1)) * u1 x
  have hw2 : ∀ x, (1 : Zi) * w2 x = (a12 * a20 - a22 * a10) * B0 x + (a12 * a21 - a22 * a11) * B1 x := fun x => by
    rw [Zi.one_mul]; exact zi_elim3_step d1 d2 a10 a11 a12 a20 a21 a22 (u1 x) (u2 x) (B0 x) (B1 x) (B2 x) (h1 x) (h2 x)
  have hw3 : ∀ x, (1 : Zi) * w3 x = (a12 * a30 - a32 * a10) * B0 x + (a12 * a31 - a32 * a11) * B1 x := fun x => by
    rw [Zi.one_mul]; exact zi_elim3_step d1 d3 a10 a11 a12 a30 a31 a32 (u1 x) (u3 x) (B0 x) (B1 x) (B2 x) (h1 x) (h3 x)
  have hw4 : ∀ x, (1 : Zi) * w4 x = (a12 * a40 - a42 * a10) * B0 x + (a12 * a41 - a42 * a11) * B1 x := fun x => by
    rw [Zi.one_mul]; exact zi_elim3_step d1 d4 a10 a11 a12 a40 a41 a42 (u1 x) (u4 x) (B0 x) (B1 x) (B2 x) (h1 x) (h4 x)
  have h1ne : (1 : Zi) ≠ 0 := by decide
  obtain ⟨m2, m3, m4, hm, hrel⟩ := three_in_span2_dep w2 w3 w4 B0 B1 1 1 1 _ _ _ _ _ _ h1ne h1ne h1ne hw2 hw3 hw4
  refine ⟨m2 * (-(a22 * d1)) + m3 * (-(a32 * d1)) + m4 * (-(a42 * d1)),
          m2 * (a12 * d2), m3 * (a12 * d3), m4 * (a12 * d4), ?_, fun x => ?_⟩
  · rcases hm with hm2 | hm3 | hm4
    · exact Or.inr (Or.inl (zi_mul_ne_zero hm2 (zi_mul_ne_zero hc1 hd2)))
    · exact Or.inr (Or.inr (Or.inl (zi_mul_ne_zero hm3 (zi_mul_ne_zero hc1 hd3))))
    · exact Or.inr (Or.inr (Or.inr (zi_mul_ne_zero hm4 (zi_mul_ne_zero hc1 hd4))))
  · have hr := hrel x
    dsimp only [w2, w3, w4] at hr
    rw [Zi.mul_add, Zi.mul_add, Zi.mul_add] at hr
    have ma : ∀ a b c : Zi, a * (b * c) = (a * b) * c := fun a b c => (Zi.mul_assoc a b c).symm
    rw [ma m2 (a12 * d2), ma m2 (-(a22 * d1)),
        ma m3 (a12 * d3), ma m3 (-(a32 * d1)),
        ma m4 (a12 * d4), ma m4 (-(a42 * d1))] at hr
    rw [Zi.add_mul, Zi.add_mul, zi_rg6b]; exact hr

/-- Constructive linear dependence of 4 vectors inside a 3-dimensional Z[i]-span (`0 Classical.choice`). -/
theorem four_in_span3_dependent {N : Nat}
    (u1 u2 u3 u4 B0 B1 B2 : Fin N → Zi)
    (d1 d2 d3 d4 : Zi) (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hd3 : d3 ≠ 0) (hd4 : d4 ≠ 0)
    (a10 a11 a12 a20 a21 a22 a30 a31 a32 a40 a41 a42 : Zi)
    (h1 : ∀ x, d1 * u1 x = a10 * B0 x + a11 * B1 x + a12 * B2 x)
    (h2 : ∀ x, d2 * u2 x = a20 * B0 x + a21 * B1 x + a22 * B2 x)
    (h3 : ∀ x, d3 * u3 x = a30 * B0 x + a31 * B1 x + a32 * B2 x)
    (h4 : ∀ x, d4 * u4 x = a40 * B0 x + a41 * B1 x + a42 * B2 x) :
    ∃ k1 k2 k3 k4 : Zi, (k1 ≠ 0 ∨ k2 ≠ 0 ∨ k3 ≠ 0 ∨ k4 ≠ 0) ∧
      ∀ x, k1 * u1 x + k2 * u2 x + k3 * u3 x + k4 * u4 x = 0 := by
  cases decEq a12 0 with
  | isFalse hc1 =>
    exact four_in_span3_piv u1 u2 u3 u4 B0 B1 B2 d1 d2 d3 d4 hd1 hd2 hd3 hd4
      a10 a11 a12 a20 a21 a22 a30 a31 a32 a40 a41 a42 hc1 h1 h2 h3 h4
  | isTrue hc1 =>
    cases decEq a22 0 with
    | isFalse hc2 =>
      obtain ⟨k2, k1, k3, k4, hk, hr⟩ :=
        four_in_span3_piv u2 u1 u3 u4 B0 B1 B2 d2 d1 d3 d4 hd2 hd1 hd3 hd4
          a20 a21 a22 a10 a11 a12 a30 a31 a32 a40 a41 a42 hc2 h2 h1 h3 h4
      refine ⟨k1, k2, k3, k4, ?_, fun x => ?_⟩
      · rcases hk with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · have hx := hr x
        rw [Zi.add_comm (k2 * u2 x)] at hx; exact hx
    | isTrue hc2 =>
      cases decEq a32 0 with
      | isFalse hc3 =>
        obtain ⟨k3, k1, k2, k4, hk, hr⟩ :=
          four_in_span3_piv u3 u1 u2 u4 B0 B1 B2 d3 d1 d2 d4 hd3 hd1 hd2 hd4
            a30 a31 a32 a10 a11 a12 a20 a21 a22 a40 a41 a42 hc3 h3 h1 h2 h4
        refine ⟨k1, k2, k3, k4, ?_, fun x => ?_⟩
        · rcases hk with h | h | h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
        · have hx := hr x
          rw [zi_sw4]; exact hx
      | isTrue hc3 =>
        have h1' : ∀ x, d1 * u1 x = a10 * B0 x + a11 * B1 x := fun x => by
          rw [h1 x, hc1, Zi.zero_mul, Zi.add_zero]
        have h2' : ∀ x, d2 * u2 x = a20 * B0 x + a21 * B1 x := fun x => by
          rw [h2 x, hc2, Zi.zero_mul, Zi.add_zero]
        have h3' : ∀ x, d3 * u3 x = a30 * B0 x + a31 * B1 x := fun x => by
          rw [h3 x, hc3, Zi.zero_mul, Zi.add_zero]
        obtain ⟨k1, k2, k3, hk, hr⟩ :=
          three_in_span2_dep u1 u2 u3 B0 B1 d1 d2 d3 a10 a11 a20 a21 a30 a31 hd1 hd2 hd3 h1' h2' h3'
        refine ⟨k1, k2, k3, 0, ?_, fun x => ?_⟩
        · rcases hk with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · rw [Zi.zero_mul, Zi.add_zero]; exact hr x

/-- Also export `three_in_span2_dependent` for 5-qubit rank-2 pencils! -/
theorem three_in_span2_dependent {N : Nat}
    (u1 u2 u3 B0 B1 : Fin N → Zi)
    (d1 d2 d3 a1 b1 a2 b2 a3 b3 : Zi)
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hd3 : d3 ≠ 0)
    (h1 : ∀ x, d1 * u1 x = a1 * B0 x + b1 * B1 x)
    (h2 : ∀ x, d2 * u2 x = a2 * B0 x + b2 * B1 x)
    (h3 : ∀ x, d3 * u3 x = a3 * B0 x + b3 * B1 x) :
    ∃ k1 k2 k3 : Zi, (k1 ≠ 0 ∨ k2 ≠ 0 ∨ k3 ≠ 0) ∧
      ∀ x, k1 * u1 x + k2 * u2 x + k3 * u3 x = 0 :=
  three_in_span2_dep u1 u2 u3 B0 B1 d1 d2 d3 a1 b1 a2 b2 a3 b3 hd1 hd2 hd3 h1 h2 h3

end Wirkung.StabilizerRankT5.Peel
