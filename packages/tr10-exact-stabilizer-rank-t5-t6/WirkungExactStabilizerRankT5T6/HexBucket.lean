import WirkungExactStabilizerRankT5T6.Core
import WirkungExactStabilizerRankT5T6.Galois65537
import WirkungExactStabilizerRankT5T6.QuotientDual
import WirkungExactStabilizerRankT5T6.LinearBucket

/-!
# Bit-Packed `HexCert` Dual-Bucket Certificate Engine over `F_65537`

GMP-packed `O(|C|)` certificate checker for `QuotientDual` + `LinearBucket`
with `q = 2` quotient coordinates:
- Vectors of length `N` over `F_65537` are packed at 17 bits/coordinate (`2^17 = 131072 > 65537`).
- Each candidate vector is sliced to `N * 17` bits ONCE per candidate before `dotHex`,
  so `dotHexGo` shifts only small `N * 17`-bit integers with constant shift `17`.
- All per-bucket counts are computed in a single `O(|C|)` pass via a base-4096 GMP histogram
  (`histGo`, supporting any `nC < 4096`).
- All arithmetic inside `checkHexCert` uses direct `Nat.*` primitives (`Nat.add`, `Nat.mul`,
  `Nat.mod`, `Nat.land`, `Nat.shiftRight`, `Nat.shiftLeft`, `Nat.beq`, `Nat.blt`) so
  certificates reduce to `true` via `rfl` with zero typeclass overhead and zero `Array.getD`.
-/

namespace Wirkung.ExactStabilizerRankT5T6.HexBucket

open Wirkung.ExactStabilizerRankT5T6
open Wirkung.ExactStabilizerRankT5T6.Galois65537
open Wirkung.ExactStabilizerRankT5T6.QuotientDual
open Wirkung.ExactStabilizerRankT5T6.LinearBucket

/-! ### Bit-Packed Primitives -/

/-- Packed inner product accumulator modulo `65537` (`17` bits/coord, constant shift `17`). -/
def dotHexGo (n acc u v : Nat) : Nat :=
  match n with
  | 0 => acc
  | k + 1 =>
    dotHexGo k
      (Nat.add acc (Nat.mul (Nat.land u 0x1ffff) (Nat.land v 0x1ffff)))
      (Nat.shiftRight u 17) (Nat.shiftRight v 17)

/-- Packed inner product modulo `65537` of two `N`-coordinate vectors. -/
def dotHex (N u v : Nat) : Nat :=
  Nat.mod (dotHexGo N 0 u v) 65537

/-- Unpack coordinate `x` of a 17-bit-packed vector. -/
def toVecF {N : Nat} (u : Nat) : Fin N → Nat :=
  fun x => (u >>> (x.val * 17)) &&& 0x1ffff

/-- Extract `i`-th packed slice of width `stride` masked by `mask`. -/
def sliceAt (x stride mask i : Nat) : Nat :=
  (x >>> (i * stride)) &&& mask

/-- Extract 12-bit histogram lane `b` (`0..4095`). -/
def histLane (h b : Nat) : Nat :=
  (h >>> (b * 12)) &&& 0xfff

/-- Packed `HexCert` (`q = 2` quotient coordinates).
    - `assign`: 30 bits/cand (`bid : 11`, `t0 : 1`, `inv : 17`, pad `1`).
    - `keys`: 34 bits/bucket (`k0 + (k1 <<< 17)`), strictly increasing.
    - `bmap`: 12 bits/bucket (`0` = light bucket; `h + 1` = heavy dual index `h`).
    - `heavy`: `nH` packed `N`-vectors (`N * 17` bits each). -/
structure HexCert where
  nB : Nat
  nH : Nat
  L : Nat
  U : Nat
  wZero : Nat
  keys : Nat
  bmap : Nat
  heavy : Nat
  assign : Nat

/-- Single-pass `O(|C|)` base-4096 bucket histogram (`nC < 4096`). -/
def histGo (n assign acc : Nat) : Nat :=
  match n with
  | 0 => acc
  | k + 1 =>
    let bid := Nat.land assign 0x7ff
    histGo k (Nat.shiftRight assign 30) (Nat.add acc (Nat.shiftLeft 1 (Nat.mul bid 12)))

/-- Strict ascending check on `nB` packed 34-bit bucket keys. -/
def sortedKeysGo (n keys prev : Nat) : Bool :=
  match n with
  | 0 => true
  | k + 1 =>
    let cur := Nat.land keys 0x3ffffffff
    if Nat.blt prev cur then
      sortedKeysGo k (Nat.shiftRight keys 34) cur
    else false

def sortedKeys (nB keys : Nat) : Bool :=
  match nB with
  | 0 => true
  | 1 => true
  | k + 2 =>
    sortedKeysGo (k + 1) (Nat.shiftRight keys 34) (Nat.land keys 0x3ffffffff)

/-- Check every bucket `b ∈ [0, nB)`: heavy dual non-orth to `(EF, OF)`, or light count `< m + 1`. -/
def checkBucketsGo (N vecBits maskV m nB b bmap heavy hist zeroCnt EF OF : Nat) : Bool :=
  match nB with
  | 0 => true
  | k + 1 =>
    let h1 := Nat.land bmap 0xfff
    let ok :=
      if Nat.beq h1 0 then
        let bCnt := Nat.land (Nat.shiftRight hist (Nat.mul (Nat.add b 1) 12)) 0xfff
        Nat.blt (Nat.add zeroCnt bCnt) (Nat.add m 1)
      else
        let wb := Nat.land (Nat.shiftRight heavy (Nat.mul (Nat.sub h1 1) vecBits)) maskV
        (Bool.not (Nat.beq (dotHex N wb EF) 0)) || (Bool.not (Nat.beq (dotHex N wb OF) 0))
    ok && checkBucketsGo N vecBits maskV m k (Nat.add b 1) (Nat.shiftRight bmap 12) heavy hist zeroCnt EF OF

/-- Check all `nH` heavy dual vectors orthogonal to `v` (`v` already masked to `vecBits`). -/
def checkAllHeavyZero (N vecBits maskV nH heavy v : Nat) : Bool :=
  match nH with
  | 0 => true
  | k + 1 =>
    let wb := Nat.land heavy maskV
    Nat.beq (dotHex N wb v) 0 &&
    checkAllHeavyZero N vecBits maskV k (Nat.shiftRight heavy vecBits) v

/-- Check row `i` of `L * B == I_m`. -/
def checkLBRow (N vecBits maskV m i rem j li Bcur : Nat) : Bool :=
  match rem with
  | 0 => true
  | r + 1 =>
    let bj := Nat.land Bcur maskV
    let target := if Nat.beq i j then 1 else 0
    Nat.beq (dotHex N li bj) target &&
    checkLBRow N vecBits maskV m i r (Nat.add j 1) li (Nat.shiftRight Bcur vecBits)

/-- Check `L * B == I_m` over all `m` rows. -/
def checkLBGo (N vecBits maskV m rem i Lcur B : Nat) : Bool :=
  match rem with
  | 0 => true
  | r + 1 =>
    let li := Nat.land Lcur maskV
    checkLBRow N vecBits maskV m i m 0 li B &&
    checkLBGo N vecBits maskV m r (Nat.add i 1) (Nat.shiftRight Lcur vecBits) B

/-- Check `U0 · B_j == 0` and `U1 · B_j == 0` over all `m` columns of `B`. -/
def checkUBGo (N vecBits maskV rem U0 U1 Bcur : Nat) : Bool :=
  match rem with
  | 0 => true
  | r + 1 =>
    let bj := Nat.land Bcur maskV
    Nat.beq (dotHex N U0 bj) 0 &&
    Nat.beq (dotHex N U1 bj) 0 &&
    checkUBGo N vecBits maskV r U0 U1 (Nat.shiftRight Bcur vecBits)

/-- Single-pass `O(|C|)` candidate verification (`v` sliced ONCE per candidate!). -/
def checkCandsHexGo (N vecBits maskV nC cands assign U0 U1 wZero nB nH keys bmap heavy : Nat) : Bool :=
  match nC with
  | 0 => true
  | k + 1 =>
    let v := Nat.land cands maskV
    let word := Nat.land assign 0x3fffffff
    let bid := Nat.land word 0x7ff
    let t0 := Nat.land (Nat.shiftRight word 11) 1
    let inv := Nat.land (Nat.shiftRight word 12) 0x1ffff
    let u0 := dotHex N U0 v
    let u1 := dotHex N U1 v
    let ok :=
      if Nat.beq bid 0 then
        Nat.beq u0 0 && Nat.beq u1 0 &&
        Nat.beq (dotHex N wZero v) 0 &&
        checkAllHeavyZero N vecBits maskV nH heavy v
      else
        let b := Nat.sub bid 1
        Nat.blt b nB &&
        (if Nat.beq t0 0 then
           Nat.beq (Nat.mod (Nat.mul u0 inv) 65537) 1
         else
           Nat.beq u0 0 && Nat.beq (Nat.mod (Nat.mul u1 inv) 65537) 1) &&
        let key := Nat.land (Nat.shiftRight keys (Nat.mul b 34)) 0x3ffffffff
        let k0 := Nat.mod (Nat.mul u0 inv) 65537
        let k1 := Nat.mod (Nat.mul u1 inv) 65537
        Nat.beq (Nat.add k0 (Nat.shiftLeft k1 17)) key &&
        let h1 := Nat.land (Nat.shiftRight bmap (Nat.mul b 12)) 0xfff
        if Nat.beq h1 0 then true
        else
          Nat.blt (Nat.sub h1 1) nH &&
          let wb := Nat.land (Nat.shiftRight heavy (Nat.mul (Nat.sub h1 1) vecBits)) maskV
          Nat.beq (dotHex N wb v) 0
    ok && checkCandsHexGo N vecBits maskV k (Nat.shiftRight cands vecBits) (Nat.shiftRight assign 30)
      U0 U1 wZero nB nH keys bmap heavy

/-- Complete `HexCert` verifier (`q = 2`, raw `Nat` primitives, `O(|C|)`). -/
def checkHexCert (N m nC B EF OF cands : Nat) (c : HexCert) : Bool :=
  let vecBits := Nat.mul N 17
  let maskV := Nat.sub (Nat.shiftLeft 1 vecBits) 1
  let U0 := Nat.land c.U maskV
  let U1 := Nat.land (Nat.shiftRight c.U vecBits) maskV
  let w0 := Nat.land c.wZero maskV
  let ef := Nat.land EF maskV
  let of := Nat.land OF maskV
  let hist := histGo nC c.assign 0
  let zeroCnt := Nat.land hist 0xfff
  Nat.blt nC 4096 &&
  checkLBGo N vecBits maskV m m 0 c.L B &&
  checkUBGo N vecBits maskV m U0 U1 B &&
  sortedKeys c.nB c.keys &&
  (Bool.not (Nat.beq (dotHex N w0 ef) 0) || Bool.not (Nat.beq (dotHex N w0 of) 0)) &&
  checkBucketsGo N vecBits maskV m c.nB 0 c.bmap c.heavy hist zeroCnt ef of &&
  checkCandsHexGo N vecBits maskV nC cands c.assign U0 U1 w0 c.nB c.nH c.keys c.bmap c.heavy

/-! ### Bitwise & Arithmetic Bridge Lemmas -/

private theorem lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private theorem beq_eq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true hb))

private theorem beq_self_nat (a : Nat) : Nat.beq a a = true := nat_beq_self a

private theorem shiftRight_shiftRight (x a b : Nat) :
    (x >>> a) >>> b = x >>> (a + b) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem land_pow2_sub_one (x k : Nat) :
    x &&& (2 ^ k - 1) = x % 2 ^ k :=
  and_two_pow_sub_one_eq_mod_c x k

private theorem sliceAt_shift (x stride mask i : Nat) :
    sliceAt (x >>> stride) stride mask i = sliceAt x stride mask (i + 1) := by
  unfold sliceAt
  rw [shiftRight_shiftRight]
  have h : stride + i * stride = (i + 1) * stride := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [h]

private theorem sliceAt_zero (x stride mask : Nat) :
    sliceAt x stride mask 0 = x &&& mask := by
  unfold sliceAt; rw [Nat.zero_mul, Nat.shiftRight_zero]

private theorem toVecF_land_mask {N : Nat} (u : Nat) :
    @toVecF N (u &&& ((1 <<< (N * 17)) - 1)) = @toVecF N u := by
  funext x
  unfold toVecF
  have hmask : (1 <<< (N * 17)) - 1 = 2 ^ (N * 17) - 1 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h17 : (0x1ffff : Nat) = 2 ^ 17 - 1 := rfl
  rw [hmask, h17, land_pow2_sub_one, land_pow2_sub_one, land_pow2_sub_one,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  have hsplit : N * 17 = x.val * 17 + (17 + (N * 17 - (x.val * 17 + 17))) := by omega
  rw [hsplit, Nat.pow_add, Nat.pow_add]
  have hmod : u % (2 ^ (x.val * 17) * (2 ^ 17 * 2 ^ (N * 17 - (x.val * 17 + 17)))) / 2 ^ (x.val * 17) =
      (u / 2 ^ (x.val * 17)) % (2 ^ 17 * 2 ^ (N * 17 - (x.val * 17 + 17))) := by
    rw [mod_mul_right_div_self_c]
  rw [hmod]
  exact Nat.mod_mul_right_mod _ (2 ^ 17) _

private theorem sumF_succ_head (k : Nat) (f : Fin (k + 1) → Nat) :
    sumF (k + 1) f = (f ⟨0, Nat.zero_lt_succ k⟩ + sumF k (fun x => f x.succ)) % P := by
  induction k with
  | zero =>
    change (0 + f ⟨0, Nat.zero_lt_succ 0⟩) % P = (f ⟨0, Nat.zero_lt_succ 0⟩ + 0) % P
    generalize f ⟨0, Nat.zero_lt_succ 0⟩ = a; rw [Nat.zero_add, Nat.add_zero]
  | succ m ih =>
    change (sumF (m + 1) (fun x => f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) +
            f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) % P = _
    rw [ih (fun x => f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)]
    change (((f ⟨0, _⟩ + sumF m (fun x => f ⟨x.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ x.isLt)⟩)) % P) +
            f ⟨m + 1, _⟩) % P =
           (f ⟨0, _⟩ + (sumF m (fun x => f ⟨x.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ x.isLt)⟩) +
            f ⟨m + 1, _⟩) % P) % P
    generalize f ⟨0, Nat.zero_lt_succ (m + 1)⟩ = a
    generalize sumF m (fun x => f ⟨x.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ x.isLt)⟩) = b
    generalize f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = c
    rw [Nat.add_mod ((a + b) % P) c P, Nat.mod_mod, ← Nat.add_mod (a + b) c P,
        Nat.add_assoc, Nat.add_mod a (b + c) P, ← Nat.mod_mod (b + c) P, ← Nat.add_mod a ((b + c) % P) P,
        Nat.mod_mod]

private theorem dotHexGo_mod (n acc u v : Nat) :
    dotHexGo n acc u v % P =
    (acc + sumF n (fun x : Fin n => (@toVecF n u x * @toVecF n v x) % P)) % P := by
  induction n generalizing acc u v with
  | zero =>
    unfold dotHexGo sumF; rw [Nat.add_zero]
  | succ k ih =>
    unfold dotHexGo
    change dotHexGo k (acc + (u &&& 0x1ffff) * (v &&& 0x1ffff)) (u >>> 17) (v >>> 17) % P = _
    rw [ih]
    have hsh : ∀ x : Fin k,
        @toVecF k (u >>> 17) x = @toVecF (k + 1) u x.succ := by
      intro x; unfold toVecF; rw [shiftRight_shiftRight]
      have h : 17 + x.val * 17 = (x.val + 1) * 17 := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [h]; rfl
    have hshv : ∀ x : Fin k,
        @toVecF k (v >>> 17) x = @toVecF (k + 1) v x.succ := by
      intro x; unfold toVecF; rw [shiftRight_shiftRight]
      have h : 17 + x.val * 17 = (x.val + 1) * 17 := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [h]; rfl
    have hsum : sumF k (fun x => (@toVecF k (u >>> 17) x * @toVecF k (v >>> 17) x) % P) =
        sumF k (fun x => (@toVecF (k + 1) u x.succ * @toVecF (k + 1) v x.succ) % P) := by
      apply sumF_congr; intro x; rw [hsh x, hshv x]
    rw [hsum, sumF_succ_head]
    have h0u : @toVecF (k + 1) u ⟨0, Nat.zero_lt_succ k⟩ = u &&& 0x1ffff := by
      unfold toVecF; change (u >>> (0 * 17)) &&& 0x1ffff = _; rw [Nat.zero_mul, Nat.shiftRight_zero]
    have h0v : @toVecF (k + 1) v ⟨0, Nat.zero_lt_succ k⟩ = v &&& 0x1ffff := by
      unfold toVecF; change (v >>> (0 * 17)) &&& 0x1ffff = _; rw [Nat.zero_mul, Nat.shiftRight_zero]
    rw [h0u, h0v]
    generalize (u &&& 0x1ffff) * (v &&& 0x1ffff) = a0
    generalize sumF k (fun x => (@toVecF (k + 1) u x.succ * @toVecF (k + 1) v x.succ) % P) = s
    rw [Nat.add_mod acc ((a0 % P + s) % P), Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod acc (a0 % P + s), Nat.add_mod (a0 % P) s, Nat.mod_mod, ← Nat.add_mod a0 s,
        ← Nat.add_mod acc (a0 + s), Nat.add_assoc]

theorem dotHex_eq_dotF (N u v : Nat) :
    dotHex N u v = dotF N (@toVecF N u) (@toVecF N v) := by
  change dotHexGo N 0 u v % P = dotF N (@toVecF N u) (@toVecF N v)
  unfold dotF
  rw [dotHexGo_mod, Nat.zero_add, Nat.mod_eq_of_lt (sumF_lt _ _)]

/-! ### Base-4096 Histogram Soundness (`histGo`) -/

private theorem histLane_eq (h b : Nat) : histLane h b = (h / 4096 ^ b) % 4096 := by
  unfold histLane
  have h12 : (0xfff : Nat) = 2 ^ 12 - 1 := rfl
  have hp : 2 ^ (b * 12) = 4096 ^ b := by
    rw [Nat.mul_comm, Nat.pow_mul]
  rw [h12, land_pow2_sub_one, Nat.shiftRight_eq_div_pow, hp]

private theorem shiftLeft_one_12 (b : Nat) : (1 <<< (b * 12)) = 4096 ^ b := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mul_comm, Nat.pow_mul]

private theorem histLane_add_pow (x b0 b : Nat) (hlt : histLane x b0 + 1 < 4096) :
    histLane (x + 4096 ^ b0) b = histLane x b + (if b == b0 then 1 else 0) := by
  rw [histLane_eq] at hlt
  rw [histLane_eq, histLane_eq]
  have hpos : ∀ e : Nat, 0 < 4096 ^ e := fun e => Nat.pow_pos (by omega)
  cases Nat.lt_trichotomy b b0 with
  | inl hlt_b =>
    have hne : (b == b0) = false := nat_beq_false_of_ne (Nat.ne_of_lt hlt_b)
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hsplit : b0 = b + (1 + (b0 - b - 1)) := by omega
    rw [hsplit, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    rw [Nat.add_mul_div_left x (4096 * 4096 ^ (b0 - b - 1)) (hpos b)]
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
  | inr hge =>
    cases hge with
    | inl heq =>
      subst heq
      rw [nat_beq_self]; simp only [↓reduceIte]
      have hdiv : (x + 4096 ^ b) / 4096 ^ b = x / 4096 ^ b + 1 := by
        have h1 := Nat.add_mul_div_left x 1 (hpos b)
        rw [Nat.mul_one] at h1; exact h1
      rw [hdiv]
      omega
    | inr hgt_b =>
      have hne : (b == b0) = false := nat_beq_false_of_ne (Nat.ne_of_gt hgt_b)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hsplit : b = (b0 + 1) + (b - b0 - 1) := by omega
      have hdiv1 : (x + 4096 ^ b0) / 4096 ^ (b0 + 1) = x / 4096 ^ (b0 + 1) := by
        have hbase : 4096 ^ (b0 + 1) = 4096 ^ b0 * 4096 := Nat.pow_succ 4096 b0
        have hxmod : x % 4096 ^ (b0 + 1) + 4096 ^ b0 < 4096 ^ (b0 + 1) := by
          have hrem : x % (4096 ^ b0 * 4096) =
              x % 4096 ^ b0 + 4096 ^ b0 * ((x / 4096 ^ b0) % 4096) := by
            rw [mod_mul_c]
          rw [hbase, hrem]
          have hlt1 : x % 4096 ^ b0 < 4096 ^ b0 := Nat.mod_lt x (hpos b0)
          have hlt2 : (x / 4096 ^ b0) % 4096 + 1 ≤ 4095 := by omega
          have hmul : 4096 ^ b0 * ((x / 4096 ^ b0) % 4096 + 1) ≤ 4096 ^ b0 * 4095 :=
            Nat.mul_le_mul_left _ hlt2
          rw [Nat.mul_add, Nat.mul_one] at hmul
          omega
        have hq : x + 4096 ^ b0 =
            4096 ^ (b0 + 1) * (x / 4096 ^ (b0 + 1)) + (x % 4096 ^ (b0 + 1) + 4096 ^ b0) := by
          have := Nat.div_add_mod x (4096 ^ (b0 + 1)); omega
        rw [hq, Nat.mul_add_div (hpos (b0 + 1)), Nat.div_eq_of_lt hxmod, Nat.add_zero]
      rw [hsplit, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv1]

private def assignBid (assign i : Nat) : Nat :=
  (sliceAt assign 30 0x3fffffff i) &&& 0x7ff

private theorem assignBid_shift (assign i : Nat) :
    assignBid (assign >>> 30) i = assignBid assign (i + 1) := by
  unfold assignBid; rw [sliceAt_shift]

private theorem assignBid_zero (assign : Nat) :
    assignBid assign 0 = assign &&& 0x7ff := by
  unfold assignBid; rw [sliceAt_zero]
  have h30 : (0x3fffffff : Nat) = 2 ^ 30 - 1 := rfl
  have h11 : (0x7ff : Nat) = 2 ^ 11 - 1 := rfl
  rw [h30, h11, land_pow2_sub_one, land_pow2_sub_one, land_pow2_sub_one]
  have hsplit : (2 : Nat) ^ 30 = 2 ^ 11 * 2 ^ 19 := rfl
  rw [hsplit]
  exact Nat.mod_mul_right_mod assign (2 ^ 11) (2 ^ 19)

private theorem countRange_succ_head (n : Nat) (p : Nat → Bool) :
    countRange (n + 1) p = (if p 0 then 1 else 0) + countRange n (fun i => p (i + 1)) := by
  induction n with
  | zero =>
    change 0 + (if p 0 = true then 1 else 0) = (if p 0 = true then 1 else 0) + 0
    omega
  | succ k ih =>
    change countRange (k + 1) p + (if p (k + 1) then 1 else 0) =
           (if p 0 then 1 else 0) + (countRange k (fun i => p (i + 1)) + (if p (k + 1) then 1 else 0))
    rw [ih]; omega

private theorem histGo_lane (n assign acc : Nat)
    (hbound : ∀ b, histLane acc b + n < 4096) :
    ∀ b, histLane (histGo n assign acc) b =
         histLane acc b + countRange n (fun i => assignBid assign i == b) := by
  induction n generalizing assign acc with
  | zero =>
    intro b; unfold histGo countRange; rw [Nat.add_zero]
  | succ k ih =>
    intro b
    unfold histGo; dsimp only
    change histLane (histGo k (assign >>> 30) (acc + (1 <<< ((assign &&& 0x7ff) * 12)))) b = _
    have hacc1 : ∀ b', histLane (acc + (1 <<< ((assign &&& 0x7ff) * 12))) b' =
        histLane acc b' + (if b' == (assign &&& 0x7ff) then 1 else 0) := by
      intro b'
      rw [shiftLeft_one_12]
      exact histLane_add_pow acc (assign &&& 0x7ff) b' (by have := hbound (assign &&& 0x7ff); omega)
    have hbound1 : ∀ b', histLane (acc + (1 <<< ((assign &&& 0x7ff) * 12))) b' + k < 4096 := by
      intro b'; rw [hacc1 b']; have := hbound b'
      cases (b' == (assign &&& 0x7ff)) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    rw [ih (assign >>> 30) _ hbound1 b, hacc1 b, countRange_succ_head]
    have hcr : countRange k (fun i => assignBid (assign >>> 30) i == b) =
        countRange k (fun i => assignBid assign (i + 1) == b) := by
      have hfeq : (fun i => assignBid (assign >>> 30) i == b) =
                  (fun i => assignBid assign (i + 1) == b) := by
        funext i; rw [assignBid_shift]
      rw [hfeq]
    rw [hcr, assignBid_zero]
    have hsym : (b == (assign &&& 0x7ff)) = ((assign &&& 0x7ff) == b) := by
      cases Decidable.em (b = (assign &&& 0x7ff)) with
      | inl h => subst h; rfl
      | inr h =>
        rw [nat_beq_false_of_ne h, nat_beq_false_of_ne (Ne.symm h)]
    rw [hsym]; omega

/-! ### Sorted Keys Injectivity -/

private def keyAt (keys b : Nat) : Nat := sliceAt keys 34 0x3ffffffff b

private theorem sortedKeysGo_step {n keys prev : Nat} (h : sortedKeysGo n keys prev = true) :
    (∀ i, i < n → prev < keyAt keys i) ∧
    (∀ i j, i < j → j < n → keyAt keys i < keyAt keys j) := by
  induction n generalizing keys prev with
  | zero => exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    unfold sortedKeysGo at h; dsimp only at h
    cases hlt : Nat.blt prev (Nat.land keys 0x3ffffffff) with
    | false => rw [hlt] at h; cases h
    | true =>
      rw [hlt] at h
      have hlt' : prev < keyAt keys 0 := by
        unfold keyAt; rw [sliceAt_zero]; exact lt_of_blt hlt
      rcases ih h with ⟨hprev, hpair⟩
      constructor
      · intro i hi
        cases i with
        | zero => exact hlt'
        | succ i' =>
          have h1 := hprev i' (by omega)
          unfold keyAt at h1 ⊢
          change sliceAt (keys >>> 34) 34 0x3ffffffff i' > _ at h1
          rw [sliceAt_shift] at h1
          exact Nat.lt_trans hlt' h1
      · intro i j hij hj
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            have h1 := hprev j' (by omega)
            unfold keyAt at h1 ⊢
            change sliceAt (keys >>> 34) 34 0x3ffffffff j' > _ at h1
            rw [sliceAt_shift] at h1; rw [sliceAt_zero]
            exact h1
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            have h1 := hpair i' j' (by omega) (by omega)
            unfold keyAt at h1 ⊢
            change sliceAt (keys >>> 34) 34 0x3ffffffff i' < sliceAt (keys >>> 34) 34 0x3ffffffff j' at h1
            rw [sliceAt_shift, sliceAt_shift] at h1
            exact h1

theorem sortedKeys_inj {nB keys : Nat} (hs : sortedKeys nB keys = true)
    {i j : Nat} (hi : i < nB) (hj : j < nB) (heq : keyAt keys i = keyAt keys j) : i = j := by
  cases nB with
  | zero => omega
  | succ n1 =>
    cases n1 with
    | zero => omega
    | succ k =>
      unfold sortedKeys at hs
      rcases sortedKeysGo_step hs with ⟨h0, hrest⟩
      have hlt : ∀ a b, a < b → b < k + 2 → keyAt keys a < keyAt keys b := by
        intro a b hab hb
        cases a with
        | zero =>
          cases b with
          | zero => omega
          | succ b' =>
            have h1 := h0 b' (by omega)
            unfold keyAt at h1 ⊢
            change _ < sliceAt (keys >>> 34) 34 0x3ffffffff b' at h1
            rw [sliceAt_shift] at h1; rw [sliceAt_zero]; exact h1
        | succ a' =>
          cases b with
          | zero => omega
          | succ b' =>
            have h1 := hrest a' b' (by omega) (by omega)
            unfold keyAt at h1 ⊢
            change sliceAt (keys >>> 34) 34 0x3ffffffff a' < sliceAt (keys >>> 34) 34 0x3ffffffff b' at h1
            rw [sliceAt_shift, sliceAt_shift] at h1; exact h1
      cases Nat.lt_trichotomy i j with
      | inl h => have := hlt i j h hj; omega
      | inr h =>
        cases h with
        | inl h => exact h
        | inr h => have := hlt j i h hi; omega

/-! ### Extraction Lemmas for Checker Loops -/

private theorem checkLBRow_spec {N vecBits maskV m i rem j li Bcur : Nat}
    (h : checkLBRow N vecBits maskV m i rem j li Bcur = true) :
    ∀ d, d < rem →
      dotF N (@toVecF N li) (@toVecF N (sliceAt Bcur vecBits maskV d)) =
      if i = j + d then 1 else 0 := by
  induction rem generalizing j Bcur with
  | zero => intro d hd; omega
  | succ r ih =>
    unfold checkLBRow at h; dsimp only at h
    rw [Bool.and_eq_true] at h
    rcases h with ⟨h0, hrest⟩
    intro d hd
    cases d with
    | zero =>
      rw [Nat.add_zero, sliceAt_zero]
      have hbeq := Nat.eq_of_beq_eq_true h0
      rw [dotHex_eq_dotF] at hbeq
      change dotF N (toVecF li) (toVecF (Bcur &&& maskV)) = if Nat.beq i j = true then 1 else 0 at hbeq
      rw [hbeq]
      cases Decidable.em (i = j) with
      | inl he => subst he; rw [beq_self_nat]; simp
      | inr he => rw [beq_eq_false_of_ne he]; simp [he]
    | succ d' =>
      have h1 := ih hrest d' (by omega)
      change dotF N (toVecF li) (toVecF (sliceAt (Bcur >>> vecBits) vecBits maskV d')) = _ at h1
      rw [sliceAt_shift] at h1
      have hidx : j + 1 + d' = j + (d' + 1) := by omega
      change _ = if i = j + 1 + d' then 1 else 0 at h1
      rw [hidx] at h1; exact h1

private theorem checkLBGo_spec {N vecBits maskV m rem i Lcur B : Nat}
    (h : checkLBGo N vecBits maskV m rem i Lcur B = true) :
    ∀ d1 d2, d1 < rem → d2 < m →
      dotF N (@toVecF N (sliceAt Lcur vecBits maskV d1)) (@toVecF N (sliceAt B vecBits maskV d2)) =
      if i + d1 = d2 then 1 else 0 := by
  induction rem generalizing i Lcur with
  | zero => intro d1 _ h1; omega
  | succ r ih =>
    unfold checkLBGo at h; dsimp only at h
    rw [Bool.and_eq_true] at h
    rcases h with ⟨hrow, hrest⟩
    intro d1 d2 hd1 hd2
    cases d1 with
    | zero =>
      rw [Nat.add_zero, sliceAt_zero]
      have h1 := checkLBRow_spec hrow d2 hd2
      rw [Nat.zero_add] at h1; exact h1
    | succ d1' =>
      have h1 := ih hrest d1' d2 (by omega) hd2
      change dotF N (toVecF (sliceAt (Lcur >>> vecBits) vecBits maskV d1')) _ = _ at h1
      rw [sliceAt_shift] at h1
      have hidx : i + 1 + d1' = i + (d1' + 1) := by omega
      change _ = if i + 1 + d1' = d2 then 1 else 0 at h1
      rw [hidx] at h1; exact h1

private theorem checkUBGo_spec {N vecBits maskV rem U0 U1 Bcur : Nat}
    (h : checkUBGo N vecBits maskV rem U0 U1 Bcur = true) :
    ∀ d, d < rem →
      dotF N (@toVecF N U0) (@toVecF N (sliceAt Bcur vecBits maskV d)) = 0 ∧
      dotF N (@toVecF N U1) (@toVecF N (sliceAt Bcur vecBits maskV d)) = 0 := by
  induction rem generalizing Bcur with
  | zero => intro d hd; omega
  | succ r ih =>
    unfold checkUBGo at h; dsimp only at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨⟨h0, h1⟩, hrest⟩
    intro d hd
    cases d with
    | zero =>
      rw [sliceAt_zero]
      exact ⟨by rw [← dotHex_eq_dotF]; exact Nat.eq_of_beq_eq_true h0,
             by rw [← dotHex_eq_dotF]; exact Nat.eq_of_beq_eq_true h1⟩
    | succ d' =>
      have hr := ih hrest d' (by omega)
      change dotF N (toVecF U0) (toVecF (sliceAt (Bcur >>> vecBits) vecBits maskV d')) = 0 ∧
             dotF N (toVecF U1) (toVecF (sliceAt (Bcur >>> vecBits) vecBits maskV d')) = 0 at hr
      rw [sliceAt_shift] at hr; exact hr

private theorem checkAllHeavyZero_spec {N vecBits maskV nH heavy v : Nat}
    (h : checkAllHeavyZero N vecBits maskV nH heavy v = true) :
    ∀ hidx, hidx < nH →
      dotF N (@toVecF N (sliceAt heavy vecBits maskV hidx)) (@toVecF N v) = 0 := by
  induction nH generalizing heavy with
  | zero => intro hidx hh; omega
  | succ k ih =>
    unfold checkAllHeavyZero at h; dsimp only at h
    rw [Bool.and_eq_true] at h
    rcases h with ⟨h0, hrest⟩
    intro hidx hh
    cases hidx with
    | zero =>
      rw [sliceAt_zero, ← dotHex_eq_dotF]; exact Nat.eq_of_beq_eq_true h0
    | succ hidx' =>
      have hr := ih hrest hidx' (by omega)
      change dotF N (toVecF (sliceAt (heavy >>> vecBits) vecBits maskV hidx')) _ = 0 at hr
      rw [sliceAt_shift] at hr; exact hr

private theorem checkBucketsGo_spec {N vecBits maskV m nB b bmap heavy hist zeroCnt EF OF : Nat}
    (h : checkBucketsGo N vecBits maskV m nB b bmap heavy hist zeroCnt EF OF = true) :
    ∀ d, d < nB →
      let h1 := sliceAt bmap 12 0xfff d
      if h1 = 0 then
        zeroCnt + histLane hist (b + d + 1) < m + 1
      else
        dotF N (@toVecF N (sliceAt heavy vecBits maskV (h1 - 1))) (@toVecF N EF) ≠ 0 ∨
        dotF N (@toVecF N (sliceAt heavy vecBits maskV (h1 - 1))) (@toVecF N OF) ≠ 0 := by
  induction nB generalizing b bmap with
  | zero => intro d hd; omega
  | succ k ih =>
    unfold checkBucketsGo at h; dsimp only at h
    rw [Bool.and_eq_true] at h
    rcases h with ⟨h0, hrest⟩
    intro d hd
    cases d with
    | zero =>
      dsimp only
      rw [sliceAt_zero, Nat.add_zero]
      cases Decidable.em ((bmap &&& 0xfff) = 0) with
      | inl hz =>
        simp only [hz, ↓reduceIte]
        have hbqt : Nat.beq (Nat.land bmap 0xfff) 0 = true := by
          change Nat.beq (bmap &&& 0xfff) 0 = true; rw [hz]; rfl
        rw [hbqt] at h0
        exact lt_of_blt h0
      | inr hnz =>
        simp only [hnz, ↓reduceIte]
        have hbqf : Nat.beq (Nat.land bmap 0xfff) 0 = false := beq_eq_false_of_ne hnz
        rw [hbqf] at h0
        simp only [Bool.false_eq_true, ↓reduceIte] at h0
        rw [Bool.or_eq_true] at h0
        rcases h0 with hE | hO
        · left; intro heq
          rw [← dotHex_eq_dotF] at heq
          change Bool.not (Nat.beq (dotHex N (sliceAt heavy vecBits maskV ((bmap &&& 0xfff) - 1)) EF) 0) = true at hE
          rw [heq] at hE; cases hE
        · right; intro heq
          rw [← dotHex_eq_dotF] at heq
          change Bool.not (Nat.beq (dotHex N (sliceAt heavy vecBits maskV ((bmap &&& 0xfff) - 1)) OF) 0) = true at hO
          rw [heq] at hO; cases hO
    | succ d' =>
      have hr := ih hrest d' (by omega)
      dsimp only at hr ⊢
      change (if sliceAt (bmap >>> 12) 12 0xfff d' = 0 then
                zeroCnt + histLane hist (b + 1 + d' + 1) < m + 1
              else
                dotF N (toVecF (sliceAt heavy vecBits maskV (sliceAt (bmap >>> 12) 12 0xfff d' - 1))) (toVecF EF) ≠ 0 ∨
                dotF N (toVecF (sliceAt heavy vecBits maskV (sliceAt (bmap >>> 12) 12 0xfff d' - 1))) (toVecF OF) ≠ 0) at hr
      rw [sliceAt_shift] at hr
      have hidx : b + 1 + d' + 1 = b + (d' + 1) + 1 := by omega
      rw [hidx] at hr; exact hr

private theorem checkCandsHexGo_spec {N vecBits maskV nC cands assign U0 U1 wZero nB nH keys bmap heavy : Nat}
    (h : checkCandsHexGo N vecBits maskV nC cands assign U0 U1 wZero nB nH keys bmap heavy = true) :
    ∀ i, i < nC →
      let v := sliceAt cands vecBits maskV i
      let word := sliceAt assign 30 0x3fffffff i
      let bid := word &&& 0x7ff
      let t0 := (word >>> 11) &&& 1
      let inv := (word >>> 12) &&& 0x1ffff
      if bid = 0 then
        dotF N (@toVecF N U0) (@toVecF N v) = 0 ∧
        dotF N (@toVecF N U1) (@toVecF N v) = 0 ∧
        dotF N (@toVecF N wZero) (@toVecF N v) = 0 ∧
        (∀ hidx, hidx < nH → dotF N (@toVecF N (sliceAt heavy vecBits maskV hidx)) (@toVecF N v) = 0)
      else
        let b := bid - 1
        b < nB ∧
        (if t0 = 0 then (dotF N (@toVecF N U0) (@toVecF N v) * inv) % P = 1
         else dotF N (@toVecF N U0) (@toVecF N v) = 0 ∧
              (dotF N (@toVecF N U1) (@toVecF N v) * inv) % P = 1) ∧
        ((dotF N (@toVecF N U0) (@toVecF N v) * inv) % P +
          (((dotF N (@toVecF N U1) (@toVecF N v) * inv) % P) <<< 17)) = keyAt keys b ∧
        (let h1 := sliceAt bmap 12 0xfff b
         h1 ≠ 0 → h1 - 1 < nH ∧
           dotF N (@toVecF N (sliceAt heavy vecBits maskV (h1 - 1))) (@toVecF N v) = 0) := by
  induction nC generalizing cands assign with
  | zero => intro i hi; omega
  | succ k ih =>
    unfold checkCandsHexGo at h; dsimp only at h
    rw [Bool.and_eq_true] at h
    rcases h with ⟨h0, hrest⟩
    intro i hi
    cases i with
    | zero =>
      dsimp only
      rw [sliceAt_zero, sliceAt_zero]
      cases Decidable.em (((assign &&& 0x3fffffff) &&& 0x7ff) = 0) with
      | inl hbz =>
        simp only [hbz, ↓reduceIte]
        have hbqt : Nat.beq (Nat.land (Nat.land assign 0x3fffffff) 0x7ff) 0 = true := by
          change Nat.beq ((assign &&& 0x3fffffff) &&& 0x7ff) 0 = true; rw [hbz]; rfl
        rw [hbqt] at h0; simp only [↓reduceIte] at h0
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h0
        rcases h0 with ⟨⟨⟨hu0, hu1⟩, hw0⟩, hh⟩
        exact ⟨by rw [← dotHex_eq_dotF]; exact Nat.eq_of_beq_eq_true hu0,
               by rw [← dotHex_eq_dotF]; exact Nat.eq_of_beq_eq_true hu1,
               by rw [← dotHex_eq_dotF]; exact Nat.eq_of_beq_eq_true hw0,
               checkAllHeavyZero_spec hh⟩
      | inr hbnz =>
        simp only [hbnz, ↓reduceIte]
        have hbqf : Nat.beq (Nat.land (Nat.land assign 0x3fffffff) 0x7ff) 0 = false :=
          beq_eq_false_of_ne hbnz
        rw [hbqf] at h0; simp only [Bool.false_eq_true, ↓reduceIte] at h0
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h0
        rcases h0 with ⟨⟨hb_lt, ht_ok⟩, ⟨hkey, hh_ok⟩⟩
        refine ⟨lt_of_blt hb_lt, ?_, ?_, ?_⟩
        · cases Decidable.em ((((assign &&& 0x3fffffff) >>> 11) &&& 1) = 0) with
          | inl ht0 =>
            simp only [ht0, ↓reduceIte]
            have hqt : Nat.beq (Nat.land (Nat.shiftRight (Nat.land assign 0x3fffffff) 11) 1) 0 = true := by
              change Nat.beq (((assign &&& 0x3fffffff) >>> 11) &&& 1) 0 = true; rw [ht0]; rfl
            rw [hqt] at ht_ok; simp only [↓reduceIte] at ht_ok
            rw [← dotHex_eq_dotF]; exact Nat.eq_of_beq_eq_true ht_ok
          | inr ht0 =>
            simp only [ht0, ↓reduceIte]
            have hqf : Nat.beq (Nat.land (Nat.shiftRight (Nat.land assign 0x3fffffff) 11) 1) 0 = false :=
              beq_eq_false_of_ne ht0
            rw [hqf] at ht_ok; simp only [Bool.false_eq_true, ↓reduceIte] at ht_ok
            rw [Bool.and_eq_true] at ht_ok
            exact ⟨by rw [← dotHex_eq_dotF]; exact Nat.eq_of_beq_eq_true ht_ok.1,
                   by rw [← dotHex_eq_dotF]; exact Nat.eq_of_beq_eq_true ht_ok.2⟩
        · have heq := Nat.eq_of_beq_eq_true hkey
          change (dotHex N U0 (cands &&& maskV) * (((assign &&& 0x3fffffff) >>> 12) &&& 0x1ffff)) % P +
                 (((dotHex N U1 (cands &&& maskV) * (((assign &&& 0x3fffffff) >>> 12) &&& 0x1ffff)) % P) <<< 17) =
                 keyAt keys (((assign &&& 0x3fffffff) &&& 0x7ff) - 1) at heq
          rw [dotHex_eq_dotF, dotHex_eq_dotF] at heq
          exact heq
        · intro hh1
          have hqf : Nat.beq (sliceAt bmap 12 0xfff (((assign &&& 0x3fffffff) &&& 0x7ff) - 1)) 0 = false :=
            beq_eq_false_of_ne hh1
          change (if Nat.beq (sliceAt bmap 12 0xfff (((assign &&& 0x3fffffff) &&& 0x7ff) - 1)) 0 then true
                  else Nat.blt (Nat.sub (sliceAt bmap 12 0xfff (((assign &&& 0x3fffffff) &&& 0x7ff) - 1)) 1) nH &&
                       Nat.beq (dotHex N (sliceAt heavy vecBits maskV
                         (Nat.sub (sliceAt bmap 12 0xfff (((assign &&& 0x3fffffff) &&& 0x7ff) - 1)) 1))
                         (cands &&& maskV)) 0) = true at hh_ok
          rw [hqf] at hh_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hh_ok
          rw [Bool.and_eq_true] at hh_ok
          exact ⟨lt_of_blt hh_ok.1,
                 by rw [← dotHex_eq_dotF]; exact Nat.eq_of_beq_eq_true hh_ok.2⟩
    | succ i' =>
      have hr := ih hrest i' (by omega)
      dsimp only at hr ⊢
      change (let v := sliceAt (cands >>> vecBits) vecBits maskV i'
              let word := sliceAt (assign >>> 30) 30 0x3fffffff i'
              let bid := word &&& 0x7ff
              let t0 := (word >>> 11) &&& 1
              let inv := (word >>> 12) &&& 0x1ffff
              if bid = 0 then
                dotF N (@toVecF N U0) (@toVecF N v) = 0 ∧
                dotF N (@toVecF N U1) (@toVecF N v) = 0 ∧
                dotF N (@toVecF N wZero) (@toVecF N v) = 0 ∧
                (∀ hidx, hidx < nH → dotF N (@toVecF N (sliceAt heavy vecBits maskV hidx)) (@toVecF N v) = 0)
              else
                let b := bid - 1
                b < nB ∧
                (if t0 = 0 then (dotF N (@toVecF N U0) (@toVecF N v) * inv) % P = 1
                 else dotF N (@toVecF N U0) (@toVecF N v) = 0 ∧
                      (dotF N (@toVecF N U1) (@toVecF N v) * inv) % P = 1) ∧
                ((dotF N (@toVecF N U0) (@toVecF N v) * inv) % P +
                  (((dotF N (@toVecF N U1) (@toVecF N v) * inv) % P) <<< 17)) = keyAt keys b ∧
                (let h1 := sliceAt bmap 12 0xfff b
                 h1 ≠ 0 → h1 - 1 < nH ∧
                   dotF N (@toVecF N (sliceAt heavy vecBits maskV (h1 - 1))) (@toVecF N v) = 0)) at hr
      dsimp only at hr
      rw [sliceAt_shift, sliceAt_shift] at hr
      exact hr

/-! ### Master Soundness Theorem for `HexCert` -/

/-- **General `HexCert` Soundness Theorem:** accepts any `hEO_orth` (allowing `2D`-span
    equivalences `(ERep, ORep) ∈ span(E, O)` without re-proving `checkHexCert_sound`). -/
theorem checkHexCert_sound_gen {R : Type} [Cyclo8Ring R]
    {N k m nC : Nat} (hk : k ≤ 5) (hmk : m + 1 = k)
    (s : Fin k → Fin N → Zi) (c : Fin k → R) (E O : Fin N → Zi)
    (hl1 : ∀ j x, Zi.l1 (s j x) ≤ 1)
    (hdecomp : ∀ x : Fin N,
      sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (s j x))) =
      Cyclo8Ring.add (Cyclo8Ring.ofZi (E x)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (O x))))
    (B EF OF cands : Nat) (cert : HexCert)
    (hEO_orth : ∀ w : Fin N → Nat, (∀ j : Fin k, dotF N w (fun x => Zi.phi (s j x)) = 0) →
      dotF N w (@toVecF N EF) = 0 ∧ dotF N w (@toVecF N OF) = 0)
    (hB_orth : ∀ w : Fin N → Nat, (∀ j : Fin k, dotF N w (fun x => Zi.phi (s j x)) = 0) →
      ∀ i : Fin m, dotF N w (@toVecF N (sliceAt B (N * 17) ((1 <<< (N * 17)) - 1) i.val)) = 0)
    (idx : Fin k → Nat)
    (hidx_lt : ∀ j : Fin k, idx j < nC)
    (hidx_inj : ∀ j1 j2 : Fin k, idx j1 = idx j2 → j1 = j2)
    (hidx_eq : ∀ j : Fin k, ∀ x : Fin N,
      @toVecF N (sliceAt cands (N * 17) ((1 <<< (N * 17)) - 1) (idx j)) x =
      Zi.phi (s j x))
    (hcheck : checkHexCert N m nC B EF OF cands cert = true) :
    False := by
  unfold checkHexCert at hcheck
  dsimp only at hcheck
  let vecBits := N * 17
  let maskV := (1 <<< vecBits) - 1
  let U0 := cert.U &&& maskV
  let U1 := (cert.U >>> vecBits) &&& maskV
  let w0 := cert.wZero &&& maskV
  let ef := EF &&& maskV
  let of := OF &&& maskV
  let hist := histGo nC cert.assign 0
  let zeroCnt := hist &&& 0xfff
  change (Nat.blt nC 4096 &&
    checkLBGo N vecBits maskV m m 0 cert.L B &&
    checkUBGo N vecBits maskV m U0 U1 B &&
    sortedKeys cert.nB cert.keys &&
    (Bool.not (Nat.beq (dotHex N w0 ef) 0) || Bool.not (Nat.beq (dotHex N w0 of) 0)) &&
    checkBucketsGo N vecBits maskV m cert.nB 0 cert.bmap cert.heavy hist zeroCnt ef of &&
    checkCandsHexGo N vecBits maskV nC cands cert.assign U0 U1 w0 cert.nB cert.nH cert.keys cert.bmap cert.heavy) = true at hcheck
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨hnC_lt, hLB_b⟩, hUB_b⟩, hsort⟩, hw0_b⟩, hbkts_b⟩, hcands_b⟩
  have hnC_lt' : nC < 4096 := lt_of_blt hnC_lt
  have hEF_eq : @toVecF N ef = @toVecF N EF := by
    funext x; dsimp only [ef, maskV, vecBits]; rw [toVecF_land_mask]
  have hOF_eq : @toVecF N of = @toVecF N OF := by
    funext x; dsimp only [of, maskV, vecBits]; rw [toVecF_land_mask]
  have hSF_eq : ∀ j : Fin k, (fun x => Zi.phi (s j x)) =
      @toVecF N (sliceAt cands vecBits maskV (idx j)) := fun j => by
    funext x; exact (hidx_eq j x).symm
  let BF : Fin m → Fin N → Nat := fun i => @toVecF N (sliceAt B vecBits maskV i.val)
  let LF : Fin m → Fin N → Nat := fun i => @toVecF N (sliceAt cert.L vecBits maskV i.val)
  let UF : Fin 2 → Fin N → Nat := fun t => if t.val = 0 then @toVecF N U0 else @toVecF N U1
  have hLB : ∀ i1 i2 : Fin m, dotF N (LF i1) (BF i2) = if i1 = i2 then 1 else 0 := by
    intro i1 i2
    have h1 := checkLBGo_spec hLB_b i1.val i2.val i1.isLt i2.isLt
    rw [Nat.zero_add] at h1
    dsimp only [LF, BF]; rw [h1]
    cases Decidable.em (i1 = i2) with
    | inl he => subst he; simp
    | inr he =>
      have hne : i1.val ≠ i2.val := fun hv => he (Fin.ext hv)
      simp [he, hne]
  have hUB : ∀ t : Fin 2, ∀ i : Fin m, dotF N (UF t) (BF i) = 0 := by
    intro t i
    have h1 := checkUBGo_spec hUB_b i.val i.isLt
    dsimp only [UF, BF]
    cases htv : t.val with
    | zero => exact h1.1
    | succ _ => exact h1.2
  have hcoll := quotient_collinear_of_decomp hk hmk s c E O hl1 hdecomp BF hB_orth LF hLB UF hUB
  have hhist_lane : ∀ b, histLane hist b = countRange nC (fun i => assignBid cert.assign i == b) := by
    have hbound : ∀ b, histLane 0 b + nC < 4096 := by
      intro b; rw [histLane_eq, Nat.zero_div, Nat.zero_mod, Nat.zero_add]; exact hnC_lt'
    intro b
    have h1 := histGo_lane nC cert.assign 0 hbound b
    rw [histLane_eq 0 b, Nat.zero_div, Nat.zero_mod, Nat.zero_add] at h1
    exact h1
  have hzeroCnt_eq : zeroCnt = countRange nC (fun i => assignBid cert.assign i == 0) := by
    have h1 := hhist_lane 0
    unfold histLane at h1; rw [Nat.zero_mul, Nat.shiftRight_zero] at h1
    exact h1
  have hcands := checkCandsHexGo_spec hcands_b
  have hbkts := checkBucketsGo_spec hbkts_b
  have hex : (∃ j : Fin k, ∃ t : Fin 2, dotF N (UF t) (fun x => Zi.phi (s j x)) ≠ 0) ∨
             (∀ j : Fin k, ∀ t : Fin 2, dotF N (UF t) (fun x => Zi.phi (s j x)) = 0) := by
    cases hf : (List.finRange k).findSome? (fun j =>
      (List.finRange 2).findSome? (fun t =>
        if dotF N (UF t) (fun x => Zi.phi (s j x)) ≠ 0 then some (j, t) else none)) with
    | some p =>
      left
      have hmem : ∀ {α β : Type} (l : List α) (g : α → Option β) (b : β),
          l.findSome? g = some b → ∃ a ∈ l, g a = some b := by
        intro α β l g b; induction l with
        | nil => intro h; cases h
        | cons x xs ih =>
          intro h; dsimp only [List.findSome?] at h
          cases hx : g x with
          | some b' => rw [hx] at h; injection h with he; subst he; exact ⟨x, List.Mem.head _, hx⟩
          | none => rw [hx] at h; rcases ih h with ⟨a, hm, ha⟩; exact ⟨a, List.Mem.tail _ hm, ha⟩
      rcases hmem _ _ _ hf with ⟨j', _, hj'⟩
      rcases hmem _ _ _ hj' with ⟨t', _, ht'⟩
      cases Decidable.em (dotF N (UF t') (fun x => Zi.phi (s j' x)) ≠ 0) with
      | inl hnz => exact ⟨j', t', hnz⟩
      | inr hz => simp [hz] at ht'
    | none =>
      right; intro j t
      have hnone : ∀ {α β : Type} (l : List α) (g : α → Option β),
          l.findSome? g = none → ∀ a ∈ l, g a = none := by
        intro α β l g; induction l with
        | nil => intro _ _ h; cases h
        | cons x xs ih =>
          intro h a ha; dsimp only [List.findSome?] at h
          cases hx : g x with
          | some _ => rw [hx] at h; cases h
          | none =>
            rw [hx] at h
            cases ha with
            | head => exact hx
            | tail _ hm => exact ih h a hm
      have h1 := hnone _ _ hf j (List.mem_finRange j)
      have h2 := hnone _ _ h1 t (List.mem_finRange t)
      cases Decidable.em (dotF N (UF t) (fun x => Zi.phi (s j x)) = 0) with
      | inl hz => exact hz
      | inr hnz => simp [hnz] at h2
  rcases hex with ⟨j0, t0_nz, hnz0⟩ | hallz
  · -- Case 1: `s j0` is non-zero in the quotient → lies in unique bucket `b0`!
    have hc0 := hcands (idx j0) (hidx_lt j0)
    dsimp only at hc0
    let bid0 := assignBid cert.assign (idx j0)
    have hbid0_ne : bid0 ≠ 0 := by
      intro hz
      have hz' : (sliceAt cert.assign 30 0x3fffffff (idx j0)) &&& 0x7ff = 0 := hz
      simp only [hz', ↓reduceIte] at hc0
      rw [hSF_eq j0] at hnz0
      cases ht : t0_nz.val with
      | zero => exact hnz0 (by dsimp only [UF]; rw [ht]; exact hc0.1)
      | succ _ => exact hnz0 (by dsimp only [UF]; rw [ht]; exact hc0.2.1)
    have hbid0_ne' : (sliceAt cert.assign 30 0x3fffffff (idx j0)) &&& 0x7ff ≠ 0 := hbid0_ne
    simp only [hbid0_ne', ↓reduceIte] at hc0
    rcases hc0 with ⟨hb0_lt, ht0_ok, hkey0, hheavy0⟩
    let b0 := bid0 - 1
    have hmk_norm : ∀ (i : Nat) (hi : i < nC) (hne : assignBid cert.assign i ≠ 0),
        let v := @toVecF N (sliceAt cands vecBits maskV i)
        let word := sliceAt cert.assign 30 0x3fffffff i
        let inv := (word >>> 12) &&& 0x1ffff
        ∃ t : Fin 2,
          (∀ t' : Fin 2, t'.val < t.val → dotF N (UF t') v = 0) ∧
          (dotF N (UF t) v * inv) % P = 1 := by
      intro i hi hne
      have hci := hcands i hi
      dsimp only at hci
      have hne' : (sliceAt cert.assign 30 0x3fffffff i) &&& 0x7ff ≠ 0 := hne
      simp only [hne', ↓reduceIte] at hci
      rcases hci with ⟨_, hti, _, _⟩
      cases Decidable.em ((((sliceAt cert.assign 30 0x3fffffff i) >>> 11) &&& 1) = 0) with
      | inl ht0 =>
        simp only [ht0, ↓reduceIte] at hti
        exact ⟨⟨0, by omega⟩, fun t' hlt => absurd hlt (Nat.not_lt_zero _), hti⟩
      | inr ht0 =>
        simp only [ht0, ↓reduceIte] at hti
        refine ⟨⟨1, by omega⟩, fun t' hlt => ?_, hti.2⟩
        have ht'0 : t'.val = 0 := by omega
        dsimp only [UF]; rw [ht'0]; exact hti.1
    rcases hmk_norm (idx j0) (hidx_lt j0) hbid0_ne with ⟨t0f, hfirst0, hinv0⟩
    have hall_in_b0 : ∀ j : Fin k,
        assignBid cert.assign (idx j) = 0 ∨ assignBid cert.assign (idx j) = b0 + 1 := by
      intro j
      cases Decidable.em (assignBid cert.assign (idx j) = 0) with
      | inl hz => exact Or.inl hz
      | inr hnzj =>
        right
        have hcj := hcands (idx j) (hidx_lt j)
        dsimp only at hcj
        have hnzj' : (sliceAt cert.assign 30 0x3fffffff (idx j)) &&& 0x7ff ≠ 0 := hnzj
        simp only [hnzj', ↓reduceIte] at hcj
        rcases hcj with ⟨hbj_lt, _, hkeyj, _⟩
        rcases hmk_norm (idx j) (hidx_lt j) hnzj with ⟨tjf, hfirstj, hinvj⟩
        have hcol := hcoll j0 j
        rw [hSF_eq j0, hSF_eq j] at hcol
        have hnorm := normKey_eq_of_collinear UF
          (@toVecF N (sliceAt cands vecBits maskV (idx j0)))
          (@toVecF N (sliceAt cands vecBits maskV (idx j)))
          (((sliceAt cert.assign 30 0x3fffffff (idx j0)) >>> 12) &&& 0x1ffff)
          (((sliceAt cert.assign 30 0x3fffffff (idx j)) >>> 12) &&& 0x1ffff)
          t0f tjf hfirst0 hinv0 hfirstj hinvj hcol
        have hk0 := hnorm ⟨0, by omega⟩
        have hk1 := hnorm ⟨1, by omega⟩
        simp only [UF, ↓reduceIte] at hk0
        simp only [UF, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hk1
        have hkeq : keyAt cert.keys b0 = keyAt cert.keys (assignBid cert.assign (idx j) - 1) := by
          change keyAt cert.keys (((sliceAt cert.assign 30 0x3fffffff (idx j0)) &&& 0x7ff) - 1) =
                 keyAt cert.keys (((sliceAt cert.assign 30 0x3fffffff (idx j)) &&& 0x7ff) - 1)
          rw [← hkey0, ← hkeyj, hk0, hk1]
        have hbeq : b0 = assignBid cert.assign (idx j) - 1 :=
          sortedKeys_inj hsort hb0_lt hbj_lt hkeq
        rw [hbeq, Nat.sub_add_cancel (Nat.pos_of_ne_zero hnzj)]
    have hbk0 := hbkts b0 hb0_lt
    dsimp only at hbk0
    cases Decidable.em (sliceAt cert.bmap 12 0xfff b0 = 0) with
    | inl hlight =>
      simp only [hlight, ↓reduceIte] at hbk0
      rw [Nat.zero_add, hzeroCnt_eq, hhist_lane] at hbk0
      have hcount_or : ∀ (n : Nat) (p1 p2 : Nat → Bool),
          countRange n (fun i => p1 i || p2 i) ≤ countRange n p1 + countRange n p2 := by
        intro n p1 p2; induction n with
        | zero => exact Nat.zero_le _
        | succ t it => unfold countRange; cases p1 t <;> cases p2 t <;> simp <;> omega
      have hle_or := card_le_countRange_of_inj
        (fun i => (assignBid cert.assign i == 0) || (assignBid cert.assign i == b0 + 1))
        idx hidx_lt
        (fun j => by
          rcases hall_in_b0 j with h0 | hb1
          · rw [h0]; rfl
          · rw [hb1]; simp only [nat_beq_self, Bool.or_true])
        hidx_inj
      have hsum := hcount_or nC
        (fun i => assignBid cert.assign i == 0)
        (fun i => assignBid cert.assign i == b0 + 1)
      omega
    | inr hheavy =>
      simp only [hheavy, ↓reduceIte] at hbk0
      rcases hheavy0 hheavy with ⟨hhidx_lt, _⟩
      let wb := @toVecF N (sliceAt cert.heavy vecBits maskV (sliceAt cert.bmap 12 0xfff b0 - 1))
      have horth_all : ∀ j : Fin k, dotF N wb (fun x => Zi.phi (s j x)) = 0 := by
        intro j; rw [hSF_eq j]
        have hcj := hcands (idx j) (hidx_lt j)
        dsimp only at hcj
        rcases hall_in_b0 j with h0 | hb1
        · have h0' : (sliceAt cert.assign 30 0x3fffffff (idx j)) &&& 0x7ff = 0 := h0
          simp only [h0', ↓reduceIte] at hcj
          exact hcj.2.2.2 _ hhidx_lt
        · have hnz' : (sliceAt cert.assign 30 0x3fffffff (idx j)) &&& 0x7ff ≠ 0 := by
            change assignBid cert.assign (idx j) ≠ 0; omega
          simp only [hnz', ↓reduceIte] at hcj
          have hsub : ((sliceAt cert.assign 30 0x3fffffff (idx j)) &&& 0x7ff) - 1 = b0 := by
            change assignBid cert.assign (idx j) - 1 = b0; omega
          rw [hsub] at hcj
          exact (hcj.2.2.2 hheavy).2
      have hres := hEO_orth wb horth_all
      rw [hEF_eq, hOF_eq] at hbk0
      rcases hbk0 with hE | hO
      · exact hE hres.1
      · exact hO hres.2
  · -- Case 2: all `s j` are zero in the quotient → all orthogonal to `w0`!
    have horth_all : ∀ j : Fin k, dotF N (@toVecF N w0) (fun x => Zi.phi (s j x)) = 0 := by
      intro j; rw [hSF_eq j]
      have hcj := hcands (idx j) (hidx_lt j)
      dsimp only at hcj
      cases Decidable.em (assignBid cert.assign (idx j) = 0) with
      | inl hz =>
        have hz' : (sliceAt cert.assign 30 0x3fffffff (idx j)) &&& 0x7ff = 0 := hz
        simp only [hz', ↓reduceIte] at hcj
        exact hcj.2.2.1
      | inr hnz =>
        have hnz' : (sliceAt cert.assign 30 0x3fffffff (idx j)) &&& 0x7ff ≠ 0 := hnz
        simp only [hnz', ↓reduceIte] at hcj
        have hz0 := hallz j ⟨0, by omega⟩
        have hz1 := hallz j ⟨1, by omega⟩
        simp only [UF, ↓reduceIte] at hz0
        simp only [UF, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hz1
        rw [hSF_eq j] at hz0 hz1
        cases Decidable.em ((((sliceAt cert.assign 30 0x3fffffff (idx j)) >>> 11) &&& 1) = 0) with
        | inl ht0 =>
          simp only [ht0, ↓reduceIte] at hcj
          rw [hz0, Nat.zero_mul] at hcj; cases hcj.2.1
        | inr ht0 =>
          simp only [ht0, ↓reduceIte] at hcj
          rw [hz1, Nat.zero_mul] at hcj; cases hcj.2.1.2
    have hres := hEO_orth (@toVecF N w0) horth_all
    rw [Bool.or_eq_true] at hw0_b
    rcases hw0_b with hE | hO
    · change Bool.not (Nat.beq (dotHex N w0 ef) 0) = true at hE
      rw [dotHex_eq_dotF, hEF_eq, hres.1] at hE; cases hE
    · change Bool.not (Nat.beq (dotHex N w0 of) 0) = true at hO
      rw [dotHex_eq_dotF, hOF_eq, hres.2] at hO; cases hO

/-- **Master `HexCert` Soundness Theorem (Zero `Classical.choice`, Zero `Array.getD`):**
    If `checkHexCert N m nC B EF OF cands cert = true`, then NO `k`-term stabilizer
    decomposition (`k ≤ 5`, `m + 1 = k`) with pairwise-distinct candidate indices in `cands`
    exists over ANY `Cyclo8Ring R`! -/
theorem checkHexCert_sound {R : Type} [Cyclo8Ring R]
    {N k m nC : Nat} (hk : k ≤ 5) (hmk : m + 1 = k)
    (s : Fin k → Fin N → Zi) (c : Fin k → R) (E O : Fin N → Zi)
    (hl1 : ∀ j x, Zi.l1 (s j x) ≤ 1)
    (hdecomp : ∀ x : Fin N,
      sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (s j x))) =
      Cyclo8Ring.add (Cyclo8Ring.ofZi (E x)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (O x))))
    (B EF OF cands : Nat) (cert : HexCert)
    (hEF : ∀ x : Fin N, @toVecF N EF x = Zi.phi (E x))
    (hOF : ∀ x : Fin N, @toVecF N OF x = Zi.phi (O x))
    (hB_orth : ∀ w : Fin N → Nat, (∀ j : Fin k, dotF N w (fun x => Zi.phi (s j x)) = 0) →
      ∀ i : Fin m, dotF N w (@toVecF N (sliceAt B (N * 17) ((1 <<< (N * 17)) - 1) i.val)) = 0)
    (idx : Fin k → Nat)
    (hidx_lt : ∀ j : Fin k, idx j < nC)
    (hidx_inj : ∀ j1 j2 : Fin k, idx j1 = idx j2 → j1 = j2)
    (hidx_eq : ∀ j : Fin k, ∀ x : Fin N,
      @toVecF N (sliceAt cands (N * 17) ((1 <<< (N * 17)) - 1) (idx j)) x =
      Zi.phi (s j x))
    (hcheck : checkHexCert N m nC B EF OF cands cert = true) :
    False :=
  checkHexCert_sound_gen hk hmk s c E O hl1 hdecomp B EF OF cands cert
    (fun w horth => by
      have hd := dual_orthogonal_of_decomp hk s c E O hl1 hdecomp w horth
      have h1 : @toVecF N EF = fun x => Zi.phi (E x) := funext hEF
      have h2 : @toVecF N OF = fun x => Zi.phi (O x) := funext hOF
      rw [h1, h2]; exact hd)
    hB_orth idx hidx_lt hidx_inj hidx_eq hcheck

end Wirkung.ExactStabilizerRankT5T6.HexBucket
