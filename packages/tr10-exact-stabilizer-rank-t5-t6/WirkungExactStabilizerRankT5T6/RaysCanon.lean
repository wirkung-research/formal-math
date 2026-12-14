import WirkungExactStabilizerRankT5T6.Core

/-!
# Uniform Canonical RREF Classification of `n`-Qubit Stabilizer States

Proves constructively (zero `Classical.choice`, uniform in `n : Nat`):
Every `IsStabilizerState n v` equals `Zi.powI q * canonVec n r` for some global phase
`q : Fin 4` and a canonical MSB-RREF stabilizer descriptor `r : CanonRay n` consisting of:
- `pivots : List (Fin n)` (strictly increasing pivot bit positions, length `k ≤ n`),
- `basis : Fin k → Nat` (minimal element in `V` with highest set bit `pivots[r]`),
- `shift : Nat` (minimal element `xMin` in the affine support `A`, zero at all pivots),
- `lin : Fin k → Fin 4` (linear phases `θ_norm (xMin ^^^ basis r)`),
- `quad : Fin k → Fin k → Bool` (strictly upper-triangular quadratic edge bits).

This immediately yields:
- Exact enumeration of all `1,080` canonical 3-qubit rays (`n = 3`),
- Exact enumeration of all `36,720` canonical 4-qubit rays (`n = 4`),
- Table-free classification of all 5-qubit rays (`n = 5`) into `k = 0..5` charts!
-/

namespace Wirkung.ExactStabilizerRankT5T6.RaysCanon

open Wirkung.ExactStabilizerRankT5T6

/-! ### Bit helpers for MSB-RREF -/

theorem testBit_eq_decide_div_mod (x k : Nat) :
    x.testBit k = decide ((x / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hlt : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hcases : (x / 2 ^ k) % 2 = 0 ∨ (x / 2 ^ k) % 2 = 1 := by omega
  rcases hcases with h | h <;> rw [h] <;> rfl

/-- Highest set bit position of a positive natural number (within `n` bits). -/
def msbPos (n x : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => if x.testBit k then k else msbPos k x

theorem msbPos_lt {n x : Nat} (hn : 0 < n) : msbPos n x < n := by
  induction n with
  | zero => exact False.elim (by omega)
  | succ k ih =>
    unfold msbPos
    cases x.testBit k with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases k with
      | zero => simp [msbPos]
      | succ m => exact Nat.lt_succ_of_lt (ih (Nat.succ_pos m))

theorem msbPos_spec {n x : Nat} (hx0 : 0 < x) (hxn : x < 2 ^ n) :
    x.testBit (msbPos n x) = true ∧ ∀ i, msbPos n x < i → x.testBit i = false := by
  induction n with
  | zero => exact False.elim (by omega)
  | succ k ih =>
    unfold msbPos
    cases htb : x.testBit k with
    | true =>
      simp only [↓reduceIte]
      refine ⟨htb, fun i hi => ?_⟩
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le hxn (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hxk : x < 2 ^ k := by
        -- Since `x < 2^(k+1)` and bit `k` is false, `x < 2^k`!
        have hdiv : x / 2 ^ k < 2 := div_lt_of_lt_mul_c (by rw [← Nat.pow_succ]; exact hxn)
        have hbit : (x / 2 ^ k) % 2 = 0 := by
          rw [testBit_eq_decide_div_mod] at htb
          have hne : (x / 2 ^ k) % 2 ≠ 1 := fun h => by rw [h] at htb; cases htb
          omega
        have hq0 : x / 2 ^ k = 0 := by generalize x / 2 ^ k = q at hdiv hbit ⊢; omega
        exact lt_of_div_eq_zero_c (Nat.two_pow_pos k) hq0
      rcases ih hxk with ⟨h1, h2⟩
      exact ⟨h1, h2⟩

theorem xor_lt_of_same_msb {x y p : Nat}
    (hx : x.testBit p = true) (hy : y.testBit p = true)
    (hxhi : ∀ i, p < i → x.testBit i = false)
    (hyhi : ∀ i, p < i → y.testBit i = false) :
    x ^^^ y < 2 ^ p := by
  -- Every bit `i ≥ p` of `x ^^^ y` is `false`!
  have hzero : ∀ i, p ≤ i → (x ^^^ y).testBit i = false := by
    intro i hi
    rw [Nat.testBit_xor]
    cases Decidable.em (i = p) with
    | inl h => subst h; rw [hx, hy]; rfl
    | inr h => rw [hxhi i (by omega), hyhi i (by omega)]; rfl
  -- Prove `z < 2^p` from `∀ i ≥ p, z.testBit i = false`
  suffices ∀ (m z : Nat), (∀ i, m ≤ i → z.testBit i = false) → z < 2 ^ m from this p (x ^^^ y) hzero
  intro m
  induction m with
  | zero =>
    intro z hz
    have : z = 0 := by apply Nat.eq_of_testBit_eq; intro i; rw [hz i (Nat.zero_le _), Nat.zero_testBit]
    omega
  | succ k ih =>
    intro z hz
    have hd := ih (z / 2) (fun i hi => by rw [Nat.testBit_div_two]; exact hz (i + 1) (by omega))
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

theorem lt_of_testBit_lt {x y p : Nat}
    (hx : x.testBit p = false) (hy : y.testBit p = true)
    (hhi : ∀ i, p < i → x.testBit i = y.testBit i) : x < y := by
  -- Compare `x / 2^p` and `y / 2^p`: their bits above `0` agree, and bit `0` of `x/2^p` is `0` while `y/2^p` is `1`!
  have hdiv : ∀ (k a b : Nat), a.testBit k = false → b.testBit k = true →
      (∀ i, k < i → a.testBit i = b.testBit i) → a < b := by
    intro k
    induction k with
    | zero =>
      intro a b ha hb hhi'
      have heq : a / 2 = b / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_div_two, Nat.testBit_div_two]; exact hhi' (i + 1) (by omega)
      rw [Nat.testBit_zero] at ha hb
      have ha0 : a % 2 = 0 := by
        have hne : a % 2 ≠ 1 := fun h => by rw [h] at ha; cases ha
        omega
      have hb1 : b % 2 = 1 := of_decide_eq_true hb
      omega
    | succ m ih =>
      intro a b ha hb hhi'
      have hlt : a / 2 < b / 2 := ih (a / 2) (b / 2)
        (by rw [Nat.testBit_div_two]; exact ha)
        (by rw [Nat.testBit_div_two]; exact hb)
        (fun i hi => by rw [Nat.testBit_div_two, Nat.testBit_div_two]; exact hhi' (i + 1) (by omega))
      omega
  exact hdiv p x y hx hy hhi

/-! ### Constructive minimal element in `Fin (2^n)` satisfying a predicate -/

def findMinFin (N : Nat) (P : Fin N → Bool) : Option (Fin N) :=
  (List.finRange N).find? P

private theorem findMinFin_some {N : Nat} {P : Fin N → Bool} {x : Fin N}
    (h : findMinFin N P = some x) :
    P x = true ∧ ∀ y : Fin N, y.val < x.val → P y = false := by
  -- Prove for general prefix list `List.finRange` via a direct index-ordered lemma
  have hgen : ∀ (l : List (Fin N)) (a : Fin N), l.find? P = some a →
      P a = true ∧ ∀ y ∈ l, y.val < a.val →
        (∀ i j : Nat, (hi : i < l.length) → (hj : j < l.length) → i < j → (l.get ⟨i, hi⟩).val < (l.get ⟨j, hj⟩).val) →
        P y = false := by
    intro l
    induction l with
    | nil => intro _ hc; cases hc
    | cons hd tl ih =>
      intro a hc; dsimp only [List.find?] at hc
      cases hhd : P hd with
      | true =>
        rw [hhd] at hc; injection hc with heq; subst heq
        refine ⟨hhd, fun y hy hlt hmono => ?_⟩
        cases hy with
        | head => omega
        | tail _ hmem =>
          rcases List.get_of_mem hmem with ⟨⟨idx, hidx⟩, rfl⟩
          have h0 := hmono 0 (idx + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hidx) (Nat.zero_lt_succ _)
          dsimp only [List.get] at h0; omega
      | false =>
        rw [hhd] at hc
        rcases ih a hc with ⟨hPa, hlt_tl⟩
        refine ⟨hPa, fun y hy hlt hmono => ?_⟩
        cases hy with
        | head => exact hhd
        | tail _ hmem =>
          exact hlt_tl y hmem hlt (fun i j hi hj hij => by
            have := hmono (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
            exact this)
  rcases hgen (List.finRange N) x h with ⟨hPx, hmin⟩
  refine ⟨hPx, fun y hy => hmin y (List.mem_finRange y) hy ?_⟩
  intro i j hi hj hij
  have hgi : ((List.finRange N).get ⟨i, hi⟩).val = i := by simp
  have hgj : ((List.finRange N).get ⟨j, hj⟩).val = j := by simp
  rw [hgi, hgj]; exact hij

private theorem findMinFin_none {N : Nat} {P : Fin N → Bool}
    (h : findMinFin N P = none) : ∀ y : Fin N, P y = false := by
  have hgen : ∀ (l : List (Fin N)), l.find? P = none → ∀ y ∈ l, P y = false := by
    intro l; induction l with
    | nil => intro _ _ hm; cases hm
    | cons hd tl ih =>
      intro hc y hm; dsimp only [List.find?] at hc
      cases hhd : P hd with
      | true => rw [hhd] at hc; cases hc
      | false =>
        rw [hhd] at hc
        cases hm with
        | head => exact hhd
        | tail _ hm' => exact ih hc y hm'
  intro y; exact hgen (List.finRange N) h y (List.mem_finRange y)

/-! ### Canonical MSB-RREF subspace descriptor & quadratic phase evaluation -/

/-- Canonical MSB-RREF basis of a linear subspace `V : Fin (2^n) → Bool`:
    for each bit `p < n`, `rowOpt p` is the minimal `u ∈ V` with `2^p ≤ u < 2^(p+1)`, if any. -/
def rrefRowOpt (n : Nat) (V : Fin (2 ^ n) → Bool) (p : Fin n) : Option (Fin (2 ^ n)) :=
  findMinFin (2 ^ n) (fun u => V u && decide (2 ^ p.val ≤ u.val) && decide (u.val < 2 ^ (p.val + 1)))

/-- Collect active pivot rows in increasing order of `p : Fin n`. -/
def rrefRows (n : Nat) (V : Fin (2 ^ n) → Bool) : List (Fin n × Fin (2 ^ n)) :=
  (List.finRange n).filterMap fun p => (rrefRowOpt n V p).map fun u => (p, u)

/-- Evaluate `⊕_{r < k, bit r of c = 1} basis r`. -/
def xorLin : (k : Nat) → (Fin k → Nat) → Nat → Nat
  | 0, _, _ => 0
  | r + 1, basis, c =>
    xorLin r (fun i => basis ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) c ^^^
      (if c.testBit r then basis ⟨r, Nat.lt_succ_self r⟩ else 0)

theorem xorLin_lt {n k : Nat} (basis : Fin k → Nat) (hb : ∀ r, basis r < 2 ^ n) (c : Nat) :
    xorLin k basis c < 2 ^ n := by
  induction k with
  | zero => exact Nat.two_pow_pos n
  | succ r ih =>
    unfold xorLin
    have h1 := ih (fun i => basis ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hb _)
    cases c.testBit r with
    | true => simp only [↓reduceIte]; exact Nat.xor_lt_two_pow h1 (hb ⟨r, Nat.lt_succ_self r⟩)
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]; exact h1

/-- Count quadratic edges `(i, r)` with `i < r`, `c.testBit i = true`, and `quad i r = true`. -/
def countEdges : (r : Nat) → (Fin r → Bool) → Nat → Nat
  | 0, _, _ => 0
  | m + 1, q, c =>
    countEdges m (fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) c +
      (if c.testBit m && q ⟨m, Nat.lt_succ_self m⟩ then 1 else 0)

/-- Evaluate normalized quadratic phase `θ_norm` on `k` basis vectors at mask `c`. -/
def quadPhase : (k : Nat) → (Fin k → Fin 4) → (Fin k → Fin k → Bool) → Nat → Nat
  | 0, _, _, _ => 0
  | r + 1, lin, quad, c =>
    (quadPhase r (fun i => lin ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
       (fun i j => quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) c +
     (if c.testBit r then
        (lin ⟨r, Nat.lt_succ_self r⟩).val +
        2 * countEdges r (fun i => quad ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r, Nat.lt_succ_self r⟩) c
      else 0)) % 4

theorem xorLin_low {k : Nat} (basis : Fin k → Nat) (c1 c2 : Nat)
    (h : ∀ i, i < k → c1.testBit i = c2.testBit i) :
    xorLin k basis c1 = xorLin k basis c2 := by
  induction k with
  | zero => rfl
  | succ r ih =>
    unfold xorLin
    rw [ih _ (fun i hi => h i (Nat.lt_succ_of_lt hi)), h r (Nat.lt_succ_self r)]

theorem countEdges_low {r : Nat} (q : Fin r → Bool) (c1 c2 : Nat)
    (h : ∀ i, i < r → c1.testBit i = c2.testBit i) :
    countEdges r q c1 = countEdges r q c2 := by
  induction r with
  | zero => rfl
  | succ m ih =>
    unfold countEdges
    rw [ih _ (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem quadPhase_low {k : Nat} (lin : Fin k → Fin 4) (quad : Fin k → Fin k → Bool) (c1 c2 : Nat)
    (h : ∀ i, i < k → c1.testBit i = c2.testBit i) :
    quadPhase k lin quad c1 = quadPhase k lin quad c2 := by
  induction k with
  | zero => rfl
  | succ r ih =>
    unfold quadPhase
    rw [ih _ _ (fun i hi => h i (Nat.lt_succ_of_lt hi)), h r (Nat.lt_succ_self r),
        countEdges_low _ c1 c2 (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem xorLin_pow2 {k : Nat} (basis : Fin k → Nat) (r : Fin k) :
    xorLin k basis (2 ^ r.val) = basis r := by
  induction k with
  | zero => exact Fin.elim0 r
  | succ m ih =>
    unfold xorLin
    cases Decidable.em (r.val = m) with
    | inl hrm =>
      have htb : (2 ^ r.val).testBit m = true := by rw [hrm, Nat.testBit_two_pow_self]
      have hzero : xorLin m (fun i => basis ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (2 ^ r.val) = 0 := by
        have : xorLin m (fun i => basis ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (2 ^ r.val) =
               xorLin m (fun i => basis ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) 0 := by
          apply xorLin_low; intro i hi
          rw [Nat.testBit_two_pow, Nat.zero_testBit]; simp [show r.val ≠ i by omega]
        rw [this]
        have h0 : ∀ (t : Nat) (bs : Fin t → Nat), xorLin t bs 0 = 0 := by
          intro t; induction t with
          | zero => intro _; rfl
          | succ j ij => intro bs; unfold xorLin; rw [Nat.zero_testBit]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]; exact ij _
        exact h0 m _
      rw [hzero, htb]; simp only [↓reduceIte, Nat.zero_xor]
      congr 1; exact Fin.ext hrm.symm
    | inr hrm =>
      have hlt : r.val < m := by have := r.isLt; omega
      have htb : (2 ^ r.val).testBit m = false := by
        rw [Nat.testBit_two_pow]; simp [show r.val ≠ m by omega]
      rw [htb]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
      exact ih (fun i => basis ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨r.val, hlt⟩

theorem xorLin_zero {k : Nat} (basis : Fin k → Nat) : xorLin k basis 0 = 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold xorLin; rw [Nat.zero_testBit]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
    exact ih _

theorem xorLin_xor {k : Nat} (basis : Fin k → Nat) (c1 c2 : Nat) :
    xorLin k basis (c1 ^^^ c2) = xorLin k basis c1 ^^^ xorLin k basis c2 := by
  induction k with
  | zero => unfold xorLin; rfl
  | succ m ih =>
    unfold xorLin
    rw [ih, Nat.testBit_xor]
    cases c1.testBit m <;> cases c2.testBit m <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor,
                 Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
    all_goals
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor, Nat.zero_testBit]
      cases (xorLin m (fun i => basis ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) c1).testBit i <;>
      cases (xorLin m (fun i => basis ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) c2).testBit i <;>
      cases (basis ⟨m, Nat.lt_succ_self m⟩).testBit i <;> rfl

/-- **Universal Quadratic Phase Formula (`evalQuad`):**
    If `xMin + xorLin k basis c ∈ supp` for all `c`, `θ` satisfies `hd2`/`hd3`, and
    `θ0 = (θ xMin).val`, then for EVERY `c : Nat`:
    `((θ (xMin ^^^ xorLin k basis c)).val + 4 - θ0) % 4 = quadPhase k lin quad c`! -/
theorem theta_eq_quadPhase {n k : Nat}
    (supp : Fin (2 ^ n) → Bool) (θ : Fin (2 ^ n) → Fin 4)
    (haff : ∀ a b c : Fin (2 ^ n), supp a = true → supp b = true → supp c = true →
      supp ⟨a.val ^^^ b.val ^^^ c.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow a.isLt b.isLt) c.isLt⟩ = true)
    (hd2 : ∀ o a b : Fin (2 ^ n), supp o = true → supp a = true → supp b = true →
      ((θ ⟨o.val ^^^ a.val ^^^ b.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow o.isLt a.isLt) b.isLt⟩).val +
       (θ o).val + 3 * (θ a).val + 3 * (θ b).val) % 2 = 0)
    (hd3 : ∀ o a b c : Fin (2 ^ n), supp o = true → supp a = true → supp b = true → supp c = true →
      ((θ ⟨a.val ^^^ b.val ^^^ c.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow a.isLt b.isLt) c.isLt⟩).val +
       (θ a).val + (θ b).val + (θ c).val) % 4 =
      ((θ ⟨o.val ^^^ a.val ^^^ b.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow o.isLt a.isLt) b.isLt⟩).val +
       (θ ⟨o.val ^^^ a.val ^^^ c.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow o.isLt a.isLt) c.isLt⟩).val +
       (θ ⟨o.val ^^^ b.val ^^^ c.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow o.isLt b.isLt) c.isLt⟩).val +
       (θ o).val) % 4)
    (xMin : Fin (2 ^ n)) (hxMin : supp xMin = true)
    (basis : Fin k → Nat) (hb_lt : ∀ r, basis r < 2 ^ n)
    (hb_supp : ∀ r, supp ⟨xMin.val ^^^ basis r, Nat.xor_lt_two_pow xMin.isLt (hb_lt r)⟩ = true) :
    let pt : Nat → Fin (2 ^ n) := fun c =>
      ⟨xMin.val ^^^ xorLin k basis c, Nat.xor_lt_two_pow xMin.isLt (xorLin_lt basis hb_lt c)⟩
    let θn : Fin (2 ^ n) → Nat := fun x => ((θ x).val + 4 - (θ xMin).val) % 4
    let lin : Fin k → Fin 4 := fun r =>
      ⟨θn ⟨xMin.val ^^^ basis r, Nat.xor_lt_two_pow xMin.isLt (hb_lt r)⟩, Nat.mod_lt _ (by decide)⟩
    let quad : Fin k → Fin k → Bool := fun i j =>
      ((θn ⟨xMin.val ^^^ basis i ^^^ basis j,
            Nat.xor_lt_two_pow (Nat.xor_lt_two_pow xMin.isLt (hb_lt i)) (hb_lt j)⟩ +
        3 * (lin i).val + 3 * (lin j).val) % 4) == 2
    (∀ c, supp (pt c) = true) ∧ (∀ c, θn (pt c) = quadPhase k lin quad c) := by
  intro pt θn lin quad
  -- First prove `∀ c, supp (pt c) = true` by induction on `k`!
  have hsupp_all : ∀ (m : Nat) (bs : Fin m → Nat) (hlt : ∀ r, bs r < 2 ^ n),
      (∀ r, supp ⟨xMin.val ^^^ bs r, Nat.xor_lt_two_pow xMin.isLt (hlt r)⟩ = true) →
      ∀ c, supp ⟨xMin.val ^^^ xorLin m bs c, Nat.xor_lt_two_pow xMin.isLt (xorLin_lt bs hlt c)⟩ = true := by
    intro m
    induction m with
    | zero =>
      intro bs hlt _ c
      have heq : (⟨xMin.val ^^^ xorLin 0 bs c, Nat.xor_lt_two_pow xMin.isLt (xorLin_lt bs hlt c)⟩ : Fin (2 ^ n)) = xMin := by
        apply Fin.ext; dsimp only [xorLin]; rw [Nat.xor_zero]
      rw [heq]; exact hxMin
    | succ r ih =>
      intro bs hlt hsupp c
      have hpre := ih (fun i => bs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hlt _) (fun i => hsupp _) c
      cases hbit : c.testBit r with
      | false =>
        have heq : (⟨xMin.val ^^^ xorLin (r + 1) bs c,
            Nat.xor_lt_two_pow xMin.isLt (xorLin_lt bs hlt c)⟩ : Fin (2 ^ n)) =
            ⟨xMin.val ^^^ xorLin r (fun i => bs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) c,
             Nat.xor_lt_two_pow xMin.isLt (xorLin_lt _ (fun i => hlt _) c)⟩ := by
          apply Fin.ext; dsimp only [xorLin]; rw [hbit]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
        rw [heq]; exact hpre
      | true =>
        have heq : (⟨xMin.val ^^^ xorLin (r + 1) bs c,
            Nat.xor_lt_two_pow xMin.isLt (xorLin_lt bs hlt c)⟩ : Fin (2 ^ n)) =
            ⟨xMin.val ^^^ (xMin.val ^^^ xorLin r (fun i => bs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) c) ^^^
             (xMin.val ^^^ bs ⟨r, Nat.lt_succ_self r⟩),
             Nat.xor_lt_two_pow (Nat.xor_lt_two_pow xMin.isLt (Nat.xor_lt_two_pow xMin.isLt (xorLin_lt _ (fun i => hlt _) c)))
               (Nat.xor_lt_two_pow xMin.isLt (hlt ⟨r, Nat.lt_succ_self r⟩))⟩ := by
          apply Fin.ext; dsimp only [xorLin]; rw [hbit]; simp only [↓reduceIte]
          apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
          cases xMin.val.testBit i <;>
          cases (xorLin r (fun j => bs ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) c).testBit i <;>
          cases (bs ⟨r, Nat.lt_succ_self r⟩).testBit i <;> rfl
        rw [heq]; exact haff xMin _ _ hxMin hpre (hsupp ⟨r, Nat.lt_succ_self r⟩)
  have hpt_supp : ∀ c, supp (pt c) = true := hsupp_all k basis hb_lt hb_supp
  refine ⟨hpt_supp, ?_⟩
  -- Prove `θn` satisfies the exact additive-difference law `δ_r(c) = 2 * countEdges r q c (mod 4)`!
  have hθn_zero : θn xMin = 0 := by dsimp only [θn]; have := (θ xMin).isLt; omega
  have hθn_d2 : ∀ a b : Fin (2 ^ n), supp a = true → supp b = true →
      (θn ⟨xMin.val ^^^ a.val ^^^ b.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow xMin.isLt a.isLt) b.isLt⟩ +
       3 * θn a + 3 * θn b) % 2 = 0 := by
    intro a b ha hb
    have h2 := hd2 xMin a b hxMin ha hb
    have haux : ∀ o x1 x2 x3 : Fin 4,
        (x1.val + o.val + 3 * x2.val + 3 * x3.val) % 2 = 0 →
        ((x1.val + 4 - o.val) % 4 + 3 * ((x2.val + 4 - o.val) % 4) + 3 * ((x3.val + 4 - o.val) % 4)) % 2 = 0 := by
      decide
    exact haux (θ xMin) _ (θ a) (θ b) h2
  have hθn_d3 : ∀ a b c : Fin (2 ^ n), supp a = true → supp b = true → supp c = true →
      (θn ⟨a.val ^^^ b.val ^^^ c.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow a.isLt b.isLt) c.isLt⟩ +
       θn a + θn b + θn c) % 4 =
      (θn ⟨xMin.val ^^^ a.val ^^^ b.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow xMin.isLt a.isLt) b.isLt⟩ +
       θn ⟨xMin.val ^^^ a.val ^^^ c.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow xMin.isLt a.isLt) c.isLt⟩ +
       θn ⟨xMin.val ^^^ b.val ^^^ c.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow xMin.isLt b.isLt) c.isLt⟩) % 4 := by
    intro a b c ha hb hc
    have h3 := hd3 xMin a b c hxMin ha hb hc
    have hshift : ∀ (o x : Fin 4), ((x.val + 4 - o.val) % 4 + o.val) % 4 = x.val := by decide
    have hstep : ∀ (o a1 a2 a3 a4 b1 b2 b3 : Fin 4),
        (a1.val + a2.val + a3.val + a4.val) % 4 = (b1.val + b2.val + b3.val + o.val) % 4 →
        ((a1.val + 4 - o.val) % 4 + (a2.val + 4 - o.val) % 4 + (a3.val + 4 - o.val) % 4 + (a4.val + 4 - o.val) % 4) % 4 =
        ((b1.val + 4 - o.val) % 4 + (b2.val + 4 - o.val) % 4 + (b3.val + 4 - o.val) % 4) % 4 := by
      intro o a1 a2 a3 a4 b1 b2 b3 h
      have h1 := hshift o a1; have h2 := hshift o a2; have h3' := hshift o a3; have h4 := hshift o a4
      have h5 := hshift o b1; have h6 := hshift o b2; have h7 := hshift o b3
      generalize (a1.val + 4 - o.val) % 4 = u1 at h1 ⊢
      generalize (a2.val + 4 - o.val) % 4 = u2 at h2 ⊢
      generalize (a3.val + 4 - o.val) % 4 = u3 at h3' ⊢
      generalize (a4.val + 4 - o.val) % 4 = u4 at h4 ⊢
      generalize (b1.val + 4 - o.val) % 4 = v1 at h5 ⊢
      generalize (b2.val + 4 - o.val) % 4 = v2 at h6 ⊢
      generalize (b3.val + 4 - o.val) % 4 = v3 at h7 ⊢
      omega
    exact hstep (θ xMin) _ (θ a) (θ b) (θ c) _ _ _ h3
  -- Helper: for any `m ≤ r.val` (`r : Fin k`), `δ(u_m, r) = 2 * countEdges m (quad · r) c (mod 4)`!
  have hdelta : ∀ (m : Nat) (r : Fin k) (hm : m ≤ r.val) (c : Nat),
      (θn ⟨xMin.val ^^^ (xorLin m (fun i => basis ⟨i.val, by omega⟩) c ^^^ basis r),
           Nat.xor_lt_two_pow xMin.isLt (Nat.xor_lt_two_pow (xorLin_lt _ (fun i => hb_lt _) c) (hb_lt r))⟩ +
       3 * θn ⟨xMin.val ^^^ xorLin m (fun i => basis ⟨i.val, by omega⟩) c,
           Nat.xor_lt_two_pow xMin.isLt (xorLin_lt _ (fun i => hb_lt _) c)⟩ +
       3 * (lin r).val) % 4 =
      (2 * countEdges m (fun i => quad ⟨i.val, by omega⟩ r) c) % 4 := by
    intro m
    induction m with
    | zero =>
      intro r hm c
      have heq1 : (⟨xMin.val ^^^ (xorLin 0 (fun i => basis ⟨i.val, by omega⟩) c ^^^ basis r),
          Nat.xor_lt_two_pow xMin.isLt (Nat.xor_lt_two_pow (xorLin_lt _ (fun i => hb_lt _) c) (hb_lt r))⟩ : Fin (2 ^ n)) =
          ⟨xMin.val ^^^ basis r, Nat.xor_lt_two_pow xMin.isLt (hb_lt r)⟩ := by
        apply Fin.ext; dsimp only [xorLin]; rw [Nat.zero_xor]
      have heq2 : (⟨xMin.val ^^^ xorLin 0 (fun i => basis ⟨i.val, by omega⟩) c,
          Nat.xor_lt_two_pow xMin.isLt (xorLin_lt _ (fun i => hb_lt _) c)⟩ : Fin (2 ^ n)) = xMin := by
        apply Fin.ext; dsimp only [xorLin]; rw [Nat.xor_zero]
      rw [heq1, heq2, hθn_zero]
      dsimp only [countEdges, lin]; omega
    | succ m ih =>
      intro r hm c
      have hm_lt_k : m < k := by have := r.isLt; omega
      let bsM : Fin m → Nat := fun i => basis ⟨i.val, by omega⟩
      let uM : Nat := xorLin m bsM c
      have huM_lt : uM < 2 ^ n := xorLin_lt bsM (fun i => hb_lt _) c
      cases hbit : c.testBit m with
      | false =>
        have hxor : xorLin (m + 1) (fun i => basis ⟨i.val, by omega⟩) c = uM := by
          unfold xorLin; rw [hbit]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]; rfl
        have hcnt : countEdges (m + 1) (fun i => quad ⟨i.val, by omega⟩ r) c =
            countEdges m (fun i => quad ⟨i.val, by omega⟩ r) c := by
          change countEdges m (fun i => quad ⟨i.val, by omega⟩ r) c +
            (if c.testBit m && quad ⟨m, hm_lt_k⟩ r then 1 else 0) = _
          rw [hbit]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [hcnt]
        have heq1 : (⟨xMin.val ^^^ (xorLin (m + 1) (fun i => basis ⟨i.val, by omega⟩) c ^^^ basis r),
            Nat.xor_lt_two_pow xMin.isLt (Nat.xor_lt_two_pow (xorLin_lt _ (fun i => hb_lt _) c) (hb_lt r))⟩ : Fin (2 ^ n)) =
            ⟨xMin.val ^^^ (uM ^^^ basis r), Nat.xor_lt_two_pow xMin.isLt (Nat.xor_lt_two_pow huM_lt (hb_lt r))⟩ :=
          Fin.ext (by dsimp only; rw [hxor])
        have heq2 : (⟨xMin.val ^^^ xorLin (m + 1) (fun i => basis ⟨i.val, by omega⟩) c,
            Nat.xor_lt_two_pow xMin.isLt (xorLin_lt _ (fun i => hb_lt _) c)⟩ : Fin (2 ^ n)) =
            ⟨xMin.val ^^^ uM, Nat.xor_lt_two_pow xMin.isLt huM_lt⟩ :=
          Fin.ext (by dsimp only; rw [hxor])
        rw [heq1, heq2]
        exact ih r (by omega) c
      | true =>
        have hxor : xorLin (m + 1) (fun i => basis ⟨i.val, by omega⟩) c = uM ^^^ basis ⟨m, hm_lt_k⟩ := by
          unfold xorLin; rw [hbit]; simp only [↓reduceIte]; rfl
        have hcnt : countEdges (m + 1) (fun i => quad ⟨i.val, by omega⟩ r) c =
            countEdges m (fun i => quad ⟨i.val, by omega⟩ r) c + (if quad ⟨m, hm_lt_k⟩ r then 1 else 0) := by
          change countEdges m (fun i => quad ⟨i.val, by omega⟩ r) c +
            (if c.testBit m && quad ⟨m, hm_lt_k⟩ r then 1 else 0) = _
          rw [hbit]; simp only [Bool.true_and]
        rw [hcnt]
        have hih := ih r (by omega) c
        -- Apply `hθn_d3` to `a = xMin ^^^ uM`, `b = xMin ^^^ basis m`, `c' = xMin ^^^ basis r`!
        let a : Fin (2 ^ n) := ⟨xMin.val ^^^ uM, Nat.xor_lt_two_pow xMin.isLt huM_lt⟩
        let b : Fin (2 ^ n) := ⟨xMin.val ^^^ basis ⟨m, hm_lt_k⟩, Nat.xor_lt_two_pow xMin.isLt (hb_lt ⟨m, hm_lt_k⟩)⟩
        let cp : Fin (2 ^ n) := ⟨xMin.val ^^^ basis r, Nat.xor_lt_two_pow xMin.isLt (hb_lt r)⟩
        have ha_s : supp a = true := hsupp_all m bsM (fun i => hb_lt _) (fun i => hb_supp _) c
        have hb_s : supp b = true := hb_supp ⟨m, hm_lt_k⟩
        have hc_s : supp cp = true := hb_supp r
        have hd3' := hθn_d3 a b cp ha_s hb_s hc_s
        have hd2' := hθn_d2 b cp hb_s hc_s
        -- Identify the 4 XOR combinations cleanly
        have habc : (⟨a.val ^^^ b.val ^^^ cp.val,
            Nat.xor_lt_two_pow (Nat.xor_lt_two_pow a.isLt b.isLt) cp.isLt⟩ : Fin (2 ^ n)) =
            ⟨xMin.val ^^^ (xorLin (m + 1) (fun i => basis ⟨i.val, by omega⟩) c ^^^ basis r),
             Nat.xor_lt_two_pow xMin.isLt (Nat.xor_lt_two_pow (xorLin_lt _ (fun i => hb_lt _) c) (hb_lt r))⟩ := by
          apply Fin.ext; dsimp only [a, b, cp]; rw [hxor]
          apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
          cases xMin.val.testBit i <;> cases uM.testBit i <;>
          cases (basis ⟨m, hm_lt_k⟩).testBit i <;> cases (basis r).testBit i <;> rfl
        have h_xab : (⟨xMin.val ^^^ a.val ^^^ b.val,
            Nat.xor_lt_two_pow (Nat.xor_lt_two_pow xMin.isLt a.isLt) b.isLt⟩ : Fin (2 ^ n)) =
            ⟨xMin.val ^^^ xorLin (m + 1) (fun i => basis ⟨i.val, by omega⟩) c,
             Nat.xor_lt_two_pow xMin.isLt (xorLin_lt _ (fun i => hb_lt _) c)⟩ := by
          apply Fin.ext; dsimp only [a, b]; rw [hxor]
          apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
          cases xMin.val.testBit i <;> cases uM.testBit i <;> cases (basis ⟨m, hm_lt_k⟩).testBit i <;> rfl
        have h_xac : (⟨xMin.val ^^^ a.val ^^^ cp.val,
            Nat.xor_lt_two_pow (Nat.xor_lt_two_pow xMin.isLt a.isLt) cp.isLt⟩ : Fin (2 ^ n)) =
            ⟨xMin.val ^^^ (uM ^^^ basis r), Nat.xor_lt_two_pow xMin.isLt (Nat.xor_lt_two_pow huM_lt (hb_lt r))⟩ := by
          apply Fin.ext; dsimp only [a, cp]
          apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
          cases xMin.val.testBit i <;> cases uM.testBit i <;> cases (basis r).testBit i <;> rfl
        have h_xbc : (⟨xMin.val ^^^ b.val ^^^ cp.val,
            Nat.xor_lt_two_pow (Nat.xor_lt_two_pow xMin.isLt b.isLt) cp.isLt⟩ : Fin (2 ^ n)) =
            ⟨xMin.val ^^^ basis ⟨m, hm_lt_k⟩ ^^^ basis r,
             Nat.xor_lt_two_pow (Nat.xor_lt_two_pow xMin.isLt (hb_lt ⟨m, hm_lt_k⟩)) (hb_lt r)⟩ := by
          apply Fin.ext; dsimp only [b, cp]
          apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
          cases xMin.val.testBit i <;> cases (basis ⟨m, hm_lt_k⟩).testBit i <;> cases (basis r).testBit i <;> rfl
        rw [habc, h_xab, h_xac, h_xbc] at hd3'
        rw [h_xbc] at hd2'
        -- Also express `quad ⟨m, hm_lt_k⟩ r` via `hd2'`
        have hq_val : (θn ⟨xMin.val ^^^ basis ⟨m, hm_lt_k⟩ ^^^ basis r,
              Nat.xor_lt_two_pow (Nat.xor_lt_two_pow xMin.isLt (hb_lt ⟨m, hm_lt_k⟩)) (hb_lt r)⟩ +
            3 * (lin ⟨m, hm_lt_k⟩).val + 3 * (lin r).val) % 4 =
            if quad ⟨m, hm_lt_k⟩ r then 2 else 0 := by
          dsimp only [quad, lin, b, cp] at hd2' ⊢
          have h2_of_mod2 : ∀ s : Nat, s % 2 = 0 → s % 4 = if (s % 4 == 2) then 2 else 0 := fun s hs => by
            have : s % 4 = 0 ∨ s % 4 = 2 := by omega
            rcases this with h | h <;> rw [h] <;> rfl
          exact h2_of_mod2 _ hd2'
        dsimp only [lin, a, b, cp] at hd3' hih hq_val ⊢
        cases hq : quad ⟨m, hm_lt_k⟩ r with
        | false =>
          rw [hq] at hq_val; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hq_val ⊢
          have h0 : ∀ (t1 t2 t3 t4 t5 t6 t7 cnt : Nat),
              (t1 + t2 + t3 + t4) % 4 = (t5 + t6 + t7) % 4 →
              (t6 + 3 * t2 + 3 * t4) % 4 = (2 * cnt) % 4 →
              (t7 + 3 * t3 + 3 * t4) % 4 = 0 →
              (t1 + 3 * t5 + 3 * t4) % 4 = (2 * cnt) % 4 := by intro _ _ _ _ _ _ _ _ _ _ _; omega
          exact h0 _ _ _ _ _ _ _ _ hd3' hih hq_val
        | true =>
          rw [hq] at hq_val; simp only [↓reduceIte] at hq_val ⊢
          have h2 : ∀ (t1 t2 t3 t4 t5 t6 t7 cnt : Nat),
              (t1 + t2 + t3 + t4) % 4 = (t5 + t6 + t7) % 4 →
              (t6 + 3 * t2 + 3 * t4) % 4 = (2 * cnt) % 4 →
              (t7 + 3 * t3 + 3 * t4) % 4 = 2 →
              (t1 + 3 * t5 + 3 * t4) % 4 = (2 * (cnt + 1)) % 4 := by intro _ _ _ _ _ _ _ _ _ _ _; omega
          exact h2 _ _ _ _ _ _ _ _ hd3' hih hq_val
  -- Now prove `∀ m (hm : m ≤ k) c, θn (xMin ^^^ xorLin m ... c) = quadPhase m ... c` by induction on `m`!
  have hmain : ∀ (m : Nat) (hm : m ≤ k) (c : Nat),
      θn ⟨xMin.val ^^^ xorLin m (fun i => basis ⟨i.val, by omega⟩) c,
          Nat.xor_lt_two_pow xMin.isLt (xorLin_lt _ (fun i => hb_lt _) c)⟩ =
      quadPhase m (fun i => lin ⟨i.val, by omega⟩) (fun i j => quad ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) c := by
    intro m
    induction m with
    | zero =>
      intro hm c
      have heq : (⟨xMin.val ^^^ xorLin 0 (fun i => basis ⟨i.val, by omega⟩) c,
          Nat.xor_lt_two_pow xMin.isLt (xorLin_lt _ (fun i => hb_lt _) c)⟩ : Fin (2 ^ n)) = xMin := by
        apply Fin.ext; dsimp only [xorLin]; rw [Nat.xor_zero]
      rw [heq, hθn_zero]; rfl
    | succ r ih =>
      intro hr c
      have hpre := ih (by omega) c
      cases hbit : c.testBit r with
      | false =>
        have hxor : xorLin (r + 1) (fun i => basis ⟨i.val, by omega⟩) c =
            xorLin r (fun i => basis ⟨i.val, by omega⟩) c := by
          change xorLin r (fun i => basis ⟨i.val, by omega⟩) c ^^^ (if c.testBit r then basis ⟨r, hr⟩ else 0) = _
          rw [hbit]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
        have heq : (⟨xMin.val ^^^ xorLin (r + 1) (fun i => basis ⟨i.val, by omega⟩) c,
            Nat.xor_lt_two_pow xMin.isLt (xorLin_lt _ (fun i => hb_lt _) c)⟩ : Fin (2 ^ n)) =
            ⟨xMin.val ^^^ xorLin r (fun i => basis ⟨i.val, by omega⟩) c,
             Nat.xor_lt_two_pow xMin.isLt (xorLin_lt _ (fun i => hb_lt _) c)⟩ :=
          Fin.ext (by dsimp only; rw [hxor])
        rw [heq, hpre]
        change _ = (quadPhase r (fun i => lin ⟨i.val, by omega⟩)
                     (fun i j => quad ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) c +
                    if c.testBit r then _ else 0) % 4
        rw [hbit]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hlt : quadPhase r (fun i => lin ⟨i.val, by omega⟩) (fun i j => quad ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) c < 4 := by
          cases r with
          | zero => dsimp only [quadPhase]; decide
          | succ _ => dsimp only [quadPhase]; exact Nat.mod_lt _ (by decide)
        exact (Nat.mod_eq_of_lt hlt).symm
      | true =>
        have hxor : xorLin (r + 1) (fun i => basis ⟨i.val, by omega⟩) c =
            xorLin r (fun i => basis ⟨i.val, by omega⟩) c ^^^ basis ⟨r, hr⟩ := by
          change xorLin r (fun i => basis ⟨i.val, by omega⟩) c ^^^ (if c.testBit r then basis ⟨r, hr⟩ else 0) = _
          rw [hbit]; simp only [↓reduceIte]
        have heq : (⟨xMin.val ^^^ xorLin (r + 1) (fun i => basis ⟨i.val, by omega⟩) c,
            Nat.xor_lt_two_pow xMin.isLt (xorLin_lt _ (fun i => hb_lt _) c)⟩ : Fin (2 ^ n)) =
            ⟨xMin.val ^^^ (xorLin r (fun i => basis ⟨i.val, by omega⟩) c ^^^ basis ⟨r, hr⟩),
             Nat.xor_lt_two_pow xMin.isLt (Nat.xor_lt_two_pow (xorLin_lt _ (fun i => hb_lt _) c) (hb_lt ⟨r, hr⟩))⟩ :=
          Fin.ext (by dsimp only; rw [hxor])
        have hd := hdelta r ⟨r, hr⟩ (Nat.le_refl r) c
        rw [heq]
        change _ = (quadPhase r (fun i => lin ⟨i.val, by omega⟩)
                     (fun i j => quad ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) c +
                    if c.testBit r then
                      (lin ⟨r, hr⟩).val + 2 * countEdges r (fun i => quad ⟨i.val, by omega⟩ ⟨r, hr⟩) c
                    else 0) % 4
        rw [hbit]; simp only [↓reduceIte]
        have hlt_lhs : θn ⟨xMin.val ^^^ (xorLin r (fun i => basis ⟨i.val, by omega⟩) c ^^^ basis ⟨r, hr⟩),
            Nat.xor_lt_two_pow xMin.isLt (Nat.xor_lt_two_pow (xorLin_lt _ (fun i => hb_lt _) c) (hb_lt ⟨r, hr⟩))⟩ < 4 :=
          Nat.mod_lt _ (by decide)
        rw [← hpre]; omega
  intro c
  exact hmain k (Nat.le_refl k) c

/-! ### Canonical MSB-RREF Ray Structure & Universal Classification Theorem -/

/-- Canonical MSB-RREF representation of an `n`-qubit stabilizer ray (up to global phase `i^q`). -/
structure CanonRay (n : Nat) where
  k      : Nat
  hk     : k ≤ n
  pivots : Fin k → Fin n
  basis  : Fin k → Nat
  shift  : Nat
  lin    : Fin k → Fin 4
  quad   : Fin k → Fin k → Bool
  piv_mono : ∀ i j : Fin k, i.val < j.val → (pivots i).val < (pivots j).val
  bas_lt   : ∀ r : Fin k, basis r < 2 ^ n
  bas_msb  : ∀ r : Fin k, (basis r).testBit (pivots r).val = true ∧
                          ∀ i, (pivots r).val < i → (basis r).testBit i = false
  bas_rref : ∀ r s : Fin k, r ≠ s → (basis r).testBit (pivots s).val = false
  shift_lt : shift < 2 ^ n
  shift_piv : ∀ r : Fin k, shift.testBit (pivots r).val = false

/-- Extract coordinates `c < 2^k` of `x` along the pivot bits `pivots`. -/
def coordMask {n k : Nat} (pivots : Fin k → Fin n) (x : Nat) : Nat :=
  match k with
  | 0 => 0
  | r + 1 =>
    coordMask (fun i => pivots ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) x +
      (if x.testBit (pivots ⟨r, Nat.lt_succ_self r⟩).val then 2 ^ r else 0)

theorem coordMask_testBit {n k : Nat} (pivots : Fin k → Fin n) (x : Nat) (r : Fin k) :
    (coordMask pivots x).testBit r.val = x.testBit (pivots r).val := by
  induction k with
  | zero => exact Fin.elim0 r
  | succ m ih =>
    unfold coordMask
    have hlt_cm : coordMask (fun i => pivots ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) x < 2 ^ m := by
      have hgen : ∀ (t : Nat) (ps : Fin t → Fin n), coordMask ps x < 2 ^ t := by
        intro t
        induction t with
        | zero => intro _; exact Nat.two_pow_pos 0
        | succ j ij =>
          intro ps; unfold coordMask
          have h1 := ij (fun i => ps ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
          cases x.testBit (ps ⟨j, Nat.lt_succ_self j⟩).val <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      exact hgen m _
    -- `a + b * 2^m` has bit `i < m` equal to `a.testBit i`, and bit `m` equal to `b`!
    have hadd_bit : ∀ (a d : Nat) (ha : a < 2 ^ m) (i : Nat),
        (a + if d = 1 then 2 ^ m else 0).testBit i =
        if i = m then decide (d = 1) else if i < m then a.testBit i else false := by
      intro a d ha i
      cases hd : decide (d = 1) with
      | false =>
        have hne : d ≠ 1 := of_decide_eq_false hd
        simp only [hne, ↓reduceIte, Nat.add_zero]
        cases Decidable.em (i = m) with
        | inl h => subst h; simp only [↓reduceIte]; exact Nat.testBit_lt_two_pow ha
        | inr h =>
          simp only [h, ↓reduceIte]
          cases Decidable.em (i < m) with
          | inl hlt => simp only [hlt, ↓reduceIte]
          | inr hge =>
            simp only [hge, ↓reduceIte]
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      | true =>
        have heq : d = 1 := of_decide_eq_true hd
        simp only [heq, ↓reduceIte]
        rw [testBit_eq_decide_div_mod]
        cases Decidable.em (i = m) with
        | inl h =>
          rw [h]; simp only [↓reduceIte]
          have hdiv : (a + 2 ^ m) / 2 ^ m = 1 := by
            have h1 : (a + 2 ^ m) / 2 ^ m = a / 2 ^ m + 1 := Nat.add_div_right a (Nat.two_pow_pos m)
            have h2 : a / 2 ^ m = 0 := Nat.div_eq_of_lt ha
            omega
          rw [hdiv]; rfl
        | inr h =>
          simp only [h, ↓reduceIte]
          cases Decidable.em (i < m) with
          | inl hlt =>
            simp only [hlt, ↓reduceIte]
            have hpow : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
            have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
            have hdiv : (a + 2 ^ m) / 2 ^ i = a / 2 ^ i + 2 ^ (m - i) := by
              rw [hpow, Nat.add_mul_div_left _ _ hpos]
            have hev : 2 ^ (m - i) % 2 = 0 := by
              have hge1 : 1 ≤ m - i := by omega
              have hsub : m - i = (m - i - 1) + 1 := by omega
              rw [hsub, Nat.pow_succ]; omega
            rw [hdiv, testBit_eq_decide_div_mod]
            have : (a / 2 ^ i + 2 ^ (m - i)) % 2 = (a / 2 ^ i) % 2 := by omega
            rw [this]
          | inr hge =>
            simp only [hge, ↓reduceIte]
            have hlt2 : a + 2 ^ m < 2 ^ i := by
              have h1 : a + 2 ^ m < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
              exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
            rw [Nat.div_eq_of_lt hlt2]; rfl
    cases htb : x.testBit (pivots ⟨m, Nat.lt_succ_self m⟩).val with
    | false =>
      have h0 := hadd_bit (coordMask (fun i => pivots ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) x) 0 hlt_cm r.val
      simp only [Nat.zero_ne_one, ↓reduceIte, Bool.false_eq_true, decide_false] at h0 ⊢
      rw [h0]
      cases Decidable.em (r.val = m) with
      | inl hrm =>
        simp only [hrm, ↓reduceIte]
        have hr_eq : r = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hrm
        rw [hr_eq, htb]
      | inr hrm =>
        have hlt : r.val < m := by have := r.isLt; omega
        simp only [hrm, hlt, ↓reduceIte]
        exact ih (fun i => pivots ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨r.val, hlt⟩
    | true =>
      have h1 := hadd_bit (coordMask (fun i => pivots ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) x) 1 hlt_cm r.val
      simp only [↓reduceIte] at h1 ⊢
      rw [h1]
      cases Decidable.em (r.val = m) with
      | inl hrm =>
        simp only [hrm, ↓reduceIte]
        have hr_eq : r = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hrm
        rw [hr_eq, htb]; rfl
      | inr hrm =>
        have hlt : r.val < m := by have := r.isLt; omega
        simp only [hrm, hlt, ↓reduceIte]
        exact ih (fun i => pivots ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨r.val, hlt⟩

/-- Canonical `Zi` vector of a `CanonRay n` (normalized so `canonVec n r shift = 1`). -/
def canonVec (n : Nat) (r : CanonRay n) (x : Fin (2 ^ n)) : Zi :=
  let c := coordMask r.pivots x.val
  if (r.shift ^^^ xorLin r.k r.basis c) == x.val then
    Zi.powI (quadPhase r.k r.lin r.quad c)
  else
    0

/-- Bit of `xorLin k basis c` at pivot `pivots s` equals `c.testBit s` (by RREF!). -/
theorem xorLin_testBit_pivot {n k : Nat} (pivots : Fin k → Fin n) (basis : Fin k → Nat)
    (hmsb : ∀ r, (basis r).testBit (pivots r).val = true)
    (hrref : ∀ r s, r ≠ s → (basis r).testBit (pivots s).val = false)
    (c : Nat) (s : Fin k) :
    (xorLin k basis c).testBit (pivots s).val = c.testBit s.val := by
  have hgen : ∀ (m : Nat) (hm : m ≤ k),
      (xorLin m (fun i => basis ⟨i.val, by omega⟩) c).testBit (pivots s).val =
      if s.val < m then c.testBit s.val else false := by
    intro m
    induction m with
    | zero => intro _; dsimp only [xorLin]; rw [Nat.zero_testBit]; simp
    | succ r ih =>
      intro hr
      unfold xorLin; rw [Nat.testBit_xor, ih (by omega)]
      cases Decidable.em (s.val = r) with
      | inl hsr =>
        have hnotlt : ¬(s.val < r) := by omega
        have hlt' : s.val < r + 1 := by omega
        have hseq : (⟨r, hr⟩ : Fin k) = s := Fin.ext hsr.symm
        simp only [hnotlt, hlt', ↓reduceIte, Bool.false_xor, hseq]
        cases hcb : c.testBit r with
        | false => rw [hsr, hcb]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
        | true => rw [hsr, hcb]; simp only [↓reduceIte, hmsb s]
      | inr hsr =>
        have hne : (⟨r, hr⟩ : Fin k) ≠ s := fun h => hsr (congrArg Fin.val h).symm
        have hbr : (if c.testBit r then basis ⟨r, hr⟩ else 0).testBit (pivots s).val = false := by
          cases c.testBit r with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
          | true => simp only [↓reduceIte, hrref ⟨r, hr⟩ s hne]
        rw [hbr, Bool.xor_false]
        cases Decidable.em (s.val < r) with
        | inl h =>
          have h2 : s.val < r + 1 := by omega
          simp only [h, h2, ↓reduceIte]
        | inr h =>
          have h2 : ¬(s.val < r + 1) := by omega
          simp only [h, h2, ↓reduceIte]
  have h := hgen k (Nat.le_refl k)
  simp only [s.isLt, ↓reduceIte] at h
  exact h

private theorem rrefRows_spec {n : Nat} (V : Fin (2 ^ n) → Bool)
    (hV0 : V ⟨0, Nat.two_pow_pos n⟩ = true)
    (hVxor : ∀ u1 u2 : Fin (2 ^ n), V u1 = true → V u2 = true →
      V ⟨u1.val ^^^ u2.val, Nat.xor_lt_two_pow u1.isLt u2.isLt⟩ = true) :
    let rows := rrefRows n V
    (∀ i j : Fin rows.length, i.val < j.val → (rows.get i).1.val < (rows.get j).1.val) ∧
    (∀ i : Fin rows.length, V (rows.get i).2 = true) ∧
    (∀ i : Fin rows.length,
      (rows.get i).2.val.testBit (rows.get i).1.val = true ∧
      ∀ b, (rows.get i).1.val < b → (rows.get i).2.val.testBit b = false) ∧
    (∀ i j : Fin rows.length, i ≠ j → (rows.get i).2.val.testBit (rows.get j).1.val = false) ∧
    (∀ p : Fin n, (∃ u : Fin (2 ^ n), V u = true ∧ 2 ^ p.val ≤ u.val ∧ u.val < 2 ^ (p.val + 1)) →
      ∃ i : Fin rows.length, (rows.get i).1 = p) := by
  intro rows
  -- Properties of `filterMap` over `List.finRange n`
  have hrow_some : ∀ (p : Fin n) (u : Fin (2 ^ n)), rrefRowOpt n V p = some u →
      V u = true ∧ 2 ^ p.val ≤ u.val ∧ u.val < 2 ^ (p.val + 1) ∧
      (∀ w : Fin (2 ^ n), w.val < u.val → 2 ^ p.val ≤ w.val → V w = false) := by
    intro p u h
    rcases findMinFin_some h with ⟨hPu, hmin⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hPu
    refine ⟨hPu.1.1, hPu.1.2, hPu.2, fun w hw1 hw2 => ?_⟩
    have hf := hmin w hw1
    have hlt2 : w.val < 2 ^ (p.val + 1) := Nat.lt_trans hw1 hPu.2
    cases hVw : V w with
    | false => rfl
    | true =>
      rw [hVw] at hf
      simp only [Bool.true_and, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hf
      omega
  -- Monotonicity and membership of `filterMap` on a strictly increasing list
  have hfm_mono : ∀ (l : List (Fin n)) (f : Fin n → Option (Fin n × Fin (2 ^ n))),
      (∀ i j : Fin l.length, i.val < j.val → (l.get i).val < (l.get j).val) →
      (∀ p pair, f p = some pair → pair.1 = p) →
      let out := l.filterMap f
      (∀ i j : Fin out.length, i.val < j.val → (out.get i).1.val < (out.get j).1.val) ∧
      (∀ i : Fin out.length, ∃ p ∈ l, f p = some (out.get i)) ∧
      (∀ p ∈ l, ∀ pair, f p = some pair → ∃ i : Fin out.length, out.get i = pair) := by
    intro l f
    induction l with
    | nil =>
      intro _ _; refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ hm => by cases hm⟩
    | cons hd tl ih =>
      intro hmono hf
      have htl_mono : ∀ i j : Fin tl.length, i.val < j.val → (tl.get i).val < (tl.get j).val := fun i j hij =>
        hmono ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Nat.succ_lt_succ hij)
      rcases ih htl_mono hf with ⟨hm_tl, hmem_tl, hcov_tl⟩
      dsimp only [List.filterMap]
      cases hhd : f hd with
      | none =>
        refine ⟨hm_tl, fun i => ?_, fun p hp pair hfp => ?_⟩
        · rcases hmem_tl i with ⟨q, hq, hfq⟩; exact ⟨q, List.mem_cons_of_mem hd hq, hfq⟩
        · cases hp with
          | head => rw [hhd] at hfp; cases hfp
          | tail _ hpt => exact hcov_tl p hpt pair hfp
      | some a =>
        have ha1 : a.1 = hd := hf hd a hhd
        refine ⟨?_, ?_, ?_⟩
        · intro i j hij
          cases i with | mk iv hiv =>
          cases j with | mk jv hjv =>
          cases iv with
          | zero =>
            cases jv with
            | zero => exact False.elim (by omega)
            | succ j' =>
              have hj' : j' < (tl.filterMap f).length := Nat.lt_of_succ_lt_succ hjv
              rcases hmem_tl ⟨j', hj'⟩ with ⟨q, hq, hfq⟩
              rcases List.get_of_mem hq with ⟨⟨idx, hidx⟩, rfl⟩
              have hlt := hmono ⟨0, Nat.zero_lt_succ _⟩ ⟨idx + 1, Nat.succ_lt_succ hidx⟩ (Nat.zero_lt_succ _)
              dsimp only [List.get] at hlt ⊢
              rw [ha1, hf _ _ hfq]; exact hlt
          | succ i' =>
            cases jv with
            | zero => dsimp only at hij; omega
            | succ j' =>
              exact hm_tl ⟨i', Nat.lt_of_succ_lt_succ hiv⟩ ⟨j', Nat.lt_of_succ_lt_succ hjv⟩ (Nat.lt_of_succ_lt_succ hij)
        · intro i
          cases i with | mk iv hiv =>
          cases iv with
          | zero => exact ⟨hd, List.mem_cons_self, hhd⟩
          | succ i' =>
            rcases hmem_tl ⟨i', Nat.lt_of_succ_lt_succ hiv⟩ with ⟨q, hq, hfq⟩
            exact ⟨q, List.mem_cons_of_mem hd hq, hfq⟩
        · intro p hp pair hfp
          cases hp with
          | head =>
            rw [hhd] at hfp; injection hfp with hpa
            exact ⟨⟨0, Nat.zero_lt_succ _⟩, hpa⟩
          | tail _ hpt =>
            rcases hcov_tl p hpt pair hfp with ⟨⟨idx, hidx⟩, heq⟩
            exact ⟨⟨idx + 1, Nat.succ_lt_succ hidx⟩, heq⟩
  have hfr_mono : ∀ i j : Fin (List.finRange n).length, i.val < j.val →
      ((List.finRange n).get i).val < ((List.finRange n).get j).val := by
    intro i j hij; simp [hij]
  rcases hfm_mono (List.finRange n) (fun p => (rrefRowOpt n V p).map fun u => (p, u)) hfr_mono
      (fun p pair h => by cases hr : rrefRowOpt n V p <;> simp [hr] at h; exact h.symm ▸ rfl)
      with ⟨hmono, hmem, hcov⟩
  have hget_row : ∀ i : Fin rows.length, rrefRowOpt n V (rows.get i).1 = some (rows.get i).2 := by
    intro i
    rcases hmem i with ⟨p, _, hp⟩
    cases hr : rrefRowOpt n V p with
    | none => simp [hr] at hp
    | some u =>
      simp only [hr, Option.map_some, Option.some.injEq] at hp
      have h1 : (rows.get i).1 = p := congrArg Prod.fst hp.symm
      have h2 : (rows.get i).2 = u := congrArg Prod.snd hp.symm
      rw [h1, h2]; exact hr
  have hmsb_i : ∀ i : Fin rows.length,
      (rows.get i).2.val.testBit (rows.get i).1.val = true ∧
      ∀ b, (rows.get i).1.val < b → (rows.get i).2.val.testBit b = false := by
    intro i
    rcases hrow_some _ _ (hget_row i) with ⟨_, hlo, hhi, _⟩
    have hpos : 0 < (rows.get i).2.val := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hlo
    have hspec := msbPos_spec hpos (rows.get i).2.isLt
    -- Prove `msbPos n u = p` since `2^p ≤ u < 2^(p+1)`!
    have hmp : msbPos n (rows.get i).2.val = (rows.get i).1.val := by
      have htb_p : (rows.get i).2.val.testBit (rows.get i).1.val = true := by
        rw [testBit_eq_decide_div_mod]
        have hdiv : (rows.get i).2.val / 2 ^ (rows.get i).1.val = 1 := by
          have h1 : 1 ≤ (rows.get i).2.val / 2 ^ (rows.get i).1.val :=
            (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
          have h2 : (rows.get i).2.val / 2 ^ (rows.get i).1.val < 2 :=
            div_lt_of_lt_mul_c (by rw [← Nat.pow_succ]; exact hhi)
          omega
        rw [hdiv]; rfl
      have hge : (rows.get i).1.val ≤ msbPos n (rows.get i).2.val := by
        cases Decidable.em ((rows.get i).1.val ≤ msbPos n (rows.get i).2.val) with
        | inl h => exact h
        | inr h =>
          have h0 := hspec.2 (rows.get i).1.val (by omega)
          rw [htb_p] at h0; cases h0
      have hle : msbPos n (rows.get i).2.val ≤ (rows.get i).1.val := by
        cases Decidable.em (msbPos n (rows.get i).2.val ≤ (rows.get i).1.val) with
        | inl h => exact h
        | inr h =>
          have h0 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hhi
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (rows.get i).1.val + 1 ≤ msbPos n (rows.get i).2.val)))
          rw [hspec.1] at h0; cases h0
      omega
    rw [hmp] at hspec; exact hspec
  refine ⟨hmono, fun i => (hrow_some _ _ (hget_row i)).1, hmsb_i, ?_, ?_⟩
  · -- RREF: for `i ≠ j`, `(rows.get i).2.val.testBit (rows.get j).1.val = false`!
    intro i j hij
    cases Decidable.em (i.val < j.val) with
    | inl hlt =>
      -- `p_i < p_j`, so bit `p_j` of `b_i` is `false` by `hmsb_i`!
      exact (hmsb_i i).2 (rows.get j).1.val (hmono i j hlt)
    | inr hge =>
      -- `j < i` (`p_j < p_i`): if `b_i.testBit p_j = true`, then `b_i ^^^ b_j < b_i` contradicts minimality!
      have hji : j.val < i.val := by
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        omega
      have hpji : (rows.get j).1.val < (rows.get i).1.val := hmono j i hji
      cases htb : (rows.get i).2.val.testBit (rows.get j).1.val with
      | false => rfl
      | true =>
        exfalso
        let w : Fin (2 ^ n) := ⟨(rows.get i).2.val ^^^ (rows.get j).2.val,
          Nat.xor_lt_two_pow (rows.get i).2.isLt (rows.get j).2.isLt⟩
        have hVw : V w = true := hVxor _ _ (hrow_some _ _ (hget_row i)).1 (hrow_some _ _ (hget_row j)).1
        have hw_lt : w.val < (rows.get i).2.val := by
          apply lt_of_testBit_lt (p := (rows.get j).1.val)
          · dsimp only [w]; rw [Nat.testBit_xor, htb, (hmsb_i j).1]; rfl
          · exact htb
          · intro b hb; dsimp only [w]; rw [Nat.testBit_xor, (hmsb_i j).2 b hb, Bool.xor_false]
        have hw_ge : 2 ^ (rows.get i).1.val ≤ w.val := by
          have hw_bit : w.val.testBit (rows.get i).1.val = true := by
            dsimp only [w]; rw [Nat.testBit_xor, (hmsb_i i).1, (hmsb_i j).2 _ hpji]; rfl
          -- Since `w.testBit p_i = true`, `w / 2^{p_i} ≥ 1`, hence `2^{p_i} ≤ w`!
          rw [testBit_eq_decide_div_mod] at hw_bit
          have hmod1 : (w.val / 2 ^ (rows.get i).1.val) % 2 = 1 := of_decide_eq_true hw_bit
          have hq1 : 1 ≤ w.val / 2 ^ (rows.get i).1.val := by
            generalize w.val / 2 ^ (rows.get i).1.val = q at hmod1 ⊢; omega
          have hle := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (rows.get i).1.val)).mp hq1
          rw [Nat.one_mul] at hle; exact hle
        have hfalse := (hrow_some _ _ (hget_row i)).2.2.2 w hw_lt hw_ge
        rw [hVw] at hfalse; cases hfalse
  · -- Completeness: every `p` with a member in `[2^p, 2^(p+1))` appears in `rows`!
    intro p ⟨u, hVu, hlo, hhi⟩
    cases hr : rrefRowOpt n V p with
    | none =>
      have hf := findMinFin_none hr u
      simp only [hVu, Bool.true_and, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hf
      omega
    | some b =>
      rcases hcov p (List.mem_finRange p) (p, b) (by simp [hr]) with ⟨i, hi⟩
      exact ⟨i, congrArg Prod.fst hi⟩

/-- **Universal Canonical Stabilizer Classification Theorem (Uniform in `n`, `0 Classical.choice`):**
    Every `n`-qubit stabilizer state `v` (`IsStabilizerState n v`) is a global phase multiple
    `Zi.powI q * canonVec n r` of a canonical MSB-RREF stabilizer ray `r : CanonRay n`! -/
theorem stabilizerState_canonical {n : Nat} (v : Fin (2 ^ n) → Zi) (hv : IsStabilizerState n v) :
    ∃ (q : Fin 4) (r : CanonRay n), ∀ x : Fin (2 ^ n), v x = Zi.powI q.val * canonVec n r x := by
  rcases hv with ⟨supp, θ, ⟨x0, hx0⟩, haff, hd2, hd3, hval⟩
  -- 1. Extract minimal support element `xMin`
  cases hmin : findMinFin (2 ^ n) supp with
  | none =>
    have hf := findMinFin_none hmin x0
    rw [hx0] at hf; cases hf
  | some xMin =>
    rcases findMinFin_some hmin with ⟨hxMin, hxMin_min⟩
    -- 2. Linear subspace `V u = supp (xMin ^^^ u)`
    let V : Fin (2 ^ n) → Bool := fun u => supp ⟨xMin.val ^^^ u.val, Nat.xor_lt_two_pow xMin.isLt u.isLt⟩
    have hV0 : V ⟨0, Nat.two_pow_pos n⟩ = true := by
      dsimp only [V]
      have heq : (⟨xMin.val ^^^ 0, Nat.xor_lt_two_pow xMin.isLt (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) = xMin :=
        Fin.ext (Nat.xor_zero _)
      rw [heq]; exact hxMin
    have hVxor : ∀ u1 u2 : Fin (2 ^ n), V u1 = true → V u2 = true →
        V ⟨u1.val ^^^ u2.val, Nat.xor_lt_two_pow u1.isLt u2.isLt⟩ = true := by
      intro u1 u2 h1 h2; dsimp only [V] at h1 h2 ⊢
      have heq : (⟨xMin.val ^^^ (u1.val ^^^ u2.val),
            Nat.xor_lt_two_pow xMin.isLt (Nat.xor_lt_two_pow u1.isLt u2.isLt)⟩ : Fin (2 ^ n)) =
          ⟨xMin.val ^^^ (xMin.val ^^^ u1.val) ^^^ (xMin.val ^^^ u2.val),
           Nat.xor_lt_two_pow (Nat.xor_lt_two_pow xMin.isLt (Nat.xor_lt_two_pow xMin.isLt u1.isLt))
             (Nat.xor_lt_two_pow xMin.isLt u2.isLt)⟩ := by
        apply Fin.ext; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
        cases xMin.val.testBit i <;> cases u1.val.testBit i <;> cases u2.val.testBit i <;> rfl
      rw [heq]; exact haff xMin _ _ hxMin h1 h2
    -- 3. Canonical MSB-RREF rows of `V`
    let rows := rrefRows n V
    rcases rrefRows_spec V hV0 hVxor with ⟨hmono, hVrows, hmsb, hrref, hcov⟩
    have hk_le : rows.length ≤ n := by
      have hgen : ∀ (m : Nat) (f : Fin m → Fin n),
          (∀ i j : Fin m, i.val < j.val → (f i).val < (f j).val) →
          ∀ i : Fin m, i.val ≤ (f i).val := by
        intro m f hm i
        cases i with | mk iv hiv =>
        induction iv with
        | zero => exact Nat.zero_le _
        | succ t ih =>
          have h1 := ih (Nat.lt_of_succ_lt hiv)
          have h2 := hm ⟨t, Nat.lt_of_succ_lt hiv⟩ ⟨t + 1, hiv⟩ (Nat.lt_succ_self t)
          dsimp only at h1 h2 ⊢; omega
      cases hlen : rows.length with
      | zero => exact Nat.zero_le n
      | succ m =>
        have hlast : m ≤ (rows.get ⟨m, by omega⟩).1.val :=
          hgen rows.length (fun i => (rows.get i).1) hmono ⟨m, by omega⟩
        have hlt := (rows.get ⟨m, by omega⟩).1.isLt
        omega
    let pivots : Fin rows.length → Fin n := fun i => (rows.get i).1
    let basis : Fin rows.length → Nat := fun i => (rows.get i).2.val
    have hbas_lt : ∀ i, basis i < 2 ^ n := fun i => (rows.get i).2.isLt
    have hshift_piv : ∀ i, xMin.val.testBit (pivots i).val = false := by
      intro i
      cases htb : xMin.val.testBit (pivots i).val with
      | false => rfl
      | true =>
        exfalso
        let x' : Fin (2 ^ n) := ⟨xMin.val ^^^ basis i, Nat.xor_lt_two_pow xMin.isLt (hbas_lt i)⟩
        have hx'_lt : x'.val < xMin.val := by
          apply lt_of_testBit_lt (p := (pivots i).val)
          · dsimp only [x']; rw [Nat.testBit_xor, htb, (hmsb i).1]; rfl
          · exact htb
          · intro b hb; dsimp only [x']; rw [Nat.testBit_xor, (hmsb i).2 b hb, Bool.xor_false]
        have hx'_supp : supp x' = true := hVrows i
        have hfalse := hxMin_min x' hx'_lt
        rw [hx'_supp] at hfalse; cases hfalse
    -- 4. Build `lin`, `quad`, and apply `theta_eq_quadPhase`!
    let θn : Fin (2 ^ n) → Nat := fun x => ((θ x).val + 4 - (θ xMin).val) % 4
    let lin : Fin rows.length → Fin 4 := fun r =>
      ⟨θn ⟨xMin.val ^^^ basis r, Nat.xor_lt_two_pow xMin.isLt (hbas_lt r)⟩, Nat.mod_lt _ (by decide)⟩
    let quad : Fin rows.length → Fin rows.length → Bool := fun i j =>
      ((θn ⟨xMin.val ^^^ basis i ^^^ basis j,
            Nat.xor_lt_two_pow (Nat.xor_lt_two_pow xMin.isLt (hbas_lt i)) (hbas_lt j)⟩ +
        3 * (lin i).val + 3 * (lin j).val) % 4) == 2
    rcases theta_eq_quadPhase supp θ haff hd2 hd3 xMin hxMin basis hbas_lt hVrows with ⟨hpt_supp, hpt_θ⟩
    let ray : CanonRay n := {
      k := rows.length, hk := hk_le, pivots := pivots, basis := basis,
      shift := xMin.val, lin := lin, quad := quad,
      piv_mono := hmono, bas_lt := hbas_lt, bas_msb := hmsb, bas_rref := hrref,
      shift_lt := xMin.isLt, shift_piv := hshift_piv
    }
    -- 5. Show `∀ x : Fin (2^n), supp x = true ↔ (xMin ^^^ xorLin k basis (coordMask pivots x) == x)`!
    have hsupp_iff : ∀ x : Fin (2 ^ n),
        supp x = true ↔ xMin.val ^^^ xorLin rows.length basis (coordMask pivots x.val) = x.val := by
      intro x
      constructor
      · intro hx
        -- `u := xMin ^^^ x ∈ V`, and `w := u ^^^ xorLin k basis (coordMask pivots x) ∈ V` vanishes at all pivots!
        let c := coordMask pivots x.val
        let u : Fin (2 ^ n) := ⟨xMin.val ^^^ x.val, Nat.xor_lt_two_pow xMin.isLt x.isLt⟩
        have hVu : V u = true := by
          dsimp only [V, u]
          have heq : (⟨xMin.val ^^^ (xMin.val ^^^ x.val),
              Nat.xor_lt_two_pow xMin.isLt (Nat.xor_lt_two_pow xMin.isLt x.isLt)⟩ : Fin (2 ^ n)) = x := by
            apply Fin.ext; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
            cases xMin.val.testBit i <;> cases x.val.testBit i <;> rfl
          rw [heq]; exact hx
        let y : Fin (2 ^ n) := ⟨xorLin rows.length basis c, xorLin_lt basis hbas_lt c⟩
        have hVy : V y = true := hpt_supp c
        let w : Fin (2 ^ n) := ⟨u.val ^^^ y.val, Nat.xor_lt_two_pow u.isLt y.isLt⟩
        have hVw : V w = true := hVxor u y hVu hVy
        have hw_piv : ∀ s : Fin rows.length, w.val.testBit (pivots s).val = false := by
          intro s; dsimp only [w, u, y]
          rw [Nat.testBit_xor, Nat.testBit_xor, hshift_piv s, Bool.false_xor,
              xorLin_testBit_pivot pivots basis (fun r => (hmsb r).1) hrref c s,
              coordMask_testBit pivots x.val s]
          cases x.val.testBit (pivots s).val <;> rfl
        have hw0 : w.val = 0 := by
          cases Decidable.em (w.val = 0) with
          | inl h => exact h
          | inr hne =>
            exfalso
            have hpos : 0 < w.val := Nat.pos_of_ne_zero hne
            have hspec := msbPos_spec hpos w.isLt
            have hmp_lt : msbPos n w.val < n := msbPos_lt (by
              cases n with
              | zero => have := w.isLt; simp at this; omega
              | succ m => exact Nat.succ_pos m)
            have hlo : 2 ^ msbPos n w.val ≤ w.val := by
              have htb := hspec.1
              rw [testBit_eq_decide_div_mod] at htb
              have h1 : (w.val / 2 ^ msbPos n w.val) % 2 = 1 := of_decide_eq_true htb
              have hq1 : 1 ≤ w.val / 2 ^ msbPos n w.val := by
                generalize w.val / 2 ^ msbPos n w.val = q at h1 ⊢; omega
              have hle := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (msbPos n w.val))).mp hq1
              rw [Nat.one_mul] at hle; exact hle
            have hhi : w.val < 2 ^ (msbPos n w.val + 1) := by
              -- Every bit `> msbPos n w.val` is `false`!
              suffices ∀ (m z : Nat), (∀ i, m ≤ i → z.testBit i = false) → z < 2 ^ m from
                this (msbPos n w.val + 1) w.val (fun i hi => hspec.2 i (by omega))
              intro m
              induction m with
              | zero =>
                intro z hz
                have : z = 0 := by apply Nat.eq_of_testBit_eq; intro i; rw [hz i (Nat.zero_le _), Nat.zero_testBit]
                omega
              | succ t it =>
                intro z hz
                have hd := it (z / 2) (fun i hi => by rw [Nat.testBit_div_two]; exact hz (i + 1) (by omega))
                have : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
                omega
            rcases hcov ⟨msbPos n w.val, hmp_lt⟩ ⟨w, hVw, hlo, hhi⟩ with ⟨s, hs⟩
            have hfalse := hw_piv s
            dsimp only [pivots] at hfalse
            rw [hs, hspec.1] at hfalse; cases hfalse
        -- From `w.val = 0`, `(xMin ^^^ x) ^^^ y = 0` → `xMin ^^^ y = x`!
        apply Nat.eq_of_testBit_eq; intro i
        have hwi := congrArg (fun z => z.testBit i) hw0
        dsimp only [w, u, y] at hwi
        rw [Nat.testBit_xor, Nat.testBit_xor, Nat.zero_testBit] at hwi
        rw [Nat.testBit_xor]
        cases hxm : xMin.val.testBit i <;> cases hx' : x.val.testBit i <;>
          cases hy' : (xorLin rows.length basis c).testBit i <;>
          simp only [hxm, hx', hy', Bool.xor_false, Bool.false_xor, Bool.xor_true, Bool.true_xor] at hwi ⊢ <;>
          first | rfl | cases hwi
      · intro heq
        have hfx : x = ⟨xMin.val ^^^ xorLin rows.length basis (coordMask pivots x.val),
            Nat.xor_lt_two_pow xMin.isLt (xorLin_lt basis hbas_lt _)⟩ := Fin.ext heq.symm
        rw [hfx]; exact hpt_supp (coordMask pivots x.val)
    -- 6. Conclude `v x = Zi.powI (θ xMin) * canonVec n ray x` for all `x`!
    refine ⟨θ xMin, ray, fun x => ?_⟩
    rw [hval x]; unfold canonVec; dsimp only [ray]
    cases hs : supp x with
    | false =>
      have hne : ¬(xMin.val ^^^ xorLin rows.length basis (coordMask pivots x.val) = x.val) := fun h => by
        have ht := (hsupp_iff x).mpr h; rw [hs] at ht; cases ht
      have hbf : (xMin.val ^^^ xorLin rows.length basis (coordMask pivots x.val) == x.val) = false :=
        nat_beq_false_of_ne hne
      simp only [Bool.false_eq_true, ↓reduceIte, hbf, Zi.mul_zero]
    | true =>
      have heq := (hsupp_iff x).mp hs
      have hbt : (xMin.val ^^^ xorLin rows.length basis (coordMask pivots x.val) == x.val) = true := by
        rw [heq]; exact nat_beq_self _
      simp only [↓reduceIte, hbt]
      have hfx : x = ⟨xMin.val ^^^ xorLin rows.length basis (coordMask pivots x.val),
          Nat.xor_lt_two_pow xMin.isLt (xorLin_lt basis hbas_lt _)⟩ := Fin.ext heq.symm
      have hθx := hpt_θ (coordMask pivots x.val)
      dsimp only at hθx
      rw [← hfx] at hθx
      have hθx' : ((θ x).val + 4 - (θ xMin).val) % 4 = quadPhase rows.length lin quad (coordMask pivots x.val) := hθx
      rw [← hθx', ← Zi.powI_add]
      unfold Zi.powI
      have h1 := (θ xMin).isLt; have h2 := (θ x).isLt
      have hmod : ((θ xMin).val + ((θ x).val + 4 - (θ xMin).val) % 4) % 4 = (θ x).val % 4 := by omega
      rw [hmod]

end Wirkung.ExactStabilizerRankT5T6.RaysCanon

