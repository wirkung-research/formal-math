/-
  Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
  Pure Lean 4.36.0 Core (Init only, zero Mathlib, zero Classical.choice):
    - Universal standard definition `IsStabilizerState4` (Dehaene-De Moor /
      Aaronson-Gottesman / Bravyi-Smith-Smolin): nonempty affine support
      A ⊆ F_2^4 and quadratic Z_4 phase θ with Δ²θ ∈ {0,2} (mod 4) and
      Δ³θ ≡ 0 (mod 4).
    - Exact proof that every `IsStabilizerState4` maps to a canonical index
      in `Rays.keys` whose key equals `project (quotVecF5 evenZi oddZi ṽ)`,
      injectively up to global phase `{1, i, -1, -i}`.
    - Complete machine-checked proof of `χ(|T⟩^⊗4) = 4`:
        * `stabilizerRankT4_le_4` (4 explicit proved `IsStabilizerState4` states),
        * `stabilizerRankT4_ge_4` (over ANY `Cyclo8Ring R`, in particular C),
        * `stabilizerRankT4_exact` (`≤ 4` ∧ `¬ (≤ 3)`).
-/
import WirkungStabilizerRankT5.Algebra
import WirkungStabilizerRankT5.Defs

set_option maxHeartbeats 400000
set_option maxRecDepth 200000

namespace Wirkung.StabilizerRankT5

open Rays

/-- `i^k` in `Z[i]` for `k : Nat`. -/
def iPow (k : Nat) : Zi :=
  match k % 4 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, -1⟩

theorem iPow_add (a b : Nat) : iPow (a + b) = iPow a * iPow b := by
  have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hb : b % 4 < 4 := Nat.mod_lt b (by decide)
  have hmod : (a + b) % 4 = (a % 4 + b % 4) % 4 := Nat.add_mod a b 4
  dsimp only [iPow]; rw [hmod]
  revert ha hb
  generalize a % 4 = x; generalize b % 4 = y
  match x, y with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => intro _ _; decide
  | x + 4, _ => intro h; omega
  | _, y + 4 => intro _ h; omega

theorem iPow_mod4 (k : Nat) : iPow (k % 4) = iPow k := by
  dsimp only [iPow]; rw [Nat.mod_mod]

theorem iPow_zero : iPow 0 = 1 := rfl

/-- Even and odd Galois components of `|T⟩^⊗4 = |E_4⟩ + ζ_8 |O_4⟩`, and their
    diagonally normalized indicator vectors `evenZi`, `oddZi`. -/
def wt4 (x : Nat) : Nat := (x % 2) + ((x / 2) % 2) + ((x / 4) % 2) + ((x / 8) % 2)

def E4 (x : Fin 16) : Zi :=
  if wt4 x.val % 2 == 0 then iPow (wt4 x.val / 2) else 0

def O4 (x : Fin 16) : Zi :=
  if wt4 x.val % 2 == 1 then iPow (wt4 x.val / 2) else 0

def evenZi (x : Fin 16) : Zi := if wt4 x.val % 2 == 0 then 1 else 0
def oddZi (x : Fin 16) : Zi := if wt4 x.val % 2 == 1 then 1 else 0

/-- Diagonal phase factor `i^(-⌊wt(x)/2⌋) = i^(4 - (wt(x)/2 % 4))`. -/
def invDiagExp (x : Nat) : Nat := (4 - (wt4 x / 2) % 4) % 4
def invDiag (x : Fin 16) : Zi := iPow (invDiagExp x.val)

theorem invDiag_mul_E4 : ∀ x : Fin 16, invDiag x * E4 x = evenZi x := by decide
theorem invDiag_mul_O4 : ∀ x : Fin 16, invDiag x * O4 x = oddZi x := by decide
theorem evenZi_0 : evenZi 0 = 1 := by decide
theorem oddZi_0 : oddZi 0 = 0 := by decide
theorem evenZi_1 : evenZi 1 = 0 := by decide
theorem oddZi_1 : oddZi 1 = 1 := by decide

/-- Standard universal definition of a 4-qubit stabilizer state (up to nonzero
    normalization): affine support `A ⊆ F_2^4` with quadratic `Z_4` phase `θ`. -/
def xor16 (a b : Fin 16) : Fin 16 := ⟨(a.val ^^^ b.val) % 16, Nat.mod_lt _ (by decide)⟩

def IsStabilizerState4 (v : Fin 16 → Zi) : Prop :=
  ∃ (A : Fin 16 → Bool) (x0 : Fin 16) (θ : Fin 16 → Fin 4),
    A x0 = true ∧
    (∀ a b c : Fin 16, A a = true → A b = true → A c = true →
      A (xor16 (xor16 a b) c) = true) ∧
    (∀ x : Fin 16, v x = if A x then iPow (θ x).val else 0) ∧
    (∀ a b : Fin 16, A a = true → A b = true →
      ((θ (xor16 (xor16 x0 a) b)).val + (θ x0).val) % 2 = ((θ a).val + (θ b).val) % 2) ∧
    (∀ a b c : Fin 16, A a = true → A b = true → A c = true →
      ((θ (xor16 (xor16 a b) c)).val + (θ a).val + (θ b).val + (θ c).val) % 4 =
      ((θ (xor16 (xor16 x0 a) b)).val + (θ (xor16 (xor16 x0 a) c)).val +
       (θ (xor16 (xor16 x0 b) c)).val + (θ x0).val) % 4)

-- ============================================================================
-- PART 1: EXACT 4-TERM UPPER BOUND `χ(|T⟩^⊗4) ≤ 4`
-- ============================================================================

def psi0 (u : Nat) : Zi := if u == 0 then ⟨1, 0⟩ else if u == 3 then ⟨0, 1⟩ else ⟨0, 0⟩
def psi1 (u : Nat) : Zi := if u == 1 || u == 2 then ⟨1, 0⟩ else ⟨0, 0⟩

def stab1 (x : Fin 16) : Zi := psi0 (x.val / 4) * psi0 (x.val % 4)
def stab2 (x : Fin 16) : Zi := psi0 (x.val / 4) * psi1 (x.val % 4)
def stab3 (x : Fin 16) : Zi := psi1 (x.val / 4) * psi0 (x.val % 4)
def stab4 (x : Fin 16) : Zi := psi1 (x.val / 4) * psi1 (x.val % 4)

-- Direct zero-axiom finite verification for the 4 explicit stabilizer states:
private theorem mk_stab_dec (v : Fin 16 → Zi) (A : Fin 16 → Bool) (x0 : Fin 16) (θ : Fin 16 → Fin 4)
    (h1 : A x0 = true)
    (h2 : ∀ a b c : Fin 16, A a = true → A b = true → A c = true → A (xor16 (xor16 a b) c) = true)
    (h3 : ∀ x : Fin 16, v x = if A x then iPow (θ x).val else 0)
    (h4 : ∀ a b : Fin 16, A a = true → A b = true →
      ((θ (xor16 (xor16 x0 a) b)).val + (θ x0).val) % 2 = ((θ a).val + (θ b).val) % 2)
    (h5 : ∀ a b c : Fin 16, A a = true → A b = true → A c = true →
      ((θ (xor16 (xor16 a b) c)).val + (θ a).val + (θ b).val + (θ c).val) % 4 =
      ((θ (xor16 (xor16 x0 a) b)).val + (θ (xor16 (xor16 x0 a) c)).val +
       (θ (xor16 (xor16 x0 b) c)).val + (θ x0).val) % 4) :
    IsStabilizerState4 v :=
  ⟨A, x0, θ, h1, h2, h3, h4, h5⟩

theorem stab1_isStab : IsStabilizerState4 stab1 :=
  mk_stab_dec stab1
    (fun x => (x.val / 4 == 0 || x.val / 4 == 3) && (x.val % 4 == 0 || x.val % 4 == 3))
    ⟨0, by decide⟩
    (fun x => ⟨((if x.val / 4 == 0 then 0 else 1) + (if x.val % 4 == 0 then 0 else 1)) % 4, Nat.mod_lt _ (by decide)⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem stab2_isStab : IsStabilizerState4 stab2 :=
  mk_stab_dec stab2
    (fun x => (x.val / 4 == 0 || x.val / 4 == 3) && (x.val % 4 == 1 || x.val % 4 == 2))
    ⟨1, by decide⟩
    (fun x => ⟨(if x.val / 4 == 0 then 0 else 1) % 4, Nat.mod_lt _ (by decide)⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem stab3_isStab : IsStabilizerState4 stab3 :=
  mk_stab_dec stab3
    (fun x => (x.val / 4 == 1 || x.val / 4 == 2) && (x.val % 4 == 0 || x.val % 4 == 3))
    ⟨4, by decide⟩
    (fun x => ⟨(if x.val % 4 == 0 then 0 else 1) % 4, Nat.mod_lt _ (by decide)⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem stab4_isStab : IsStabilizerState4 stab4 :=
  mk_stab_dec stab4
    (fun x => (x.val / 4 == 1 || x.val / 4 == 2) && (x.val % 4 == 1 || x.val % 4 == 2))
    ⟨5, by decide⟩
    (fun _ => ⟨0, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem stabilizerRankT4_le_4 {R : Type} (C : Cyclo8Ring R) :
    ∃ s1 s2 s3 s4 : Fin 16 → Zi,
      IsStabilizerState4 s1 ∧ IsStabilizerState4 s2 ∧
      IsStabilizerState4 s3 ∧ IsStabilizerState4 s4 ∧
      ∃ c1 c2 c3 c4 : R, ∀ x : Fin 16,
        C.add (C.add (C.add (C.mul c1 (C.ofZi (s1 x))) (C.mul c2 (C.ofZi (s2 x))))
                     (C.mul c3 (C.ofZi (s3 x))))
              (C.mul c4 (C.ofZi (s4 x))) =
        C.add (C.ofZi (E4 x)) (C.mul C.zeta8 (C.ofZi (O4 x))) := by
  refine ⟨stab1, stab2, stab3, stab4, stab1_isStab, stab2_isStab, stab3_isStab, stab4_isStab,
          C.one, C.zeta8, C.zeta8, C.ofZi Zi.I, ?_⟩
  intro x
  have hE : stab1 x + Zi.I * stab4 x = E4 x := by revert x; decide
  have hO : stab2 x + stab3 x = O4 x := by revert x; decide
  rw [← hE, ← hO, C.ofZi_add, C.ofZi_add, C.ofZi_mul, C.mul_add,
      C.mul_comm C.one, C.mul_one]
  -- Rearrange `(s1 + z*s2 + z*s3) + i*s4 = (s1 + i*s4) + (z*s2 + z*s3)`
  rw [C.add_assoc (C.ofZi (stab1 x)) (C.mul C.zeta8 (C.ofZi (stab2 x))) (C.mul C.zeta8 (C.ofZi (stab3 x)))]
  rw [C.add_assoc (C.ofZi (stab1 x)), C.add_comm (C.add (C.mul C.zeta8 (C.ofZi (stab2 x))) (C.mul C.zeta8 (C.ofZi (stab3 x)))),
      ← C.add_assoc (C.ofZi (stab1 x))]

-- ============================================================================
-- PART 2: BITMASK-TO-ALGEBRA BRIDGE (`quotientKey` = `project (quotVecF5 v)`)
-- ============================================================================

abbrev F5Vec := Fin 16 → Fin 5

def f5Scale (a : Fin 5) (v : F5Vec) : F5Vec := fun i => a * v i
def f5Pack (v : F5Vec) : Nat := (List.finRange 16).foldr (fun i tail => (v i).val + 16 * tail) 0
def f5Project (v : F5Vec) : Nat :=
  min (min (f5Pack (f5Scale 1 v)) (f5Pack (f5Scale 2 v)))
      (min (f5Pack (f5Scale 4 v)) (f5Pack (f5Scale 3 v)))

private theorem f5_assoc : ∀ a b c : Fin 5, a * (b * c) = (a * b) * c := by decide
private theorem f5_values : ∀ a : Fin 5, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by decide

theorem f5Project_zero : f5Project (fun _ => 0) = 0 := by decide

theorem f5Project_scale (a : Fin 5) (v : F5Vec) (ha : a ≠ 0) :
    f5Project (f5Scale a v) = f5Project v := by
  have hsc : ∀ x y : Fin 5, f5Scale x (f5Scale y v) = f5Scale (x * y) v := fun x y =>
    funext fun i => f5_assoc x y (v i)
  rcases f5_values a with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (ha rfl)
  · simp only [f5Project, hsc]; rfl
  · simp only [f5Project, hsc]
    change min (min (f5Pack (f5Scale 2 v)) (f5Pack (f5Scale 4 v)))
               (min (f5Pack (f5Scale 3 v)) (f5Pack (f5Scale 1 v))) = _
    simp only [Nat.min_assoc, Nat.min_comm, Nat.min_left_comm]
  · simp only [f5Project, hsc]
    change min (min (f5Pack (f5Scale 3 v)) (f5Pack (f5Scale 1 v)))
               (min (f5Pack (f5Scale 2 v)) (f5Pack (f5Scale 4 v))) = _
    simp only [Nat.min_assoc, Nat.min_comm, Nat.min_left_comm]
  · simp only [f5Project, hsc]
    change min (min (f5Pack (f5Scale 4 v)) (f5Pack (f5Scale 3 v)))
               (min (f5Pack (f5Scale 1 v)) (f5Pack (f5Scale 2 v))) = _
    exact Nat.min_comm _ _

/-- Bit `x` of a 16-nibble mask (`0` or `1`). -/
def nib (m x : Nat) : Nat := (m >>> (4 * x)) % 16

/-- A 16-nibble mask has each of its 16 nibbles in `{0, 1}` and zero above bit 63. -/
def isMask16 (m : Nat) : Prop :=
  m < 2^64 ∧ ∀ x : Fin 16, nib m x.val ≤ 1

/-- Decode `(support, lo, hi)` bitmasks to a `Z[i]^16` vector:
    `0` off `support`, `i^(lo_x + 2 * hi_x)` on `support`. -/
def decodeMaskZi (support lo hi : Nat) (x : Fin 16) : Zi :=
  if nib support x.val == 1 then iPow (nib lo x.val + 2 * nib hi x.val) else 0

/-- Helper: reconstruct a 64-bit integer from its 16 nibbles. -/
def packNibs (f : Fin 16 → Nat) : Nat :=
  (List.finRange 16).foldr (fun i tail => f i + 16 * tail) 0

private theorem div16_step (a b : Nat) (ha : a < 16) : (a + 16 * b) / 16 = b ∧ (a + 16 * b) % 16 = a :=
  ⟨by omega, by omega⟩

private theorem nib_packNibs_lt16 (f : Fin 16 → Nat) (hf : ∀ i : Fin 16, f i < 16) :
    ∀ x : Fin 16, nib (packNibs f) x.val = f x := by
  have hrec : ∀ (xs : List Nat) (j : Nat) (_ : ∀ y ∈ xs, y < 16) (hj : j < xs.length),
      nib (xs.foldr (fun y t => y + 16 * t) 0) j = xs[j]'hj := by
    intro xs; induction xs with
    | nil => intro j _ h; cases h
    | cons a as ih =>
      intro j hall hj
      have ha : a < 16 := hall a (List.mem_cons_self ..)
      have has : ∀ y ∈ as, y < 16 := fun y hy => hall y (List.mem_cons_of_mem _ hy)
      cases j with
      | zero =>
        simp only [List.foldr, nib, Nat.mul_zero, Nat.shiftRight_zero, List.getElem_cons_zero]
        omega
      | succ j' =>
        simp only [List.foldr, List.getElem_cons_succ]
        have hj' : j' < as.length := Nat.lt_of_succ_lt_succ hj
        have hstep : nib (a + 16 * as.foldr (fun y t => y + 16 * t) 0) (j' + 1) =
                     nib (as.foldr (fun y t => y + 16 * t) 0) j' := by
          simp only [nib, Nat.shiftRight_eq_div_pow]
          have hp : 2 ^ (4 * (j' + 1)) = 16 * 2 ^ (4 * j') := by
            have : 4 * (j' + 1) = 4 + 4 * j' := by omega
            rw [this, Nat.pow_add]
          rw [hp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
              Nat.div_eq_of_lt ha, Nat.zero_add]
        rw [hstep]; exact ih j' has hj'
  intro x
  have h1 : packNibs f = ((List.finRange 16).map f).foldr (fun y t => y + 16 * t) 0 := by
    simp only [packNibs, List.foldr_map]
  rw [h1, hrec ((List.finRange 16).map f) x.val
    (fun y hy => by rcases List.mem_map.mp hy with ⟨i, _, rfl⟩; exact hf i)
    (by simp only [List.length_map, List.length_finRange, x.isLt])]
  simp only [List.getElem_map, List.getElem_finRange]; rfl

private theorem packNibs_eq_of_nibs (a b : Nat) (ha : a < 2^64) (hb : b < 2^64)
    (h : ∀ x : Fin 16, nib a x.val = nib b x.val) : a = b := by
  apply Nat.eq_of_testBit_eq; intro k
  cases Nat.decLt k 64 with
  | isTrue hk =>
    let q : Fin 16 := ⟨k / 4, by omega⟩
    let r : Nat := k % 4
    have hq := h q
    have htb : ∀ n : Nat, n.testBit k = (nib n q.val).testBit r := by
      intro n
      have hrl : r < 4 := Nat.mod_lt k (by decide)
      change n.testBit k = ((n >>> (4 * q.val)) % 2^4).testBit r
      rw [Nat.testBit_mod_two_pow]; simp only [hrl, decide_true, Bool.true_and, Nat.testBit_shiftRight]; congr 1; dsimp only [q, r]; omega
    rw [htb a, htb b, hq]
  | isFalse hk =>
    have ha0 : a.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    have hb0 : b.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [ha0, hb0]

private theorem testBit_add16 (u v i : Nat) (hu : u < 16) :
    (u + 16 * v).testBit i = if i < 4 then u.testBit i else v.testBit (i - 4) := by
  cases Nat.decLt i 4 with
  | isTrue hi =>
    simp only [hi, ite_true, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv_mod : ∀ d k : Nat, d > 0 → 2 ∣ k → ((u + d * k * v) / d) % 2 = (u / d) % 2 := by
      intro d k hd ⟨m, hm⟩
      rw [hm, Nat.mul_assoc d (2 * m), Nat.add_mul_div_left _ _ hd, Nat.mul_assoc 2 m v]; omega
    change ((1 &&& ((u + 16 * v) / 2^i)) != 0) = ((1 &&& (u / 2^i)) != 0)
    rw [Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two]
    congr 1
    match i with
    | 0 => change (u + 1 * 16 * v) / 1 % 2 = (u / 1) % 2; exact hdiv_mod 1 16 (by decide) ⟨8, rfl⟩
    | 1 => change (u + 2 * 8 * v) / 2 % 2 = (u / 2) % 2; exact hdiv_mod 2 8 (by decide) ⟨4, rfl⟩
    | 2 => change (u + 4 * 4 * v) / 4 % 2 = (u / 4) % 2; exact hdiv_mod 4 4 (by decide) ⟨2, rfl⟩
    | 3 => change (u + 8 * 2 * v) / 8 % 2 = (u / 8) % 2; exact hdiv_mod 8 2 (by decide) ⟨1, rfl⟩
    | _ + 4 => omega
  | isFalse hi =>
    simp only [hi, ite_false, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2^i = 16 * 2^(i - 4) := by
      have : i = 4 + (i - 4) := by omega
      conv => lhs; rw [this, Nat.pow_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hu, Nat.zero_add]

private theorem and_add16 (a b c d : Nat) (ha : a < 16) (hc : c < 16) :
    (a + 16 * b) &&& (c + 16 * d) = (a &&& c) + 16 * (b &&& d) := by
  apply Nat.eq_of_testBit_eq; intro i
  have hac : (a &&& c) < 16 := Nat.lt_of_le_of_lt Nat.and_le_left ha
  rw [Nat.testBit_and, testBit_add16 a b i ha, testBit_add16 c d i hc, testBit_add16 (a &&& c) (b &&& d) i hac]
  cases Nat.decLt i 4 with | isTrue hi => simp only [hi, ite_true, Nat.testBit_and] | isFalse hi => simp only [hi, ite_false, Nat.testBit_and]

private theorem mod5_single (x : Nat) (hx : x < 10) :
    ((x + 3) &&& 8 = 0 ∨ (x + 3) &&& 8 = 8) ∧
    5 * (((x + 3) &&& 8) >>> 3) ≤ x ∧
    x - 5 * (((x + 3) &&& 8) >>> 3) = x % 5 := by
  have h : ∀ n : Fin 10,
      ((n.val + 3) &&& 8 = 0 ∨ (n.val + 3) &&& 8 = 8) ∧
      5 * (((n.val + 3) &&& 8) >>> 3) ≤ n.val ∧
      n.val - 5 * (((n.val + 3) &&& 8) >>> 3) = n.val % 5 := by decide
  exact h ⟨x, hx⟩

private theorem mod5_list (gs : List Nat) (hlt : ∀ x ∈ gs, x < 10) :
    let p := gs.foldr (fun x t => x + 16 * t) 0
    let o := (List.replicate gs.length 1).foldr (fun x t => x + 16 * t) 0
    5 * (((p + 3 * o) &&& (8 * o)) >>> 3) ≤ p ∧
    p - 5 * (((p + 3 * o) &&& (8 * o)) >>> 3) = gs.foldr (fun x t => (x % 5) + 16 * t) 0 := by
  induction gs with
  | nil => decide
  | cons x xs ih =>
    have hx : x < 10 := hlt x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hlt y (List.mem_cons_of_mem _ hy))
    dsimp only [List.length, List.foldr, List.replicate] at hxs ⊢
    let p := xs.foldr (fun y t => y + 16 * t) 0
    let o := (List.replicate xs.length 1).foldr (fun y t => y + 16 * t) 0
    have h3 : (x + 16 * p) + 3 * (1 + 16 * o) = (x + 3) + 16 * (p + 3 * o) := by omega
    have h8 : 8 * (1 + 16 * o) = 8 + 16 * (8 * o) := by omega
    have hand := and_add16 (x + 3) (p + 3 * o) 8 (8 * o) (by omega) (by decide)
    obtain ⟨hd, hxle, hxmod⟩ := mod5_single x hx
    have hshr : (((x + 3) &&& 8) + 16 * ((p + 3 * o) &&& (8 * o))) >>> 3 =
                (((x + 3) &&& 8) >>> 3) + 16 * (((p + 3 * o) &&& (8 * o)) >>> 3) := by
      -- Since 8 ∣ ((p + 3 * o) &&& (8 * o)) because bit 0..2 of 8*o are 0!
      have hd8 : ((p + 3 * o) &&& (8 * o)) % 8 = 0 := by
        have htb : ∀ k < 3, ((p + 3 * o) &&& (8 * o)).testBit k = false := by
          intro k hk; rw [Nat.testBit_and]
          have h0 : (8 * o).testBit k = false := by
            have : 8 * o = o <<< 3 := by rw [Nat.shiftLeft_eq]; omega
            rw [this, Nat.testBit_shiftLeft]; simp only [show ¬(3 ≤ k) by omega, decide_false, Bool.false_and]
          simp only [h0, Bool.and_false]
        apply Nat.eq_of_testBit_eq; intro k
        change (((p + 3 * o) &&& (8 * o)) % 2^3).testBit k = (0 : Nat).testBit k
        rw [Nat.testBit_mod_two_pow]
        cases Nat.decLt k 3 with | isTrue hk => simp only [hk, decide_true, Bool.true_and, htb k hk, Nat.zero_testBit] | isFalse hk => simp only [hk, decide_false, Bool.false_and, Nat.zero_testBit]
      rcases hd with h | h <;>
        (rw [h, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow];
         change _ / 8 = _ / 8 + 16 * (_ / 8); omega)
    change 5 * ((((x + 16 * p) + 3 * (1 + 16 * o)) &&& (8 * (1 + 16 * o))) >>> 3) ≤ x + 16 * p ∧
           (x + 16 * p) - 5 * ((((x + 16 * p) + 3 * (1 + 16 * o)) &&& (8 * (1 + 16 * o))) >>> 3) =
             (x % 5) + 16 * xs.foldr (fun y t => (y % 5) + 16 * t) 0
    rw [h3, h8, hand, hshr]
    have hmul5 : 5 * ((((x + 3) &&& 8) >>> 3) + 16 * (((p + 3 * o) &&& (8 * o)) >>> 3)) =
                 5 * (((x + 3) &&& 8) >>> 3) + 16 * (5 * (((p + 3 * o) &&& (8 * o)) >>> 3)) := by omega
    rw [hmul5]
    have hp1 : 5 * (((p + 3 * o) &&& (8 * o)) >>> 3) ≤ p := hxs.1
    have hp2 : p - 5 * (((p + 3 * o) &&& (8 * o)) >>> 3) = xs.foldr (fun y t => (y % 5) + 16 * t) 0 := hxs.2
    constructor
    · omega
    · omega

private theorem mod5_packNibs (f : Fin 16 → Nat) (hf : ∀ i : Fin 16, f i < 10) :
    mod5 (packNibs f) = packNibs (fun i => f i % 5) := by
  have hones : (List.replicate 16 1).foldr (fun x t => x + 16 * t) 0 = ones := by decide
  have hfold : ((List.finRange 16).map f).foldr (fun x t => x + 16 * t) 0 = packNibs f := by
    simp only [packNibs, List.foldr_map]
  have hfold_mod : ((List.finRange 16).map f).foldr (fun x t => (x % 5) + 16 * t) 0 =
                   packNibs (fun i => f i % 5) := by
    simp only [packNibs, List.foldr_map]
  have hlen : ((List.finRange 16).map f).length = 16 := by simp only [List.length_map, List.length_finRange]
  have haux := (mod5_list ((List.finRange 16).map f) (fun x hx => by
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact hf i)).2
  dsimp only [mod5]
  rw [hlen, hones, hfold, hfold_mod] at haux
  exact haux

private theorem packNibs_lt64 (f : Fin 16 → Nat) (hf : ∀ i : Fin 16, f i < 16) : packNibs f < 2^64 := by
  have hrec : ∀ (xs : List Nat), (∀ y ∈ xs, y < 16) →
      xs.foldr (fun y t => y + 16 * t) 0 < 16 ^ xs.length := by
    intro xs; induction xs with
    | nil => intro _; decide
    | cons a as ih =>
      intro hall
      have ha := hall a (List.mem_cons_self ..)
      have has := ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
      simp only [List.foldr, List.length, Nat.pow_succ]
      omega
  have h1 : packNibs f = ((List.finRange 16).map f).foldr (fun y t => y + 16 * t) 0 := by
    simp only [packNibs, List.foldr_map]
  rw [h1]
  have h2 := hrec ((List.finRange 16).map f) (fun y hy => by rcases List.mem_map.mp hy with ⟨i, _, rfl⟩; exact hf i)
  have hlen : ((List.finRange 16).map f).length = 16 := by simp only [List.length_map, List.length_finRange]
  rw [hlen] at h2
  have hpow : (16 : Nat) ^ 16 = 2 ^ 64 := by
    change (2 ^ 4) ^ 16 = 2 ^ 64; rw [← Nat.pow_mul]
  rw [hpow] at h2; exact h2

private theorem ones_nib (x : Fin 16) : nib ones x.val = 1 := by
  rcases x with ⟨x, hx⟩; dsimp only
  match x with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15 => decide | _+16 => omega

private theorem even_val : even = 0x1001011001101001 := rfl
private theorem odd_val : odd = 0x0110100110010110 := rfl

private theorem even_nib_nat : ∀ k : Fin 16, nib 0x1001011001101001 k.val = if wt4 k.val % 2 == 0 then 1 else 0 := by decide
private theorem odd_nib_nat : ∀ k : Fin 16, nib 0x0110100110010110 k.val = if wt4 k.val % 2 == 1 then 1 else 0 := by decide
private theorem even_nib (x : Fin 16) : nib even x.val = if wt4 x.val % 2 == 0 then 1 else 0 := by rw [even_val]; exact even_nib_nat x
private theorem odd_nib (x : Fin 16) : nib odd x.val = if wt4 x.val % 2 == 1 then 1 else 0 := by rw [odd_val]; exact odd_nib_nat x

private theorem even_lt64 : even < 2^64 := by
  rw [even_val]; change 0x1001011001101001 < 18446744073709551616; omega

private theorem odd_lt64 : odd < 2^64 := by
  rw [odd_val]; change 0x0110100110010110 < 18446744073709551616; omega

/-- Exact equivalence between bitmask `quotientKey support lo hi` and algebraic
    `f5Project (quotVecF5 evenZi oddZi (decodeMaskZi support lo hi))`! -/
theorem quotientKey_eq_f5Project (support lo hi : Nat)
    (hs : isMask16 support) (hl : isMask16 lo) (hh : isMask16 hi)
    (hlo : (lo &&& support) = lo) (hhi : (hi &&& support) = hi) :
    quotientKey support lo hi =
    f5Project (quotVecF5 evenZi oddZi (decodeMaskZi support lo hi)) := by
  have hbit_and : ∀ a b : Nat, ∀ x : Fin 16, nib (a &&& b) x.val = nib a x.val &&& nib b x.val := by
    intro a b x; change ((a &&& b) >>> (4 * x.val)) % 2^4 = ((a >>> (4 * x.val)) % 2^4) &&& ((b >>> (4 * x.val)) % 2^4)
    apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    cases Nat.decLt j 4 with | isTrue hj => simp only [hj, decide_true, Bool.true_and, Nat.testBit_shiftRight, Nat.testBit_and] | isFalse hj => simp only [hj, decide_false, Bool.false_and]
  have hbit_or : ∀ a b : Nat, ∀ x : Fin 16, nib (a ||| b) x.val = nib a x.val ||| nib b x.val := by
    intro a b x; change ((a ||| b) >>> (4 * x.val)) % 2^4 = ((a >>> (4 * x.val)) % 2^4) ||| ((b >>> (4 * x.val)) % 2^4)
    apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    cases Nat.decLt j 4 with | isTrue hj => simp only [hj, decide_true, Bool.true_and, Nat.testBit_shiftRight, Nat.testBit_or] | isFalse hj => simp only [hj, decide_false, Bool.false_and]; rfl
  have hbit_xor : ∀ a b : Nat, ∀ x : Fin 16, nib (a ^^^ b) x.val = nib a x.val ^^^ nib b x.val := by
    intro a b x; change ((a ^^^ b) >>> (4 * x.val)) % 2^4 = ((a >>> (4 * x.val)) % 2^4) ^^^ ((b >>> (4 * x.val)) % 2^4)
    apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    cases Nat.decLt j 4 with | isTrue hj => simp only [hj, decide_true, Bool.true_and, Nat.testBit_shiftRight, Nat.testBit_xor] | isFalse hj => simp only [hj, decide_false, Bool.false_and]; rfl
  have hlo_le : ∀ x : Fin 16, nib lo x.val ≤ nib support x.val := by
    intro x; have h1 := congrArg (fun m => nib m x.val) hlo; rw [hbit_and] at h1
    have h2 := hs.2 x; have h3 := hl.2 x
    have hle : (nib lo x.val &&& nib support x.val) ≤ nib support x.val := Nat.and_le_right
    omega
  have hhi_le : ∀ x : Fin 16, nib hi x.val ≤ nib support x.val := by
    intro x; have h1 := congrArg (fun m => nib m x.val) hhi; rw [hbit_and] at h1
    have h2 := hs.2 x; have h3 := hh.2 x
    have hle : (nib hi x.val &&& nib support x.val) ≤ nib support x.val := Nat.and_le_right
    omega
  have hones_nib := ones_nib
  have heven_nib := even_nib
  have hodd_nib := odd_nib
  have pack_id : ∀ m : Nat, m < 2^64 → m = packNibs (fun x => nib m x.val) := by
    intro m hm
    apply packNibs_eq_of_nibs m (packNibs (fun i => nib m i.val)) hm (packNibs_lt64 (fun i => nib m i.val) (fun i => Nat.mod_lt _ (by decide)))
    intro x; exact (nib_packNibs_lt16 (fun i => nib m i.val) (fun i => Nat.mod_lt _ (by decide)) x).symm
  have pack_add : ∀ f g : Fin 16 → Nat, packNibs f + packNibs g = packNibs (fun i => f i + g i) := by
    intro f g
    have hrec : ∀ (xs : List (Fin 16)),
        xs.foldr (fun i t => f i + 16 * t) 0 + xs.foldr (fun i t => g i + 16 * t) 0 =
        xs.foldr (fun i t => (f i + g i) + 16 * t) 0 := by
      intro xs; induction xs with | nil => rfl | cons x xs ih => simp only [List.foldr]; omega
    exact hrec (List.finRange 16)
  have pack_mul : ∀ (c : Nat) (f : Fin 16 → Nat), c * packNibs f = packNibs (fun i => c * f i) := by
    intro c f
    have hrec : ∀ (xs : List (Fin 16)),
        c * xs.foldr (fun i t => f i + 16 * t) 0 = xs.foldr (fun i t => (c * f i) + 16 * t) 0 := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih => simp only [List.foldr, Nat.mul_add, ← ih]; rw [Nat.mul_left_comm]
    exact hrec (List.finRange 16)
  have lt64_and : ∀ a b : Nat, a < 2^64 → (a &&& b) < 2^64 := fun a b ha =>
    Nat.lt_of_le_of_lt Nat.and_le_left ha
  have lt64_or : ∀ a b : Nat, a < 2^64 → b < 2^64 → (a ||| b) < 2^64 := fun a b ha hb =>
    Nat.or_lt_two_pow ha hb
  have lt64_xor : ∀ a b : Nat, a < 2^64 → b < 2^64 → (a ^^^ b) < 2^64 := fun a b ha hb =>
    Nat.xor_lt_two_pow ha hb
  have heven64 := even_lt64
  have hodd64 := odd_lt64
  let vF : Fin 16 → Fin 5 := fun i => Zi.phi (decodeMaskZi support lo hi i)
  have hv_eq : (support ^^^ (lo ||| hi)) + 2 * (lo &&& (ones ^^^ hi)) +
               4 * (hi &&& (ones ^^^ lo)) + 3 * (lo &&& hi) =
               packNibs (fun i => (vF i).val) := by
    rw [pack_id (support ^^^ (lo ||| hi)) (lt64_xor _ _ hs.1 (lt64_or _ _ hl.1 hh.1)),
        pack_id (lo &&& (ones ^^^ hi)) (lt64_and _ _ hl.1),
        pack_id (hi &&& (ones ^^^ lo)) (lt64_and _ _ hh.1),
        pack_id (lo &&& hi) (lt64_and _ _ hl.1)]
    rw [pack_mul, pack_mul, pack_mul, pack_add, pack_add, pack_add]
    congr 1; funext x
    rw [hbit_xor, hbit_or, hbit_and, hbit_xor, hbit_and, hbit_xor, hbit_and, hones_nib x]
    have htab : ∀ s l h : Fin 2, l.val ≤ s.val → h.val ≤ s.val →
        (s.val ^^^ (l.val ||| h.val)) + 2 * (l.val &&& (1 ^^^ h.val)) +
        4 * (h.val &&& (1 ^^^ l.val)) + 3 * (l.val &&& h.val) =
        (Zi.phi (if s.val == 1 then iPow (l.val + 2 * h.val) else 0)).val := by decide
    have hsp := hs.2 x; have hlp := hlo_le x; have hhp := hhi_le x
    exact htab ⟨nib support x.val, by omega⟩ ⟨nib lo x.val, by omega⟩ ⟨nib hi x.val, by omega⟩ hlp hhp
  have hv0 : (packNibs (fun i => (vF i).val)) % 16 = (vF ⟨0, by decide⟩).val := by
    have := nib_packNibs_lt16 (fun i => (vF i).val) (fun i => Nat.lt_trans (vF i).isLt (by decide)) ⟨0, by decide⟩
    simpa [nib] using this
  have hv1 : ((packNibs (fun i => (vF i).val)) / 16) % 16 = (vF ⟨1, by decide⟩).val := by
    have := nib_packNibs_lt16 (fun i => (vF i).val) (fun i => Nat.lt_trans (vF i).isLt (by decide)) ⟨1, by decide⟩
    simpa [nib, Nat.shiftRight_eq_div_pow] using this
  let qF : F5Vec := quotVecF5 evenZi oddZi (decodeMaskZi support lo hi)
  have hd_eq : mod5 (packNibs (fun i => (vF i).val) +
      (5 - (vF ⟨0, by decide⟩).val) * even + (5 - (vF ⟨1, by decide⟩).val) * odd) =
      f5Pack qF := by
    rw [pack_id even heven64, pack_id odd hodd64, pack_mul, pack_mul, pack_add, pack_add]
    rw [mod5_packNibs]
    · change packNibs _ = packNibs (fun i => (qF i).val)
      apply congrArg packNibs; funext x
      rw [heven_nib x, hodd_nib x]
      dsimp only [qF, quotVecF5, quotVecZi]
      rw [Zi.phi_sub, Zi.phi_sub, Zi.phi_mul, Zi.phi_mul]
      dsimp only [evenZi, oddZi]
      change ((vF x).val + (5 - (vF 0).val) * (if wt4 x.val % 2 == 0 then 1 else 0) +
              (5 - (vF 1).val) * (if wt4 x.val % 2 == 1 then 1 else 0)) % 5 =
             ((vF x - vF 0 * Zi.phi (if wt4 x.val % 2 == 0 then 1 else 0) -
               vF 1 * Zi.phi (if wt4 x.val % 2 == 1 then 1 else 0))).val
      cases hev : (wt4 x.val % 2 == 0) with
      | true =>
        have hodd : (wt4 x.val % 2 == 1) = false := by
          have : wt4 x.val % 2 = 0 := of_decide_eq_true hev; simp only [this]; try decide
        simp only [hodd, Bool.false_eq_true, ite_true, ite_false, Zi.phi_one, Zi.phi_zero, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
        have hf : ∀ a b c : Fin 5, (a.val + (5 - b.val)) % 5 = (a - b * 1 - c * 0).val := by decide
        exact hf (vF x) (vF 0) (vF 1)
      | false =>
        have hodd : (wt4 x.val % 2 == 1) = true := by
          have : wt4 x.val % 2 ≠ 0 := fun h => by rw [h] at hev; cases hev
          have : wt4 x.val % 2 = 1 := by omega
          simp only [this]; try decide
        simp only [hodd, Bool.false_eq_true, ite_true, ite_false, Zi.phi_one, Zi.phi_zero, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
        have hf : ∀ a b c : Fin 5, (a.val + (5 - b.val)) % 5 = (a - c * 0 - b * 1).val := by decide
        exact hf (vF x) (vF 1) (vF 0)
    · intro x; rw [heven_nib x, hodd_nib x]
      have hxlt := (vF x).isLt; have h0lt := (vF 0).isLt; have h1lt := (vF 1).isLt
      cases hev : (wt4 x.val % 2 == 0) with
      | true =>
        have hodd : (wt4 x.val % 2 == 1) = false := by
          have : wt4 x.val % 2 = 0 := of_decide_eq_true hev; simp only [this]; try decide
        simp only [hodd, Bool.false_eq_true, ite_true, ite_false]; omega
      | false =>
        have hodd : (wt4 x.val % 2 == 1) = true := by
          have : wt4 x.val % 2 ≠ 0 := fun h => by rw [h] at hev; cases hev
          have : wt4 x.val % 2 = 1 := by omega
          simp only [this]; try decide
        simp only [hodd, Bool.false_eq_true, ite_true, ite_false]; omega
  have hscale2 : ∀ w : F5Vec, mod5 (2 * f5Pack w) = f5Pack (f5Scale 2 w) := by
    intro w
    change mod5 (2 * packNibs (fun i => (w i).val)) = packNibs (fun i => (f5Scale 2 w i).val)
    rw [pack_mul, mod5_packNibs]
    · apply congrArg packNibs; funext x; dsimp only [f5Scale]
      have h : ∀ a : Fin 5, (2 * a.val) % 5 = ((2 : Fin 5) * a).val := by decide
      exact h (w x)
    · intro x; have := (w x).isLt; omega
  have h1q : f5Scale 1 qF = qF := funext fun i => by
    have h : ∀ a : Fin 5, (1 : Fin 5) * a = a := by decide
    exact h (qF i)
  have h4q : f5Scale 2 (f5Scale 2 qF) = f5Scale 4 qF := funext fun i => by
    have h : ∀ a : Fin 5, (2 : Fin 5) * ((2 : Fin 5) * a) = 4 * a := by decide
    exact h (qF i)
  have h3q : f5Scale 2 (f5Scale 4 qF) = f5Scale 3 qF := funext fun i => by
    have h : ∀ a : Fin 5, (2 : Fin 5) * ((4 : Fin 5) * a) = 3 * a := by decide
    exact h (qF i)
  dsimp only [quotientKey, f5Project]
  rw [hv_eq, hv0, hv1, hd_eq, hscale2, hscale2, h4q, hscale2, h3q, h1q]

end Wirkung.StabilizerRankT5
