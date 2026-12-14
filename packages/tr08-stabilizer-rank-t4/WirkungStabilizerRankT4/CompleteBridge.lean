/-
  Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
  Pure Lean 4.36.0 Core (Init only, zero Mathlib, zero Classical.choice):
    - Constructive 4-bit binary RREF showing every nonempty affine subspace
      `A ⊆ F_2^4` matches a canonical chart `(rows, off) ∈ Rays.charts`.
    - Exact quadratic-form representation of any `Z_4` phase `θ` with
      `Δ²θ ≡ 0 (mod 2)` and `Δ³θ ≡ 0 (mod 4)` on `(rows, off)`.
    - Exact bitmask evolution through `enumerateL` and `enumerateQ` proving
      `stabilizerState_canonical` (mapping every `IsStabilizerState4` to a
      canonical index in `Rays.keys`, injectively up to global phase `{1,i,-1,-i}`).
    - Final theorems `stabilizerRankT4_ge_4` and `stabilizerRankT4_exact`
      proving `χ(|T⟩^⊗4) = 4` over ANY `Cyclo8Ring R` (in particular `C`).
-/
import WirkungStabilizerRankT4.StatesBridge

set_option maxHeartbeats 800000
set_option maxRecDepth 200000

namespace Wirkung.StabilizerRankT4

open Rays

-- ============================================================================
-- PART 1: EXACT 4-BIT AFFINE SUBSPACE RREF → CANONICAL CHART IN `Rays.charts`
-- ============================================================================

theorem nat_beq_self (n : Nat) : (n == n) = true := Nat.beq_refl n

theorem pow2_lt_pow2 {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  induction h with
  | refl => rw [Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := a) (by decide); omega
  | step _ ih => rw [Nat.pow_succ]; omega

theorem pow2_le_pow2 {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [Nat.pow_succ]; omega

theorem xor16_lt (a b : Nat) (ha : a < 16) (hb : b < 16) : a ^^^ b < 16 :=
  Nat.xor_lt_two_pow (n := 4) ha hb

theorem xor16_val (a b : Fin 16) : (xor16 a b).val = a.val ^^^ b.val := by
  dsimp only [xor16]; exact Nat.mod_eq_of_lt (xor16_lt a.val b.val a.isLt b.isLt)

theorem xor16_comm (a b : Fin 16) : xor16 a b = xor16 b a :=
  Fin.ext (by rw [xor16_val, xor16_val, Nat.xor_comm])

theorem xor16_assoc (a b c : Fin 16) : xor16 (xor16 a b) c = xor16 a (xor16 b c) :=
  Fin.ext (by rw [xor16_val, xor16_val, xor16_val, xor16_val, Nat.xor_assoc])

theorem xor16_self (a : Fin 16) : xor16 a a = ⟨0, by decide⟩ :=
  Fin.ext (by rw [xor16_val, Nat.xor_self])

theorem xor16_zero (a : Fin 16) : xor16 a ⟨0, by decide⟩ = a :=
  Fin.ext (by rw [xor16_val, Nat.xor_zero])

theorem zero_xor16 (a : Fin 16) : xor16 ⟨0, by decide⟩ a = a :=
  Fin.ext (by rw [xor16_val, Nat.zero_xor])

/-- Exact per-chart structural definitions matching `Rays.chartKeys`. -/
def chartSupport (rows : List Nat) (off : Nat) : Nat :=
  supportMask rows off (List.range (2 ^ rows.length))

def chartLinMasks (rows : List Nat) (off : Nat) : List Nat :=
  let ys := List.range (2 ^ rows.length)
  (List.range rows.length).map fun j => supportMask rows off (ys.filter (·.testBit j))

def chartQuadMasks (rows : List Nat) (off : Nat) : List Nat :=
  let lin := chartLinMasks rows off
  (List.range rows.length).flatMap fun j =>
    (List.range j).map fun k => (lin[j]! &&& lin[k]!)

def mask16Bool (m : Nat) : Bool :=
  (m < 2^64) && (List.range 16).all (fun x => nib m x ≤ 1)

theorem isMask16_of_bool {m : Nat} (h : mask16Bool m = true) : isMask16 m := by
  dsimp only [mask16Bool] at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true h1, fun x => ?_⟩
  exact of_decide_eq_true (List.all_eq_true.mp h2 x.val (List.mem_range.mpr x.isLt))

def chartGood (rows : List Nat) (off : Nat) : Bool :=
  let k := rows.length
  let n := 2 ^ k
  let ys := List.range n
  let sup := chartSupport rows off
  let lin := chartLinMasks rows off
  let quad := chartQuadMasks rows off
  (k ≤ 4) && (off < 16) && rows.all (· < 16) &&
  (pull 0 rows off == off) &&
  ys.all (fun y => pull y rows off < 16) &&
  ys.all (fun y1 => ys.all (fun y2 =>
    pull (y1 ^^^ y2) rows off == (off ^^^ pull y1 rows off ^^^ pull y2 rows off))) &&
  ys.all (fun y1 => ys.all (fun y2 =>
    !(pull y1 rows off == pull y2 rows off) || (y1 == y2))) &&
  (List.range k).all (fun j => pull (2 ^ j) rows off == (off ^^^ rows[j]!)) &&
  mask16Bool sup &&
  (List.range 16).all (fun x => (nib sup x == 1) == ys.any (fun y => pull y rows off == x)) &&
  lin.all (fun m => mask16Bool m && (m &&& sup == m)) &&
  (List.range k).all (fun j =>
    (List.range 16).all (fun x =>
      (nib (lin[j]!) x == 1) == ys.any (fun y => (pull y rows off == x) && y.testBit j))) &&
  quad.all (fun m => mask16Bool m && (m &&& sup == m)) &&
  (List.range k).all (fun j => (List.range j).all (fun m =>
    let idx := j * (j - 1) / 2 + m
    (List.range 16).all (fun x =>
      (nib (quad[idx]!) x == 1) == ys.any (fun y => (pull y rows off == x) && y.testBit j && y.testBit m))))

theorem all_charts_good : charts.all (fun (rows, off) => chartGood rows off) = true := by
  decide

theorem quad_len_eq (k : Nat) (hk : k ≤ 4) :
    ((List.range k).flatMap fun j => List.range j).length = k * (k - 1) / 2 := by
  match k with | 0 | 1 | 2 | 3 | 4 => decide | _ + 5 => omega

/-- Constructive 4-bit RREF for any nonempty affine subspace `A : Fin 16 → Bool`. -/
def hasPivot4 (V : Fin 16 → Bool) (j : Nat) : Bool :=
  (List.finRange 16).any fun v => V v && (v.val % (2^j) == 0) && v.val.testBit j

def pivotMask4 (V : Fin 16 → Bool) : Nat :=
  (if hasPivot4 V 0 then 1 else 0) + (if hasPivot4 V 1 then 2 else 0) +
  (if hasPivot4 V 2 then 4 else 0) + (if hasPivot4 V 3 then 8 else 0)

def rrefRow4 (V : Fin 16 → Bool) (p j : Nat) : Nat :=
  match (List.finRange 16).find? (fun r => V r && (r.val &&& p == 2^j) && (r.val % (2^j) == 0)) with
  | some r => r.val
  | none => 2^j

def rrefRows4 (V : Fin 16 → Bool) : List Nat :=
  let p := pivotMask4 V
  ((List.range 4).filter (p.testBit ·)).map (rrefRow4 V p)

def rrefOff4 (A : Fin 16 → Bool) (p : Nat) : Nat :=
  match (List.finRange 16).find? (fun o => A o && (o.val &&& p == 0)) with
  | some o => o.val
  | none => 0

private theorem mod_two_pow_zero_iff (x j : Nat) :
    x % (2^j) = 0 ↔ ∀ i < j, x.testBit i = false := by
  constructor
  · intro h i hi
    have := Nat.testBit_mod_two_pow x j i
    rw [h, Nat.zero_testBit] at this
    simp only [hi, decide_true, Bool.true_and] at this
    exact this.symm
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    cases Nat.decLt i j with
    | isTrue hi => simp only [hi, decide_true, Bool.true_and, h i hi]
    | isFalse hi => simp only [hi, decide_false, Bool.false_and]

private theorem pow2_ge16 (i : Nat) (h : 4 ≤ i) : 16 ≤ 2 ^ i :=
  Nat.pow_le_pow_right (n := 2) (by decide) h

private theorem testBit_pivotMask4 (V : Fin 16 → Bool) (j : Nat) :
    (pivotMask4 V).testBit j = if j < 4 then hasPivot4 V j else false := by
  have h : ∀ b0 b1 b2 b3 : Bool, ∀ j : Nat,
      ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)).testBit j =
      match j with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ + 4 => false := by
    intro b0 b1 b2 b3 j
    match j with
    | 0 | 1 | 2 | 3 => cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    | j' + 4 =>
      have hlt : (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) < 2 ^ (j' + 4) := by
        have h16 : 16 ≤ 2 ^ (j' + 4) := pow2_ge16 (j' + 4) (by omega)
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
      exact Nat.testBit_lt_two_pow hlt
  rw [pivotMask4, h]
  match j with
  | 0 | 1 | 2 | 3 => rfl
  | j' + 4 =>
    have hnot : ¬ (j' + 4 < 4) := by omega
    simp only [hnot, ite_false]

private theorem pivotMask4_lt16 (V : Fin 16 → Bool) : pivotMask4 V < 16 := by
  dsimp only [pivotMask4]
  cases hasPivot4 V 0 <;> cases hasPivot4 V 1 <;> cases hasPivot4 V 2 <;> cases hasPivot4 V 3 <;>
    simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

private theorem find?_finRange_exists {P : Fin 16 → Bool} (h : ∃ x : Fin 16, P x = true) :
    ∃ y : Fin 16, (List.finRange 16).find? P = some y ∧ P y = true := by
  rcases h with ⟨x, hx⟩
  cases hf : (List.finRange 16).find? P with
  | some y => exact ⟨y, rfl, List.find?_some hf⟩
  | none =>
    have hnone := List.find?_eq_none.mp hf x (List.mem_finRange x)
    exact False.elim (hnone hx)

/-- Pack the pivot bits of `v` along a list of pivot positions `js`. -/
def packPivBits (js : List Nat) (v : Nat) : Nat :=
  js.foldr (fun j acc => (if v.testBit j then 1 else 0) + 2 * acc) 0

private theorem packPivBits_lt (js : List Nat) (v : Nat) : packPivBits js v < 2 ^ js.length := by
  induction js with
  | nil => dsimp only [packPivBits, List.foldr, List.length]; decide
  | cons j js ih =>
    dsimp only [packPivBits, List.foldr, List.length, Nat.pow_succ] at ih ⊢
    cases v.testBit j <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

private theorem pull_packPivBits_and (V : Fin 16 → Bool) (p v : Nat)
    (js : List Nat) (acc : Nat)
    (hjs : ∀ j ∈ js, j < 4 ∧ p.testBit j = true ∧ (rrefRow4 V p j &&& p) = 2^j) :
    (pull (packPivBits js v) (js.map (rrefRow4 V p)) acc &&& p) =
    (acc &&& p) ^^^ js.foldr (fun j a => (if v.testBit j then 2^j else 0) ^^^ a) 0 := by
  -- Prove generalized over `foldl`
  have hfold : ∀ (ks : List Nat) (a : Nat),
      (∀ j ∈ ks, j < 4 ∧ p.testBit j = true ∧ (rrefRow4 V p j &&& p) = 2^j) →
      ((ks.map (rrefRow4 V p)).foldl
        (fun (t : Nat × Nat) b => (t.1 / 2, if t.1 % 2 == 1 then t.2 ^^^ b else t.2))
        (packPivBits ks v, a)).2 &&& p =
      (a &&& p) ^^^ ks.foldr (fun j t => (if v.testBit j then 2^j else 0) ^^^ t) 0 := by
    intro ks; induction ks with
    | nil =>
      intro a _; dsimp only [List.map, List.foldl, List.foldr]
      rw [Nat.xor_zero]
    | cons j ks ih =>
      intro a hall
      have ⟨_, _, hrp⟩ := hall j (List.mem_cons_self ..)
      have htail := fun i hi => hall i (List.mem_cons_of_mem _ hi)
      have hdiv : packPivBits (j :: ks) v / 2 = packPivBits ks v := by
        dsimp only [packPivBits, List.foldr]
        cases v.testBit j <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
      have hmod : (packPivBits (j :: ks) v % 2 == 1) = v.testBit j := by
        dsimp only [packPivBits, List.foldr]
        cases v.testBit j with
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have h0 : ∀ n : Nat, (0 + 2 * n) % 2 = 0 := fun n => by omega
          rw [h0]; rfl
        | true =>
          simp only [ite_true]
          have h1 : ∀ n : Nat, (1 + 2 * n) % 2 = 1 := fun n => by omega
          rw [h1]; rfl
      dsimp only [List.map, List.foldl, List.foldr]
      rw [hdiv, hmod]
      cases hvb : v.testBit j with
      | false =>
        simp only [Bool.false_eq_true, ite_false, Nat.zero_xor]
        exact ih a htail
      | true =>
        simp only [ite_true]
        rw [ih (a ^^^ rrefRow4 V p j) htail]
        have hand_xor : (a ^^^ rrefRow4 V p j) &&& p = (a &&& p) ^^^ (rrefRow4 V p j &&& p) := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and]
          cases a.testBit k <;> cases (rrefRow4 V p j).testBit k <;> cases p.testBit k <;> rfl
        rw [hand_xor, hrp, Nat.xor_assoc]
  exact hfold js acc hjs

/-- Every nonempty affine subspace `A ⊆ F_2^4` matches its RREF chart `(rows, off) ∈ charts`! -/
theorem affine_rref_in_charts (A : Fin 16 → Bool) (x0 : Fin 16)
    (hx0 : A x0 = true)
    (haff : ∀ a b c : Fin 16, A a = true → A b = true → A c = true → A (xor16 (xor16 a b) c) = true) :
    let V : Fin 16 → Bool := fun v => A (xor16 x0 v)
    let p := pivotMask4 V
    let rows := rrefRows4 V
    let off := rrefOff4 A p
    (rows, off) ∈ charts ∧
    (∀ x : Fin 16, A x = (nib (chartSupport rows off) x.val == 1)) := by
  intro V p rows off
  have hVadd : ∀ u w : Fin 16, V u = true → V w = true → V (xor16 u w) = true := by
    intro u w hu hw; dsimp only [V] at hu hw ⊢
    have h := haff (xor16 x0 u) x0 (xor16 x0 w) hu hx0 hw
    have heq : xor16 (xor16 (xor16 x0 u) x0) (xor16 x0 w) = xor16 x0 (xor16 u w) := by
      rw [xor16_assoc x0 u x0, xor16_comm u x0, ← xor16_assoc x0 x0 u, xor16_self, zero_xor16,
          xor16_comm u (xor16 x0 w), xor16_assoc x0 w u, xor16_comm w u]
    rw [heq] at h; exact h
  have hAV : ∀ a v : Fin 16, A a = true → V v = true → A (xor16 a v) = true := by
    intro a v ha hv; dsimp only [V] at hv
    have h := haff a x0 (xor16 x0 v) ha hx0 hv
    have heq : xor16 (xor16 a x0) (xor16 x0 v) = xor16 a v := by
      rw [xor16_assoc, ← xor16_assoc x0 x0 v, xor16_self, zero_xor16]
    rw [heq] at h; exact h
  have pivWit : ∀ j : Nat, hasPivot4 V j = true →
      ∃ w : Fin 16, V w = true ∧ w.val % (2^j) = 0 ∧ w.val.testBit j = true := by
    intro j hj; dsimp only [hasPivot4] at hj
    rcases List.any_eq_true.mp hj with ⟨w, _, hw⟩
    obtain ⟨h1, htb⟩ := Bool.and_eq_true_iff.mp hw
    obtain ⟨hv, hmod⟩ := Bool.and_eq_true_iff.mp h1
    exact ⟨w, hv, Nat.eq_of_beq_eq_true hmod, htb⟩
  have pivRowExists : ∀ j < 4, p.testBit j = true →
      ∃ r : Fin 16, V r = true ∧ (r.val &&& p) = 2^j ∧ r.val % (2^j) = 0 := by
    intro j hj hpj
    have hhp : hasPivot4 V j = true := by
      rw [testBit_pivotMask4] at hpj; simp only [hj, ite_true] at hpj; exact hpj
    obtain ⟨w0, hw0V, hw0m, hw0b⟩ := pivWit j hhp
    have clearStep : ∀ (k : Nat) (hk : k < 4) (hjk : j < k) (w : Fin 16),
        V w = true → w.val % (2^j) = 0 → w.val.testBit j = true →
        (∀ i, j < i → i < k → (w.val &&& p).testBit i = false) →
        ∃ w' : Fin 16, V w' = true ∧ w'.val % (2^j) = 0 ∧ w'.val.testBit j = true ∧
          (∀ i, j < i → i ≤ k → (w'.val &&& p).testBit i = false) := by
      intro k hk hjk w hwV hwm hwb hprev
      cases hpk : p.testBit k with
      | false =>
        refine ⟨w, hwV, hwm, hwb, fun i hi1 hi2 => ?_⟩
        cases Nat.decLt i k with
        | isTrue hlt => exact hprev i hi1 hlt
        | isFalse hge =>
          have hik : i = k := by omega
          subst hik; rw [Nat.testBit_and, hpk, Bool.and_false]
      | true =>
        cases hwk : w.val.testBit k with
        | false =>
          refine ⟨w, hwV, hwm, hwb, fun i hi1 hi2 => ?_⟩
          cases Nat.decLt i k with
          | isTrue hlt => exact hprev i hi1 hlt
          | isFalse hge =>
            have hik : i = k := by omega
            subst hik; rw [Nat.testBit_and, hwk, Bool.false_and]
        | true =>
          have hhpk : hasPivot4 V k = true := by
            rw [testBit_pivotMask4] at hpk; simp only [hk, ite_true] at hpk; exact hpk
          obtain ⟨u, huV, hum, hub⟩ := pivWit k hhpk
          have hum_lt : ∀ i < k, u.val.testBit i = false := (mod_two_pow_zero_iff u.val k).mp hum
          refine ⟨xor16 w u, hVadd w u hwV huV, ?_, ?_, ?_⟩
          · rw [xor16_val, mod_two_pow_zero_iff]; intro i hi
            rw [Nat.testBit_xor, (mod_two_pow_zero_iff w.val j).mp hwm i hi, hum_lt i (by omega)]; rfl
          · rw [xor16_val, Nat.testBit_xor, hwb, hum_lt j hjk]; rfl
          · intro i hi1 hi2
            rw [Nat.testBit_and, xor16_val, Nat.testBit_xor]
            cases Nat.decLt i k with
            | isTrue hlt =>
              rw [hum_lt i hlt, Bool.xor_false, ← Nat.testBit_and]; exact hprev i hi1 hlt
            | isFalse hge =>
              have hik : i = k := by omega
              subst hik; rw [hwk, hub]; rfl
    have hdone : ∃ r : Fin 16, V r = true ∧ r.val % (2^j) = 0 ∧ r.val.testBit j = true ∧
        (∀ i, j < i → i < 4 → (r.val &&& p).testBit i = false) := by
      match j with
      | 3 => exact ⟨w0, hw0V, hw0m, hw0b, fun i h1 h2 => by omega⟩
      | 2 =>
        obtain ⟨w1, a, b, c, d⟩ := clearStep 3 (by decide) (by decide) w0 hw0V hw0m hw0b (fun i h1 h2 => by omega)
        exact ⟨w1, a, b, c, fun i h1 h2 => d i h1 (by omega)⟩
      | 1 =>
        obtain ⟨w1, a1, b1, c1, d1⟩ := clearStep 2 (by decide) (by decide) w0 hw0V hw0m hw0b (fun i h1 h2 => by omega)
        obtain ⟨w2, a2, b2, c2, d2⟩ := clearStep 3 (by decide) (by decide) w1 a1 b1 c1 (fun i h1 h2 => d1 i h1 (by omega))
        exact ⟨w2, a2, b2, c2, fun i h1 h2 => d2 i h1 (by omega)⟩
      | 0 =>
        obtain ⟨w1, a1, b1, c1, d1⟩ := clearStep 1 (by decide) (by decide) w0 hw0V hw0m hw0b (fun i h1 h2 => by omega)
        obtain ⟨w2, a2, b2, c2, d2⟩ := clearStep 2 (by decide) (by decide) w1 a1 b1 c1 (fun i h1 h2 => d1 i h1 (by omega))
        obtain ⟨w3, a3, b3, c3, d3⟩ := clearStep 3 (by decide) (by decide) w2 a2 b2 c2 (fun i h1 h2 => d2 i h1 (by omega))
        exact ⟨w3, a3, b3, c3, fun i h1 h2 => d3 i h1 (by omega)⟩
      | _ + 4 => exact False.elim (by omega)
    obtain ⟨r, hrV, hrm, hrb, hrhi⟩ := hdone
    refine ⟨r, hrV, ?_, hrm⟩
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    cases Nat.decLt i 4 with
    | isFalse hge =>
      have hp0 : p.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pivotMask4_lt16 V) (pow2_ge16 _ (by omega)))
      have hne : j ≠ i := by omega
      simp only [hp0, Bool.and_false, hne, decide_false]
    | isTrue hi4 =>
      cases Nat.decLt i j with
      | isTrue hlt =>
        have hr0 := (mod_two_pow_zero_iff r.val j).mp hrm i hlt
        have hne : j ≠ i := by omega
        simp only [hr0, Bool.false_and, hne, decide_false]
      | isFalse hgej =>
        cases Nat.decEq j i with
        | isTrue heq => subst heq; simp only [hrb, hpj, Bool.and_self, decide_true]
        | isFalse hne =>
          have h0 := hrhi i (by omega) hi4
          rw [Nat.testBit_and] at h0
          simp only [h0, hne, decide_false]
  have rowSpec : ∀ (j : Nat) (hj : j < 4), p.testBit j = true →
      let r := rrefRow4 V p j
      r < 16 ∧ V ⟨r, by
        dsimp only [r, rrefRow4]
        cases (List.finRange 16).find? (fun r => V r && (r.val &&& p == 2^j) && (r.val % (2^j) == 0)) with
        | some u => exact u.isLt
        | none => exact pow2_lt_pow2 hj⟩ = true ∧
      (r &&& p) = 2^j ∧ r % (2^j) = 0 := by
    intro j hj hpj
    obtain ⟨r0, hr0V, hr0p, hr0m⟩ := pivRowExists j hj hpj
    have hex : ∃ r : Fin 16, (V r && (r.val &&& p == 2^j) && (r.val % (2^j) == 0)) = true :=
      ⟨r0, by rw [hr0V, hr0p, hr0m]; simp only [nat_beq_self, Bool.and_self]⟩
    obtain ⟨y, hfy, hpy⟩ := find?_finRange_exists hex
    obtain ⟨h1, hm⟩ := Bool.and_eq_true_iff.mp hpy
    obtain ⟨hV, hp'⟩ := Bool.and_eq_true_iff.mp h1
    dsimp only [rrefRow4]; rw [hfy]
    exact ⟨y.isLt, hV, Nat.eq_of_beq_eq_true hp', Nat.eq_of_beq_eq_true hm⟩
  have offStep : ∀ (j : Nat) (hj : j < 4) (o : Fin 16),
      A o = true → (∀ i < j, (o.val &&& p).testBit i = false) →
      ∃ o' : Fin 16, A o' = true ∧ (∀ i ≤ j, (o'.val &&& p).testBit i = false) := by
    intro j hj o hoA hprev
    cases hpj : p.testBit j with
    | false =>
      refine ⟨o, hoA, fun i hi => ?_⟩
      cases Nat.decLt i j with
      | isTrue hlt => exact hprev i hlt
      | isFalse hge =>
        have hij : i = j := by omega
        subst hij; rw [Nat.testBit_and, hpj, Bool.and_false]
    | true =>
      cases hoj : o.val.testBit j with
      | false =>
        refine ⟨o, hoA, fun i hi => ?_⟩
        cases Nat.decLt i j with
        | isTrue hlt => exact hprev i hlt
        | isFalse hge =>
          have hij : i = j := by omega
          subst hij; rw [Nat.testBit_and, hoj, Bool.false_and]
      | true =>
        obtain ⟨rlt, hrV, hrp, _⟩ := rowSpec j hj hpj
        let rF : Fin 16 := ⟨rrefRow4 V p j, rlt⟩
        refine ⟨xor16 o rF, hAV o rF hoA hrV, fun i hi => ?_⟩
        have hrb : ∀ k, (rF.val &&& p).testBit k = decide (j = k) := by
          intro k; change ((rrefRow4 V p j) &&& p).testBit k = _; rw [hrp, Nat.testBit_two_pow]
        have hbit : ((xor16 o rF).val.testBit i && p.testBit i) =
            (((o.val &&& p).testBit i) ^^ ((rF.val &&& p).testBit i)) := by
          rw [xor16_val, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and]
          cases o.val.testBit i <;> cases rF.val.testBit i <;> cases p.testBit i <;> rfl
        rw [Nat.testBit_and, hbit, hrb i]
        cases Nat.decLt i j with
        | isTrue hlt =>
          have hne : j ≠ i := by omega
          rw [hprev i hlt]; simp only [hne, decide_false, Bool.xor_false]
        | isFalse hge =>
          have : i = j := by omega
          subst this; rw [Nat.testBit_and, hoj, hpj]; simp only [decide_true]; rfl
  have hoffEx : ∃ o : Fin 16, (A o && (o.val &&& p == 0)) = true := by
    obtain ⟨o0, a0, b0⟩ := offStep 0 (by decide) x0 hx0 (fun i hi => False.elim (Nat.not_lt_zero i hi))
    obtain ⟨o1, a1, b1⟩ := offStep 1 (by decide) o0 a0 (fun i hi => b0 i (by omega))
    obtain ⟨o2, a2, b2⟩ := offStep 2 (by decide) o1 a1 (fun i hi => b1 i (by omega))
    obtain ⟨o3, a3, b3⟩ := offStep 3 (by decide) o2 a2 (fun i hi => b2 i (by omega))
    have hop : (o3.val &&& p) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.zero_testBit]
      cases Nat.decLt i 4 with
      | isTrue hi => exact b3 i (by omega)
      | isFalse hge =>
        rw [Nat.testBit_and]
        have hp0 : p.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pivotMask4_lt16 V) (pow2_ge16 _ (by omega)))
        rw [hp0, Bool.and_false]
    exact ⟨o3, by rw [a3, hop]; simp only [nat_beq_self, Bool.and_self]⟩
  obtain ⟨offF, hoffFind, hoffProp⟩ := find?_finRange_exists hoffEx
  clear hoffEx
  obtain ⟨hoffA, hoffP_b⟩ := Bool.and_eq_true_iff.mp hoffProp
  have hoffP : offF.val &&& p = 0 := Nat.eq_of_beq_eq_true hoffP_b
  have hoff_eq : off = offF.val := by dsimp only [off, rrefOff4]; rw [hoffFind]
  have hmem_charts : (rows, off) ∈ charts := by
    have hrowSets : ∀ (js : List Nat), (∀ j ∈ js, j < 4 ∧ p.testBit j = true) →
        js.map (rrefRow4 V p) ∈ rowSets p js := by
      intro js; induction js with
      | nil => intro _; exact List.mem_cons_self ..
      | cons j js ih =>
        intro hall
        have ⟨hj4, hpj⟩ := hall j (List.mem_cons_self ..)
        have htail := ih (fun i hi => hall i (List.mem_cons_of_mem _ hi))
        obtain ⟨rlt, _, hrp, hrm⟩ := rowSpec j hj4 hpj
        have hopt : rrefRow4 V p j ∈ rowOptions p j := by
          dsimp only [rowOptions]; rw [List.mem_filter]
          exact ⟨List.mem_range.mpr rlt, by rw [hrp, hrm]; simp only [nat_beq_self, Bool.and_self]⟩
        dsimp only [rowSets]; rw [List.mem_flatMap]
        refine ⟨rrefRow4 V p j, hopt, ?_⟩
        rw [List.mem_map]; exact ⟨js.map (rrefRow4 V p), htail, rfl⟩
    dsimp only [charts]; rw [List.mem_flatMap]
    refine ⟨p, List.mem_range.mpr (pivotMask4_lt16 V), ?_⟩
    rw [List.mem_flatMap]
    refine ⟨rows, hrowSets ((List.range 4).filter (p.testBit ·)) (fun j hj => by
      have ⟨h1, h2⟩ := List.mem_filter.mp hj
      exact ⟨List.mem_range.mp h1, h2⟩), ?_⟩
    rw [List.mem_map]; refine ⟨off, ?_, rfl⟩
    rw [List.mem_filter]
    exact ⟨List.mem_range.mpr (by rw [hoff_eq]; exact offF.isLt), by rw [hoff_eq, hoffP]; rfl⟩
  -- Every `w ∈ V` with `w &&& p = 0` must be `0`!
  have hV_zero_of_and : ∀ w : Fin 16, V w = true → (w.val &&& p) = 0 → w.val = 0 := by
    intro w hwV hwp
    have hbit0 : ∀ j < 4, w.val.testBit j = false := by
      have hstep : ∀ j < 4, (∀ i < j, w.val.testBit i = false) → w.val.testBit j = false := by
        intro j hj hprev
        cases hwb : w.val.testBit j with
        | false => rfl
        | true =>
          have hmod : w.val % (2^j) = 0 := (mod_two_pow_zero_iff w.val j).mpr hprev
          have hhp : hasPivot4 V j = true := by
            dsimp only [hasPivot4]; rw [List.any_eq_true]
            exact ⟨w, List.mem_finRange w, by rw [hwV, hmod, hwb]; simp only [nat_beq_self, Bool.and_self]⟩
          have hpj : p.testBit j = true := by rw [testBit_pivotMask4]; simp only [hj, ite_true, hhp]
          have h0 := congrArg (fun n => n.testBit j) hwp
          rw [Nat.testBit_and, hwb, hpj, Nat.zero_testBit] at h0
          cases h0
      have b0 := hstep 0 (by decide) (fun i hi => by omega)
      have b1 := hstep 1 (by decide) (fun i hi => by match i with | 0 => exact b0 | _ + 1 => omega)
      have b2 := hstep 2 (by decide) (fun i hi => by match i with | 0 => exact b0 | 1 => exact b1 | _ + 2 => omega)
      have b3 := hstep 3 (by decide) (fun i hi => by match i with | 0 => exact b0 | 1 => exact b1 | 2 => exact b2 | _ + 3 => omega)
      intro j hj; match j with | 0 => exact b0 | 1 => exact b1 | 2 => exact b2 | 3 => exact b3 | _ + 4 => omega
    apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
    cases Nat.decLt j 4 with
    | isTrue hj => exact hbit0 j hj
    | isFalse hge => exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.isLt (pow2_ge16 _ (by omega)))
  -- Every `r ∈ rows` lies in `V`, hence every `pull y rows off` lies in `A`!
  have hrowsV : ∀ r ∈ rows, ∃ h : r < 16, V ⟨r, h⟩ = true := by
    intro r hr; dsimp only [rows, rrefRows4] at hr
    rcases List.mem_map.mp hr with ⟨j, hj, rfl⟩
    have ⟨hj1, hj2⟩ := List.mem_filter.mp hj
    obtain ⟨rlt, hrV, _, _⟩ := rowSpec j (List.mem_range.mp hj1) hj2
    exact ⟨rlt, hrV⟩
  have hpullA : ∀ y : Nat, ∃ h : pull y rows off < 16, A ⟨pull y rows off, h⟩ = true := by
    have hfold : ∀ (rs : List Nat) (m : Nat) (o : Fin 16),
        (∀ r ∈ rs, ∃ h : r < 16, V ⟨r, h⟩ = true) → A o = true →
        ∃ h : (rs.foldl (fun (t : Nat × Nat) b => (t.1 / 2, if t.1 % 2 == 1 then t.2 ^^^ b else t.2)) (m, o.val)).2 < 16,
          A ⟨(rs.foldl (fun (t : Nat × Nat) b => (t.1 / 2, if t.1 % 2 == 1 then t.2 ^^^ b else t.2)) (m, o.val)).2, h⟩ = true := by
      intro rs; induction rs with
      | nil => intro m o _ ho; exact ⟨o.isLt, ho⟩
      | cons r rs ih =>
        intro m o hall ho
        obtain ⟨rlt, hrV⟩ := hall r (List.mem_cons_self ..)
        have htail : ∀ u ∈ rs, ∃ h : u < 16, V ⟨u, h⟩ = true := fun u hu => hall u (List.mem_cons_of_mem _ hu)
        dsimp only [List.foldl]
        cases hm : (m % 2 == 1) with
        | false => simp only [Bool.false_eq_true, ite_false]; exact ih (m / 2) o htail ho
        | true =>
          simp only [ite_true]
          have hstep : A (xor16 o ⟨r, rlt⟩) = true := hAV o ⟨r, rlt⟩ ho hrV
          have hval : (xor16 o ⟨r, rlt⟩).val = o.val ^^^ r := xor16_val o ⟨r, rlt⟩
          have := ih (m / 2) (xor16 o ⟨r, rlt⟩) htail hstep
          simpa only [hval] using this
    intro y; rw [hoff_eq]; exact hfold rows y offF hrowsV hoffA
  -- Conversely, every `x ∈ A` is `pull y rows off` for `y = packPivBits js x.val`!
  have hA_in_pull : ∀ x : Fin 16, A x = true → ∃ y < 2 ^ rows.length, pull y rows off = x.val := by
    intro x hx
    let js := (List.range 4).filter (p.testBit ·)
    let y := packPivBits js x.val
    have hylt : y < 2 ^ rows.length := by
      have hlen : rows.length = js.length := List.length_map ..
      rw [hlen]; exact packPivBits_lt js x.val
    obtain ⟨hplt, hpA⟩ := hpullA y
    let acc : Fin 16 := ⟨pull y rows off, hplt⟩
    have hacc_and : (acc.val &&& p) = (x.val &&& p) := by
      have hjs : ∀ j ∈ js, j < 4 ∧ p.testBit j = true ∧ (rrefRow4 V p j &&& p) = 2^j := by
        intro j hj; have ⟨h1, h2⟩ := List.mem_filter.mp hj
        obtain ⟨_, _, hrp, _⟩ := rowSpec j (List.mem_range.mp h1) h2
        exact ⟨List.mem_range.mp h1, h2, hrp⟩
      have hpa := pull_packPivBits_and V p x.val js off hjs
      change (pull (packPivBits js x.val) (js.map (rrefRow4 V p)) off &&& p) = (x.val &&& p)
      rw [hpa, hoff_eq, hoffP, Nat.zero_xor]
      -- Show `js.foldr (fun j a => (if x.val.testBit j then 2^j else 0) ^^^ a) 0 = x.val &&& p`!
      have hmask : ∀ (m : Nat) (b0 b1 b2 b3 : Bool),
          let p' := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)
          ((List.range 4).filter (p'.testBit ·)).foldr
            (fun j a => (if m.testBit j then 2^j else 0) ^^^ a) 0 = m &&& p' := by
        intro m b0 b1 b2 b3
        apply Nat.eq_of_testBit_eq; intro k
        cases Nat.decLt k 4 with
        | isTrue hk =>
          -- Pure finite check on `m % 16` and `b0..b3`, `k < 4`!
          have hm16 : ∀ (u : Fin 16) (b0 b1 b2 b3 : Bool) (k : Fin 4),
              let p' := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)
              (((List.range 4).filter (p'.testBit ·)).foldr
                (fun j a => (if u.val.testBit j then 2^j else 0) ^^^ a) 0).testBit k.val =
              (u.val &&& p').testBit k.val := by decide
          have hmod_bit : ∀ i < 4, m.testBit i = (m % 16).testBit i := by
            intro i hi; change m.testBit i = (m % 2^4).testBit i
            rw [Nat.testBit_mod_two_pow]; simp only [hi, decide_true, Bool.true_and]
          have hstep_fold : ∀ (ks : List Nat), (∀ j ∈ ks, j < 4) →
              ks.foldr (fun j a => (if m.testBit j then 2^j else 0) ^^^ a) 0 =
              ks.foldr (fun j a => (if (m % 16).testBit j then 2^j else 0) ^^^ a) 0 := by
            intro ks; induction ks with
            | nil => intro _; rfl
            | cons j ks ih =>
              intro hall; dsimp only [List.foldr]
              rw [hmod_bit j (hall j (List.mem_cons_self ..)), ih (fun i hi => hall i (List.mem_cons_of_mem _ hi))]
          rw [hstep_fold _ (fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1)]
          rw [hm16 ⟨m % 16, Nat.mod_lt m (by decide)⟩ b0 b1 b2 b3 ⟨k, hk⟩]
          rw [Nat.testBit_and, Nat.testBit_and, hmod_bit k hk]
        | isFalse hge =>
          have hlt1 : ((List.range 4).filter ((((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0))).testBit ·)).foldr
              (fun j a => (if m.testBit j then 2^j else 0) ^^^ a) 0 < 16 := by
            have hrec : ∀ (ks : List Nat), (∀ j ∈ ks, j < 4) →
                ks.foldr (fun j a => (if m.testBit j then 2^j else 0) ^^^ a) 0 < 16 := by
              intro ks; induction ks with
              | nil => intro _; dsimp only [List.foldr]; decide
              | cons j ks ih =>
                intro hall; dsimp only [List.foldr]
                have hj4 := hall j (List.mem_cons_self ..)
                have hltj : (if m.testBit j then 2^j else 0) < 16 := by
                  have : 2^j < 16 := pow2_lt_pow2 hj4
                  cases m.testBit j <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
                exact xor16_lt _ _ hltj (ih (fun i hi => hall i (List.mem_cons_of_mem _ hi)))
            exact hrec _ (fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1)
          have hlt2 : ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)) < 16 := by
            cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
          have hlt3 : m &&& ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)) < 16 :=
            Nat.lt_of_le_of_lt Nat.and_le_right hlt2
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt1 (pow2_ge16 _ (by omega))),
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt3 (pow2_ge16 _ (by omega)))]
      exact hmask x.val (hasPivot4 V 0) (hasPivot4 V 1) (hasPivot4 V 2) (hasPivot4 V 3)
    -- Therefore `w = xor16 acc x ∈ V` has `w &&& p = 0`, hence `w = 0`, hence `acc = x`!
    have hwV : V (xor16 acc x) = true := by
      dsimp only [V]
      have h := haff x0 acc x hx0 hpA hx
      rw [xor16_assoc] at h; exact h
    have hwp : ((xor16 acc x).val &&& p) = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, xor16_val, Nat.testBit_xor, Nat.zero_testBit]
      have hk := congrArg (fun n => n.testBit k) hacc_and
      rw [Nat.testBit_and, Nat.testBit_and] at hk
      cases ha : acc.val.testBit k <;> cases hx' : x.val.testBit k <;> cases hp' : p.testBit k <;> (rw [ha, hx', hp'] at hk; cases hk <;> rfl)
    have hw0 := hV_zero_of_and (xor16 acc x) hwV hwp
    rw [xor16_val] at hw0
    have heq : acc.val = x.val := by
      apply Nat.eq_of_testBit_eq; intro k
      have hk := congrArg (fun n => n.testBit k) hw0
      rw [Nat.testBit_xor, Nat.zero_testBit] at hk
      exact (by decide : ∀ a b : Bool, (a ^^ b) = false → a = b) _ _ hk
    exact ⟨y, hylt, heq⟩
  -- Combine with `chartGood rows off` support equivalence!
  have hgood : chartGood rows off = true :=
    List.all_eq_true.mp all_charts_good (rows, off) hmem_charts
  have hsup_iff : ∀ x : Fin 16,
      (nib (chartSupport rows off) x.val == 1) =
      (List.range (2 ^ rows.length)).any (fun y => pull y rows off == x.val) := by
    intro x
    -- Unpack the 10th conjunct of `chartGood`
    dsimp only [chartGood] at hgood
    have h1 := (Bool.and_eq_true_iff.mp hgood).1
    have h2 := (Bool.and_eq_true_iff.mp h1).1
    have h3 := (Bool.and_eq_true_iff.mp h2).1
    have h4 := (Bool.and_eq_true_iff.mp h3).1
    have h5 := (Bool.and_eq_true_iff.mp h4).2
    exact of_decide_eq_true (List.all_eq_true.mp h5 x.val (List.mem_range.mpr x.isLt))
  refine ⟨hmem_charts, fun x => ?_⟩
  rw [hsup_iff x]
  cases hAx : A x with
  | true =>
    obtain ⟨y, hylt, hy⟩ := hA_in_pull x hAx
    symm; rw [List.any_eq_true]
    exact ⟨y, List.mem_range.mpr hylt, by rw [hy]; exact nat_beq_self _⟩
  | false =>
    cases hany : (List.range (2 ^ rows.length)).any (fun y => pull y rows off == x.val) with
    | false => rfl
    | true =>
      rcases List.any_eq_true.mp hany with ⟨y, _, hy⟩
      have hyeq : pull y rows off = x.val := Nat.eq_of_beq_eq_true hy
      obtain ⟨hplt, hpA⟩ := hpullA y
      have hfx : (⟨pull y rows off, hplt⟩ : Fin 16) = x := Fin.ext hyeq
      rw [hfx, hAx] at hpA; cases hpA

end Wirkung.StabilizerRankT4
