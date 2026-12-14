/-
  Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
  Pure Lean 4.36.0 Core (Init only, zero Mathlib, zero Classical.choice):
    - Exact quadratic-form representation of any Z_4 phase θ with Δ²θ ≡ 0 (mod 2)
      and Δ³θ ≡ 0 (mod 4) on any canonical chart `(rows, off) ∈ Rays.charts`.
    - Exact bitmask evolution through `enumerateL` and `enumerateQ` proving
      `stabilizerState_canonical` (mapping every `IsStabilizerState4` to a
      unique ray index in `Rays.keys` up to global phase `{1, i, -1, -i}`).
    - Final theorems `stabilizerRankT4_ge_4` and `stabilizerRankT4_exact`
      proving `χ(|T⟩^⊗4) = 4` over ANY `Cyclo8Ring R` (in particular `C`).
-/
import WirkungStabilizerRankT5.CompleteBridge
import WirkungStabilizerRankT5.RaysCert

set_option maxHeartbeats 800000
set_option maxRecDepth 200000

namespace Wirkung.StabilizerRankT5

open Rays

-- ============================================================================
-- PART 1: UNPACKING `chartGood rows off = true`
-- ============================================================================

structure ChartSpec (rows : List Nat) (off : Nat) : Prop where
  hk4      : rows.length ≤ 4
  hoff16   : off < 16
  hpull0   : pull 0 rows off = off
  hpull16  : ∀ y < 2 ^ rows.length, pull y rows off < 16
  hpullXor : ∀ y1 < 2 ^ rows.length, ∀ y2 < 2 ^ rows.length,
               pull (y1 ^^^ y2) rows off = (off ^^^ pull y1 rows off ^^^ pull y2 rows off)
  hpullInj : ∀ y1 < 2 ^ rows.length, ∀ y2 < 2 ^ rows.length,
               pull y1 rows off = pull y2 rows off → y1 = y2
  hsupMask : isMask16 (chartSupport rows off)
  hsupIff  : ∀ x : Fin 16, (nib (chartSupport rows off) x.val == 1) =
               (List.range (2 ^ rows.length)).any (fun y => pull y rows off == x.val)
  hlinMask : ∀ m ∈ chartLinMasks rows off, isMask16 m ∧ (m &&& chartSupport rows off) = m
  hlinIff  : ∀ j < rows.length, ∀ x : Fin 16,
               (nib ((chartLinMasks rows off)[j]!) x.val == 1) =
               (List.range (2 ^ rows.length)).any (fun y => (pull y rows off == x.val) && y.testBit j)
  hquadMask : ∀ m ∈ chartQuadMasks rows off, isMask16 m ∧ (m &&& chartSupport rows off) = m
  hquadIff : ∀ j < rows.length, ∀ m < j, ∀ x : Fin 16,
               (nib ((chartQuadMasks rows off)[j * (j - 1) / 2 + m]!) x.val == 1) =
               (List.range (2 ^ rows.length)).any
                 (fun y => (pull y rows off == x.val) && y.testBit j && y.testBit m)

private theorem chartSpec_of_mem {rows : List Nat} {off : Nat} (hmem : (rows, off) ∈ charts) :
    ChartSpec rows off := by
  have hg : chartGood rows off = true := List.all_eq_true.mp all_charts_good (rows, off) hmem
  dsimp only [chartGood] at hg
  obtain ⟨h13, h14⟩ := Bool.and_eq_true_iff.mp hg
  obtain ⟨h12, h13'⟩ := Bool.and_eq_true_iff.mp h13
  obtain ⟨h11, h12'⟩ := Bool.and_eq_true_iff.mp h12
  obtain ⟨h10, h11'⟩ := Bool.and_eq_true_iff.mp h11
  obtain ⟨h9, h10'⟩ := Bool.and_eq_true_iff.mp h10
  obtain ⟨h8, h9'⟩ := Bool.and_eq_true_iff.mp h9
  obtain ⟨h7, _⟩ := Bool.and_eq_true_iff.mp h8
  obtain ⟨h6, h7'⟩ := Bool.and_eq_true_iff.mp h7
  obtain ⟨h5, h6'⟩ := Bool.and_eq_true_iff.mp h6
  obtain ⟨h4, h5'⟩ := Bool.and_eq_true_iff.mp h5
  obtain ⟨h3, h4'⟩ := Bool.and_eq_true_iff.mp h4
  obtain ⟨h2, _⟩ := Bool.and_eq_true_iff.mp h3
  obtain ⟨h1, h2'⟩ := Bool.and_eq_true_iff.mp h2
  refine ⟨of_decide_eq_true h1, of_decide_eq_true h2', Nat.eq_of_beq_eq_true h4', ?_, ?_, ?_,
          isMask16_of_bool h9', ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact of_decide_eq_true (List.all_eq_true.mp h5' y (List.mem_range.mpr hy))
  · intro y1 hy1 y2 hy2
    have t1 := List.all_eq_true.mp h6' y1 (List.mem_range.mpr hy1)
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp t1 y2 (List.mem_range.mpr hy2))
  · intro y1 hy1 y2 hy2 heq
    have t1 := List.all_eq_true.mp h7' y1 (List.mem_range.mpr hy1)
    have t2 := List.all_eq_true.mp t1 y2 (List.mem_range.mpr hy2)
    rw [heq] at t2
    simp only [nat_beq_self, Bool.not_true, Bool.false_or] at t2
    exact Nat.eq_of_beq_eq_true t2
  · intro x
    exact eq_of_beq (List.all_eq_true.mp h10' x.val (List.mem_range.mpr x.isLt))
  · intro m hm
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h11' m hm)
    exact ⟨isMask16_of_bool ha, Nat.eq_of_beq_eq_true hb⟩
  · intro j hj x
    have t1 := List.all_eq_true.mp h12' j (List.mem_range.mpr hj)
    exact eq_of_beq (List.all_eq_true.mp t1 x.val (List.mem_range.mpr x.isLt))
  · intro m hm
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h13' m hm)
    exact ⟨isMask16_of_bool ha, Nat.eq_of_beq_eq_true hb⟩
  · intro j hj m hm x
    have t1 := List.all_eq_true.mp h14 j (List.mem_range.mpr hj)
    have t2 := List.all_eq_true.mp t1 m (List.mem_range.mpr hm)
    exact eq_of_beq (List.all_eq_true.mp t2 x.val (List.mem_range.mpr x.isLt))

-- Exact nibble value of linear and quadratic masks at `pull y rows off`:
private theorem nib_eq_of_mask {m x : Nat} (hm : isMask16 m) (hx : x < 16) :
    nib m x = if (nib m x == 1) then 1 else 0 := by
  have hle : nib m x ≤ 1 := hm.2 ⟨x, hx⟩
  cases h : nib m x with
  | zero => rfl
  | succ k =>
    have hk : k = 0 := by omega
    subst hk; rfl

private theorem linMask_nib_at_pull {rows : List Nat} {off : Nat} (spec : ChartSpec rows off)
    {j y : Nat} (hj : j < rows.length) (hy : y < 2 ^ rows.length) :
    nib ((chartLinMasks rows off)[j]!) (pull y rows off) = if y.testBit j then 1 else 0 := by
  have hlen : (chartLinMasks rows off).length = rows.length := by
    dsimp only [chartLinMasks]; rw [List.length_map, List.length_range]
  have hmem : (chartLinMasks rows off)[j]! ∈ chartLinMasks rows off := by
    have hj' : j < (chartLinMasks rows off).length := by omega
    rw [getElem!_pos _ j hj']
    exact List.getElem_mem hj'
  have hm := (spec.hlinMask _ hmem).1
  have hlt := spec.hpull16 y hy
  rw [nib_eq_of_mask hm hlt]
  have hiff := spec.hlinIff j hj ⟨pull y rows off, hlt⟩
  dsimp only at hiff
  rw [hiff]
  have hany : (List.range (2 ^ rows.length)).any (fun y' => (pull y' rows off == pull y rows off) && y'.testBit j) =
              y.testBit j := by
    cases htb : y.testBit j with
    | true =>
      rw [List.any_eq_true]
      exact ⟨y, List.mem_range.mpr hy, by rw [htb]; simp only [nat_beq_self, Bool.and_self]⟩
    | false =>
      cases h : (List.range (2 ^ rows.length)).any (fun y' => (pull y' rows off == pull y rows off) && y'.testBit j) with
      | false => rfl
      | true =>
        rcases List.any_eq_true.mp h with ⟨y', hy', hcond⟩
        obtain ⟨heq, htb'⟩ := Bool.and_eq_true_iff.mp hcond
        have hy'eq := spec.hpullInj y' (List.mem_range.mp hy') y hy (Nat.eq_of_beq_eq_true heq)
        subst hy'eq; rw [htb] at htb'; cases htb'
  rw [hany]

private theorem quadMask_nib_at_pull {rows : List Nat} {off : Nat} (spec : ChartSpec rows off)
    {j m y : Nat} (hj : j < rows.length) (hmj : m < j) (hy : y < 2 ^ rows.length) :
    nib ((chartQuadMasks rows off)[j * (j - 1) / 2 + m]!) (pull y rows off) =
    if y.testBit j && y.testBit m then 1 else 0 := by
  have hidx_lt : j * (j - 1) / 2 + m < (chartQuadMasks rows off).length := by
    have hqlen : (chartQuadMasks rows off).length = rows.length * (rows.length - 1) / 2 := by
      dsimp only [chartQuadMasks]
      have h : ∀ (k : Nat) (f : Nat → Nat → Nat),
          ((List.range k).flatMap fun a => (List.range a).map (f a)).length =
          ((List.range k).flatMap fun a => List.range a).length := by
        intro k f
        have hstep : ∀ l : List Nat,
            (l.flatMap fun a => (List.range a).map (f a)).length =
            (l.flatMap fun a => List.range a).length := by
          intro l; induction l with
          | nil => rfl
          | cons a as ih => simp only [List.flatMap_cons, List.length_append, List.length_map, ih]
        exact hstep (List.range k)
      rw [h, quad_len_eq rows.length spec.hk4]
    rw [hqlen]
    have hfin : ∀ K j m : Fin 5, j.val < K.val → m.val < j.val →
        j.val * (j.val - 1) / 2 + m.val < K.val * (K.val - 1) / 2 := by decide
    have hk5 : rows.length < 5 := Nat.lt_succ_of_le spec.hk4
    exact hfin ⟨rows.length, hk5⟩ ⟨j, Nat.lt_trans hj hk5⟩ ⟨m, Nat.lt_trans hmj (Nat.lt_trans hj hk5)⟩ hj hmj
  have hmem : (chartQuadMasks rows off)[j * (j - 1) / 2 + m]! ∈ chartQuadMasks rows off := by
    rw [getElem!_pos (chartQuadMasks rows off) (j * (j - 1) / 2 + m) hidx_lt]; exact List.getElem_mem hidx_lt
  have hm := (spec.hquadMask _ hmem).1
  have hlt := spec.hpull16 y hy
  rw [nib_eq_of_mask hm hlt]
  have hiff := spec.hquadIff j hj m hmj ⟨pull y rows off, hlt⟩
  dsimp only at hiff
  rw [hiff]
  have hany : (List.range (2 ^ rows.length)).any
                (fun y' => (pull y' rows off == pull y rows off) && y'.testBit j && y'.testBit m) =
              (y.testBit j && y.testBit m) := by
    cases htb : (y.testBit j && y.testBit m) with
    | true =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp htb
      rw [List.any_eq_true]
      exact ⟨y, List.mem_range.mpr hy, by rw [h1, h2]; simp only [nat_beq_self, Bool.and_self]⟩
    | false =>
      cases h : (List.range (2 ^ rows.length)).any
                  (fun y' => (pull y' rows off == pull y rows off) && y'.testBit j && y'.testBit m) with
      | false => rfl
      | true =>
        rcases List.any_eq_true.mp h with ⟨y', hy', hcond⟩
        obtain ⟨h12, h2⟩ := Bool.and_eq_true_iff.mp hcond
        obtain ⟨heq, h1⟩ := Bool.and_eq_true_iff.mp h12
        have hy'eq := spec.hpullInj y' (List.mem_range.mp hy') y hy (Nat.eq_of_beq_eq_true heq)
        subst hy'eq
        rw [h1, h2] at htb; cases htb
  rw [hany]

-- ============================================================================
-- PART 2: QUADRATIC Z_4 PHASE EXTRACTION ON ANY CANONICAL CHART
-- ============================================================================

/-- Weighted dot product `Σ c_i * nib m_i x` over two parallel lists. -/
def maskDot : List Nat → List Nat → Nat → Nat
  | [], _, _ => 0
  | _, [], _ => 0
  | m :: ms, c :: cs, x => c * nib m x + maskDot ms cs x

/-- Constructive quadratic phase extraction on a canonical chart `(rows, off)`. -/
private theorem mod2_shift (u v w p q r : Nat) (hu : u < 4) (hv : v < 4) (hw : w < 4)
    (_hp : p < 4) (hq : q < 4) (_hr : r < 4)
    (h1' : (p + r) % 2 = (v + w) % 2) (h2' : (u + r) % 2 = (q + p) % 2) :
    ((u + 4 - q) % 4) % 2 = ((v + 4 - q) % 4 + (w + 4 - q) % 4) % 2 := by
  have e : ∀ x : Nat, x < 4 → ((x + 4 - q) % 4) % 2 = (x + 4 - q) % 2 := fun x _ => by omega
  rw [e u hu, Nat.add_mod, e v hv, e w hw, ← Nat.add_mod]
  omega

private theorem mod4_cancel (a1 a2 a3 a4 b1 b2 b3 b4 u v w z : Nat)
    (hA : (a1 + a2 + u + v) % 4 = (b1 + b2 + w + z) % 4)
    (hB : (b3 + b4 + u + v) % 4 = (a3 + a4 + w + z) % 4) :
    (a1 + a2 + a3 + a4) % 4 = (b1 + b2 + b3 + b4) % 4 := by
  have h1 : ((a1 + a2 + u + v) + (a3 + a4 + w + z)) % 4 =
            ((b1 + b2 + w + z) + (b3 + b4 + u + v)) % 4 := by
    rw [Nat.add_mod, hA, ← hB, ← Nat.add_mod]
  have h2 : (a1 + a2 + u + v) + (a3 + a4 + w + z) = (a1 + a2 + a3 + a4) + (u + v + w + z) := by omega
  have h3 : (b1 + b2 + w + z) + (b3 + b4 + u + v) = (b1 + b2 + b3 + b4) + (u + v + w + z) := by omega
  rw [h2, h3] at h1
  generalize a1 + a2 + a3 + a4 = X at h1 ⊢
  generalize b1 + b2 + b3 + b4 = Y at h1 ⊢
  generalize u + v + w + z = Z at h1
  omega

private theorem mod4_shift (a1 a2 a3 a4 b1 b2 b3 t : Nat) (ht : t < 4)
    (heq : (a1 + a2 + a3 + a4) % 4 = (b1 + b2 + b3 + t) % 4) :
    ((a1 + 4 - t) % 4 + (a2 + 4 - t) % 4 + (a3 + 4 - t) % 4 + (a4 + 4 - t) % 4) % 4 =
    ((b1 + 4 - t) % 4 + (b2 + 4 - t) % 4 + (b3 + 4 - t) % 4) % 4 := by
  have h3s : ∀ x y z : Nat, (x % 4 + y % 4 + z % 4) % 4 = (x + y + z) % 4 := by
    intro x y z
    rw [Nat.add_mod (x % 4 + y % 4), Nat.mod_mod, Nat.add_mod (x % 4), Nat.mod_mod, Nat.mod_mod,
        ← Nat.add_mod x y 4, ← Nat.add_mod (x + y) z 4]
  have h4s : ∀ w x y z : Nat, (w % 4 + x % 4 + y % 4 + z % 4) % 4 = (w + x + y + z) % 4 := by
    intro w x y z
    rw [Nat.add_mod (w % 4 + x % 4 + y % 4), Nat.mod_mod, h3s, ← Nat.add_mod (w + x + y) z 4]
  rw [h4s, h3s]
  have hsub : ∀ x : Nat, x + 4 - t = x + (4 - t) := fun x => Nat.add_sub_assoc (Nat.le_of_lt ht) x
  rw [hsub a1, hsub a2, hsub a3, hsub a4, hsub b1, hsub b2, hsub b3]
  let d := 4 - t
  have eL : (a1 + d) + (a2 + d) + (a3 + d) + (a4 + d) = (a1 + a2 + a3 + a4) + 4 * d := by omega
  have eR : (b1 + d) + (b2 + d) + (b3 + d) = (b1 + b2 + b3 + t) + 4 * (3 - t) := by dsimp only [d]; omega
  change ((a1 + d) + (a2 + d) + (a3 + d) + (a4 + d)) % 4 = ((b1 + d) + (b2 + d) + (b3 + d)) % 4
  rw [eL, eR, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]; exact heq

private theorem pair_quad_mod4 (a b c : Fin 4) (h : c.val % 2 = (a.val + b.val) % 2) :
    c.val = (a.val + b.val + 2 * (((c.val + 4 - (a.val + b.val) % 4) % 4) / 2)) % 4 := by
  revert h; match a, b, c with | ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩ => exact (by decide : ∀ a b c : Fin 4, c.val % 2 = (a.val + b.val) % 2 → c.val = (a.val + b.val + 2 * (((c.val + 4 - (a.val + b.val) % 4) % 4) / 2)) % 4) ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩

private theorem solve_wt3 (g a b c q1 q2 q3 : Nat) (hg : g < 4)
    (h : (g + a + b + c) % 4 = ((b + a + 2 * q1) % 4 + (c + a + 2 * q2) % 4 + (c + b + 2 * q3) % 4) % 4) :
    g = (a + b + c + 2 * (q1 + q2 + q3)) % 4 := by
  have h3s : ∀ x y z : Nat, (x % 4 + y % 4 + z % 4) % 4 = (x + y + z) % 4 := by
    intro x y z
    rw [Nat.add_mod (x % 4 + y % 4), Nat.mod_mod, Nat.add_mod (x % 4), Nat.mod_mod, Nat.mod_mod,
        ← Nat.add_mod x y 4, ← Nat.add_mod (x + y) z 4]
  rw [h3s] at h
  have eL : g + a + b + c = g + (a + b + c) := by omega
  have eR : (b + a + 2 * q1) + (c + a + 2 * q2) + (c + b + 2 * q3) =
            (a + b + c + 2 * (q1 + q2 + q3)) + (a + b + c) := by omega
  rw [eL, eR] at h
  generalize a + b + c = S at h ⊢
  generalize q1 + q2 + q3 = Q at h ⊢
  omega

private theorem solve_wt4 (g a b c d q10 q20 q21 q30 q31 q32 g13 g14 : Nat)
    (hg : g < 4) (_hg13 : g13 < 4) (_hg14 : g14 < 4)
    (h13 : g13 = (a + c + d + 2 * (q20 + q30 + q32)) % 4)
    (h14 : g14 = (b + c + d + 2 * (q21 + q31 + q32)) % 4)
    (h15 : (g + a + b + (d + c + 2 * q32) % 4) % 4 = ((b + a + 2 * q10) % 4 + g13 + g14) % 4) :
    g = (a + b + c + d + 2 * (q10 + q20 + q21 + q30 + q31 + q32)) % 4 := by
  rw [h13, h14] at h15
  have h3s : ∀ x y z : Nat, (x % 4 + y % 4 + z % 4) % 4 = (x + y + z) % 4 := by
    intro x y z
    rw [Nat.add_mod (x % 4 + y % 4), Nat.mod_mod, Nat.add_mod (x % 4), Nat.mod_mod, Nat.mod_mod,
        ← Nat.add_mod x y 4, ← Nat.add_mod (x + y) z 4]
  have m4r : ∀ x y : Nat, (x + y % 4) % 4 = (x + y) % 4 := fun x y => by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h3s, m4r] at h15
  have eL : g + a + b + (d + c + 2 * q32) = g + (a + b + c + d + 2 * q32) := by omega
  have eR : (b + a + 2 * q10) + (a + c + d + 2 * (q20 + q30 + q32)) + (b + c + d + 2 * (q21 + q31 + q32)) =
            (a + b + c + d + 2 * (q10 + q20 + q21 + q30 + q31 + q32)) + (a + b + c + d + 2 * q32) := by omega
  rw [eL, eR] at h15
  generalize a + b + c + d + 2 * q32 = S at h15
  generalize a + b + c + d + 2 * (q10 + q20 + q21 + q30 + q31 + q32) = T at h15 ⊢
  omega

theorem quad_phase_on_chart
    (A : Fin 16 → Bool) (x0 : Fin 16) (θ : Fin 16 → Fin 4)
    (hx0 : A x0 = true)
    (haff : ∀ a b c : Fin 16, A a = true → A b = true → A c = true →
              A (xor16 (xor16 a b) c) = true)
    (hΔ2 : ∀ a b : Fin 16, A a = true → A b = true →
              ((θ (xor16 (xor16 x0 a) b)).val + (θ x0).val) % 2 = ((θ a).val + (θ b).val) % 2)
    (hΔ3 : ∀ a b c : Fin 16, A a = true → A b = true → A c = true →
              ((θ (xor16 (xor16 a b) c)).val + (θ a).val + (θ b).val + (θ c).val) % 4 =
              ((θ (xor16 (xor16 x0 a) b)).val + (θ (xor16 (xor16 x0 a) c)).val +
               (θ (xor16 (xor16 x0 b) c)).val + (θ x0).val) % 4)
    {rows : List Nat} {off : Nat} (hmem : (rows, off) ∈ charts) (hoff16 : off < 16)
    (hAsup : ∀ x : Fin 16, A x = (nib (chartSupport rows off) x.val == 1)) :
    ∃ (cs bs : List Nat),
      cs.length = rows.length ∧ (∀ c ∈ cs, c < 4) ∧
      bs.length = (chartQuadMasks rows off).length ∧ (∀ b ∈ bs, b < 2) ∧
      ∀ x : Fin 16, A x = true →
        ((θ x).val + 4 - (θ ⟨off, hoff16⟩).val) % 4 =
        (maskDot (chartLinMasks rows off) cs x.val +
         2 * maskDot (chartQuadMasks rows off) bs x.val) % 4 := by
  have spec : ChartSpec rows off := chartSpec_of_mem hmem
  let offF : Fin 16 := ⟨off, hoff16⟩
  have h2pow_pos : 0 < 2 ^ rows.length := Nat.pow_pos (by decide)
  have hpullA : ∀ y (hy : y < 2 ^ rows.length), A ⟨pull y rows off, spec.hpull16 y hy⟩ = true := by
    intro y hy
    rw [hAsup, spec.hsupIff, List.any_eq_true]
    exact ⟨y, List.mem_range.mpr hy, nat_beq_self _⟩
  have hoffA : A offF = true := by
    have h0 := hpullA 0 h2pow_pos
    have heq : (⟨pull 0 rows off, spec.hpull16 0 h2pow_pos⟩ : Fin 16) = offF := Fin.ext spec.hpull0
    rw [heq] at h0; exact h0
  -- Shift basepoint of Δ² and Δ³ from `x0` to `offF`:
  let f : Fin 16 → Nat := fun x => ((θ x).val + 4 - (θ offF).val) % 4
  have hf_lt : ∀ x, f x < 4 := fun x => Nat.mod_lt _ (by decide)
  have hf_off : f offF = 0 := by dsimp only [f]; have := (θ offF).isLt; omega
  have hfΔ2 : ∀ a b : Fin 16, A a = true → A b = true →
      f (xor16 (xor16 offF a) b) % 2 = (f a + f b) % 2 := by
    intro a b ha hb
    have h1 := hΔ2 a b ha hb
    have hxabA : A (xor16 (xor16 x0 a) b) = true := haff x0 a b hx0 ha hb
    have h2 := hΔ2 offF (xor16 (xor16 x0 a) b) hoffA hxabA
    have heq : xor16 (xor16 x0 offF) (xor16 (xor16 x0 a) b) = xor16 (xor16 offF a) b := by
      apply Fin.ext; simp only [xor16_val]
      apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]
      cases a.val.testBit t <;> cases b.val.testBit t <;> cases offF.val.testBit t <;> cases x0.val.testBit t <;> rfl
    rw [heq] at h2
    dsimp only [f]
    exact mod2_shift _ _ _ _ _ _ (θ _).isLt (θ a).isLt (θ b).isLt (θ _).isLt (θ offF).isLt (θ x0).isLt h1 h2
  have hfΔ3 : ∀ a b c : Fin 16, A a = true → A b = true → A c = true →
      (f (xor16 (xor16 a b) c) + f a + f b + f c) % 4 =
      (f (xor16 (xor16 offF a) b) + f (xor16 (xor16 offF a) c) +
       f (xor16 (xor16 offF b) c)) % 4 := by
    intro a b c ha hb hc
    let b' := xor16 (xor16 offF x0) b
    let c' := xor16 (xor16 offF x0) c
    have hb'A : A b' = true := haff offF x0 b hoffA hx0 hb
    have hc'A : A c' = true := haff offF x0 c hoffA hx0 hc
    have h1 := hΔ3 a b' c' ha hb'A hc'A
    have h2 := hΔ3 offF b' c' hoffA hb'A hc'A
    have e1 : xor16 (xor16 a b') c' = xor16 (xor16 a b) c := by
      apply Fin.ext; simp only [b', c', xor16_val]
      apply Nat.eq_of_testBit_eq; intro t
      simp only [Nat.testBit_xor]
      cases a.val.testBit t <;> cases b.val.testBit t <;> cases c.val.testBit t <;>
        cases offF.val.testBit t <;> cases x0.val.testBit t <;> rfl
    have e2 : xor16 (xor16 x0 a) b' = xor16 (xor16 offF a) b := by
      apply Fin.ext; simp only [b', xor16_val]
      apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]
      cases a.val.testBit t <;> cases b.val.testBit t <;>
        cases offF.val.testBit t <;> cases x0.val.testBit t <;> rfl
    have e3 : xor16 (xor16 x0 a) c' = xor16 (xor16 offF a) c := by
      apply Fin.ext; simp only [c', xor16_val]
      apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]
      cases a.val.testBit t <;> cases c.val.testBit t <;>
        cases offF.val.testBit t <;> cases x0.val.testBit t <;> rfl
    have e4 : xor16 (xor16 offF b') c' = xor16 (xor16 offF b) c := by
      apply Fin.ext; simp only [b', c', xor16_val]
      apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]
      cases b.val.testBit t <;> cases c.val.testBit t <;>
        cases offF.val.testBit t <;> cases x0.val.testBit t <;> rfl
    have e5 : xor16 (xor16 x0 offF) b' = b := by
      apply Fin.ext; simp only [b', xor16_val]
      apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]
      cases b.val.testBit t <;> cases offF.val.testBit t <;> cases x0.val.testBit t <;> rfl
    have e6 : xor16 (xor16 x0 offF) c' = c := by
      apply Fin.ext; simp only [c', xor16_val]
      apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]
      cases c.val.testBit t <;> cases offF.val.testBit t <;> cases x0.val.testBit t <;> rfl
    rw [e1, e2, e3] at h1
    rw [e4, e5, e6] at h2
    have hraw := mod4_cancel _ _ _ _ _ _ _ _ _ _ _ _ h1 h2
    dsimp only [f]
    exact mod4_shift _ _ _ _ _ _ _ _ (θ offF).isLt hraw
  -- Pullback phase `g y := f (pull y rows off)` for `y < 2^k`:
  let k := rows.length
  let g : Nat → Nat := fun y =>
    match Nat.decLt y (2 ^ k) with
    | isTrue hy => f ⟨pull y rows off, spec.hpull16 y hy⟩
    | isFalse _ => 0
  have hg_lt : ∀ y, g y < 4 := by
    intro y; dsimp only [g]
    cases Nat.decLt y (2 ^ k) with
    | isTrue hy => exact hf_lt _
    | isFalse _ => exact (by decide : 0 < 4)
  have hg_eq : ∀ y (hy : y < 2 ^ k), g y = f ⟨pull y rows off, spec.hpull16 y hy⟩ := by
    intro y hy; dsimp only [g]
    cases Nat.decLt y (2 ^ k) with
    | isTrue _ => rfl
    | isFalse hn => exact False.elim (hn hy)
  have hg0 : g 0 = 0 := by
    rw [hg_eq 0 h2pow_pos]
    have : (⟨pull 0 rows off, spec.hpull16 0 h2pow_pos⟩ : Fin 16) = offF := Fin.ext spec.hpull0
    rw [this]; exact hf_off
  have hgΔ2 : ∀ y1 y2, y1 < 2 ^ k → y2 < 2 ^ k →
      g (y1 ^^^ y2) % 2 = (g y1 + g y2) % 2 := by
    intro y1 y2 h1 h2
    have h12 : y1 ^^^ y2 < 2 ^ k := Nat.xor_lt_two_pow h1 h2
    rw [hg_eq _ h12, hg_eq _ h1, hg_eq _ h2]
    have hpx := spec.hpullXor y1 h1 y2 h2
    have heq : (⟨pull (y1 ^^^ y2) rows off, spec.hpull16 _ h12⟩ : Fin 16) =
               xor16 (xor16 offF ⟨pull y1 rows off, spec.hpull16 y1 h1⟩)
                     ⟨pull y2 rows off, spec.hpull16 y2 h2⟩ := by
      apply Fin.ext; simp only [xor16_val]; exact hpx
    rw [heq]
    exact hfΔ2 _ _ (hpullA y1 h1) (hpullA y2 h2)
  have hgΔ3 : ∀ y1 y2 y3, y1 < 2 ^ k → y2 < 2 ^ k → y3 < 2 ^ k →
      (g (y1 ^^^ y2 ^^^ y3) + g y1 + g y2 + g y3) % 4 =
      (g (y1 ^^^ y2) + g (y1 ^^^ y3) + g (y2 ^^^ y3)) % 4 := by
    intro y1 y2 y3 h1 h2 h3
    have h12 : y1 ^^^ y2 < 2 ^ k := Nat.xor_lt_two_pow h1 h2
    have h13 : y1 ^^^ y3 < 2 ^ k := Nat.xor_lt_two_pow h1 h3
    have h23 : y2 ^^^ y3 < 2 ^ k := Nat.xor_lt_two_pow h2 h3
    have h123 : y1 ^^^ y2 ^^^ y3 < 2 ^ k := Nat.xor_lt_two_pow h12 h3
    rw [hg_eq _ h123, hg_eq _ h1, hg_eq _ h2, hg_eq _ h3,
        hg_eq _ h12, hg_eq _ h13, hg_eq _ h23]
    let p1 : Fin 16 := ⟨pull y1 rows off, spec.hpull16 y1 h1⟩
    let p2 : Fin 16 := ⟨pull y2 rows off, spec.hpull16 y2 h2⟩
    let p3 : Fin 16 := ⟨pull y3 rows off, spec.hpull16 y3 h3⟩
    have e12 : (⟨pull (y1 ^^^ y2) rows off, spec.hpull16 _ h12⟩ : Fin 16) = xor16 (xor16 offF p1) p2 :=
      Fin.ext (by simp only [xor16_val]; exact spec.hpullXor y1 h1 y2 h2)
    have e13 : (⟨pull (y1 ^^^ y3) rows off, spec.hpull16 _ h13⟩ : Fin 16) = xor16 (xor16 offF p1) p3 :=
      Fin.ext (by simp only [xor16_val]; exact spec.hpullXor y1 h1 y3 h3)
    have e23 : (⟨pull (y2 ^^^ y3) rows off, spec.hpull16 _ h23⟩ : Fin 16) = xor16 (xor16 offF p2) p3 :=
      Fin.ext (by simp only [xor16_val]; exact spec.hpullXor y2 h2 y3 h3)
    have e123 : (⟨pull (y1 ^^^ y2 ^^^ y3) rows off, spec.hpull16 _ h123⟩ : Fin 16) = xor16 (xor16 p1 p2) p3 := by
      apply Fin.ext; simp only [xor16_val]
      rw [spec.hpullXor (y1 ^^^ y2) h12 y3 h3, spec.hpullXor y1 h1 y2 h2]
      apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]
      cases off.testBit t <;> cases p1.val.testBit t <;> cases p2.val.testBit t <;> cases p3.val.testBit t <;> rfl
    rw [e12, e13, e23, e123]
    exact hfΔ3 p1 p2 p3 (hpullA y1 h1) (hpullA y2 h2) (hpullA y3 h3)
  -- Linear coefficients `L j` (`< 4`) and quadratic coefficients `Q j m` (`< 2`):
  let L : Nat → Nat := fun j => if j < k then g (2 ^ j) else 0
  let Q : Nat → Nat → Nat := fun j m =>
    if m < j ∧ j < k then ((g (2 ^ j ^^^ 2 ^ m) + 4 - (L j + L m) % 4) % 4) / 2 else 0
  have hL_lt : ∀ j, L j < 4 := by
    intro j; dsimp only [L]
    cases Nat.decLt j k with
    | isTrue hj => simp only [hj, ite_true]; exact hg_lt _
    | isFalse hj => simp only [hj, ite_false]; decide
  have hQ_lt : ∀ j m, Q j m < 2 := by
    intro j m; dsimp only [Q]
    cases Nat.decLt m j with
    | isFalse h => simp only [h, false_and, ite_false]; decide
    | isTrue h1 =>
      cases Nat.decLt j k with
      | isFalse h => simp only [h, and_false, ite_false]; decide
      | isTrue h2 => simp only [h1, h2, and_self, ite_true]; omega
  -- Exact closed-form polynomial `P y` for all `y < 2^k`:
  let P : Nat → Nat := fun y =>
    ((if y.testBit 0 then L 0 else 0) + (if y.testBit 1 then L 1 else 0) +
     (if y.testBit 2 then L 2 else 0) + (if y.testBit 3 then L 3 else 0) +
     2 * ((if y.testBit 1 && y.testBit 0 then Q 1 0 else 0) +
          (if y.testBit 2 && y.testBit 0 then Q 2 0 else 0) +
          (if y.testBit 2 && y.testBit 1 then Q 2 1 else 0) +
          (if y.testBit 3 && y.testBit 0 then Q 3 0 else 0) +
          (if y.testBit 3 && y.testBit 1 then Q 3 1 else 0) +
          (if y.testBit 3 && y.testBit 2 then Q 3 2 else 0))) % 4
  have hpair : ∀ j m, m < j → j < k → g (2 ^ j ^^^ 2 ^ m) = (L j + L m + 2 * Q j m) % 4 := by
    intro j m hmj hjk
    have hj_lt : 2 ^ j < 2 ^ k := pow2_lt_pow2 hjk
    have hm_lt : 2 ^ m < 2 ^ k := pow2_lt_pow2 (by omega)
    have h2 := hgΔ2 (2 ^ j) (2 ^ m) hj_lt hm_lt
    have hLj : L j = g (2 ^ j) := by dsimp only [L]; simp only [hjk, ite_true]
    have hLm : L m = g (2 ^ m) := by
      dsimp only [L]
      have hmk : m < k := by omega
      simp only [hmk, ite_true]
    have hQjm : Q j m = ((g (2 ^ j ^^^ 2 ^ m) + 4 - (L j + L m) % 4) % 4) / 2 := by
      dsimp only [Q]; simp only [hmj, hjk, and_self, ite_true]
    have hg1 := hg_lt (2 ^ j ^^^ 2 ^ m); have hg2 := hg_lt (2 ^ j); have hg3 := hg_lt (2 ^ m)
    rw [hQjm, hLj, hLm]
    exact pair_quad_mod4 ⟨g (2 ^ j), hg2⟩ ⟨g (2 ^ m), hg3⟩ ⟨g (2 ^ j ^^^ 2 ^ m), hg1⟩ h2
  have hP_eq : ∀ y, y < 2 ^ k → g y = P y := by
    have hL0 : 0 < k → L 0 = g 1 := fun h => by dsimp only [L]; simp only [h, ite_true]
    have hL1 : 1 < k → L 1 = g 2 := fun h => by dsimp only [L]; simp only [h, ite_true]
    have hL2 : 2 < k → L 2 = g 4 := fun h => by dsimp only [L]; simp only [h, ite_true]
    have hL3 : 3 < k → L 3 = g 8 := fun h => by dsimp only [L]; simp only [h, ite_true]
    -- Even cleaner: prove `hP_eq` directly by cases on `y = 0..15` using `hk4 : k ≤ 4`!
    intro y hy
    have hy16 : y < 16 := Nat.lt_of_lt_of_le hy (pow2_le_pow2 spec.hk4)
    have hpow_k : ∀ d, 2 ^ d ≤ y → d < k := by
      intro d hd
      cases Nat.decLt d k with
      | isTrue h => exact h
      | isFalse hge =>
        have h1 : 2 ^ k ≤ 2 ^ d := pow2_le_pow2 (by omega)
        exact False.elim (by omega)
    match y with
    | 0 => rw [hg0]; dsimp only [P]; rfl
    | 1 =>
      have hk0 := hpow_k 0 (by decide)
      dsimp only [P]; simp only [show (1 : Nat).testBit 0 = true from rfl,
        show (1 : Nat).testBit 1 = false from rfl, show (1 : Nat).testBit 2 = false from rfl,
        show (1 : Nat).testBit 3 = false from rfl, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ite_true, ite_false, hL0 hk0]
      have := hg_lt 1; omega
    | 2 =>
      have hk1 := hpow_k 1 (by decide)
      dsimp only [P]; simp only [show (2 : Nat).testBit 0 = false from rfl,
        show (2 : Nat).testBit 1 = true from rfl, show (2 : Nat).testBit 2 = false from rfl,
        show (2 : Nat).testBit 3 = false from rfl, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ite_true, ite_false, hL1 hk1]
      have := hg_lt 2; omega
    | 4 =>
      have hk2 := hpow_k 2 (by decide)
      dsimp only [P]; simp only [show (4 : Nat).testBit 0 = false from rfl,
        show (4 : Nat).testBit 1 = false from rfl, show (4 : Nat).testBit 2 = true from rfl,
        show (4 : Nat).testBit 3 = false from rfl, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ite_true, ite_false, hL2 hk2]
      have := hg_lt 4; omega
    | 8 =>
      have hk3 := hpow_k 3 (by decide)
      dsimp only [P]; simp only [show (8 : Nat).testBit 0 = false from rfl,
        show (8 : Nat).testBit 1 = false from rfl, show (8 : Nat).testBit 2 = false from rfl,
        show (8 : Nat).testBit 3 = true from rfl, Bool.and_false,
        Bool.false_eq_true, ite_true, ite_false, hL3 hk3]
      have := hg_lt 8; omega
    | 3 =>
      have hk1 := hpow_k 1 (by decide)
      have hp := hpair 1 0 (by decide) hk1
      dsimp only [P]; simp only [show (3 : Nat).testBit 0 = true from rfl,
        show (3 : Nat).testBit 1 = true from rfl, show (3 : Nat).testBit 2 = false from rfl,
        show (3 : Nat).testBit 3 = false from rfl, Bool.true_and, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ite_true, ite_false]
      change g (2^1 ^^^ 2^0) = _; rw [hp]; omega
    | 5 =>
      have hk2 := hpow_k 2 (by decide)
      have hp := hpair 2 0 (by decide) hk2
      dsimp only [P]; simp only [show (5 : Nat).testBit 0 = true from rfl,
        show (5 : Nat).testBit 1 = false from rfl, show (5 : Nat).testBit 2 = true from rfl,
        show (5 : Nat).testBit 3 = false from rfl, Bool.true_and, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ite_true, ite_false]
      change g (2^2 ^^^ 2^0) = _; rw [hp]; omega
    | 6 =>
      have hk2 := hpow_k 2 (by decide)
      have hp := hpair 2 1 (by decide) hk2
      dsimp only [P]; simp only [show (6 : Nat).testBit 0 = false from rfl,
        show (6 : Nat).testBit 1 = true from rfl, show (6 : Nat).testBit 2 = true from rfl,
        show (6 : Nat).testBit 3 = false from rfl, Bool.true_and, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ite_true, ite_false]
      change g (2^2 ^^^ 2^1) = _; rw [hp]; omega
    | 9 =>
      have hk3 := hpow_k 3 (by decide)
      have hp := hpair 3 0 (by decide) hk3
      dsimp only [P]; simp only [show (9 : Nat).testBit 0 = true from rfl,
        show (9 : Nat).testBit 1 = false from rfl, show (9 : Nat).testBit 2 = false from rfl,
        show (9 : Nat).testBit 3 = true from rfl, Bool.true_and, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ite_true, ite_false]
      change g (2^3 ^^^ 2^0) = _; rw [hp]; omega
    | 10 =>
      have hk3 := hpow_k 3 (by decide)
      have hp := hpair 3 1 (by decide) hk3
      dsimp only [P]; simp only [show (10 : Nat).testBit 0 = false from rfl,
        show (10 : Nat).testBit 1 = true from rfl, show (10 : Nat).testBit 2 = false from rfl,
        show (10 : Nat).testBit 3 = true from rfl, Bool.true_and, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ite_true, ite_false]
      change g (2^3 ^^^ 2^1) = _; rw [hp]; omega
    | 12 =>
      have hk3 := hpow_k 3 (by decide)
      have hp := hpair 3 2 (by decide) hk3
      dsimp only [P]; simp only [show (12 : Nat).testBit 0 = false from rfl,
        show (12 : Nat).testBit 1 = false from rfl, show (12 : Nat).testBit 2 = true from rfl,
        show (12 : Nat).testBit 3 = true from rfl, Bool.true_and, Bool.and_false,
        Bool.false_eq_true, ite_true, ite_false]
      change g (2^3 ^^^ 2^2) = _; rw [hp]; omega
    | 7 =>
      have hk2 := hpow_k 2 (by decide)
      have h3 := hgΔ3 1 2 4 (by omega) (by omega) (by omega)
      have h10 := hpair 1 0 (by decide) (by omega)
      have h20 := hpair 2 0 (by decide) hk2
      have h21 := hpair 2 1 (by decide) hk2
      have e1 := hL0 (by omega); have e2 := hL1 (by omega); have e4 := hL2 hk2
      change (g 7 + g 1 + g 2 + g 4) % 4 = (g 3 + g 5 + g 6) % 4 at h3
      change g 3 = _ at h10; change g 5 = _ at h20; change g 6 = _ at h21
      rw [← e1, ← e2, ← e4, h10, h20, h21] at h3
      have hres := solve_wt3 (g 7) (L 0) (L 1) (L 2) (Q 1 0) (Q 2 0) (Q 2 1) (hg_lt 7) h3
      dsimp only [P]; simp only [show (7 : Nat).testBit 0 = true from rfl,
        show (7 : Nat).testBit 1 = true from rfl, show (7 : Nat).testBit 2 = true from rfl,
        show (7 : Nat).testBit 3 = false from rfl, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, ite_true, ite_false, Nat.add_zero]
      exact hres
    | 11 =>
      have hk3 := hpow_k 3 (by decide)
      have h3 := hgΔ3 1 2 8 (by omega) (by omega) (by omega)
      have h10 := hpair 1 0 (by decide) (by omega)
      have h30 := hpair 3 0 (by decide) hk3
      have h31 := hpair 3 1 (by decide) hk3
      have e1 := hL0 (by omega); have e2 := hL1 (by omega); have e8 := hL3 hk3
      change (g 11 + g 1 + g 2 + g 8) % 4 = (g 3 + g 9 + g 10) % 4 at h3
      change g 3 = _ at h10; change g 9 = _ at h30; change g 10 = _ at h31
      rw [← e1, ← e2, ← e8, h10, h30, h31] at h3
      have hres := solve_wt3 (g 11) (L 0) (L 1) (L 3) (Q 1 0) (Q 3 0) (Q 3 1) (hg_lt 11) h3
      dsimp only [P]; simp only [show (11 : Nat).testBit 0 = true from rfl,
        show (11 : Nat).testBit 1 = true from rfl, show (11 : Nat).testBit 2 = false from rfl,
        show (11 : Nat).testBit 3 = true from rfl, Bool.true_and, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ite_true, ite_false, Nat.add_zero]
      exact hres
    | 13 =>
      have hk3 := hpow_k 3 (by decide)
      have h3 := hgΔ3 1 4 8 (by omega) (by omega) (by omega)
      have h20 := hpair 2 0 (by decide) (by omega)
      have h30 := hpair 3 0 (by decide) hk3
      have h32 := hpair 3 2 (by decide) hk3
      have e1 := hL0 (by omega); have e4 := hL2 (by omega); have e8 := hL3 hk3
      change (g 13 + g 1 + g 4 + g 8) % 4 = (g 5 + g 9 + g 12) % 4 at h3
      change g 5 = _ at h20; change g 9 = _ at h30; change g 12 = _ at h32
      rw [← e1, ← e4, ← e8, h20, h30, h32] at h3
      have hres := solve_wt3 (g 13) (L 0) (L 2) (L 3) (Q 2 0) (Q 3 0) (Q 3 2) (hg_lt 13) h3
      dsimp only [P]; simp only [show (13 : Nat).testBit 0 = true from rfl,
        show (13 : Nat).testBit 1 = false from rfl, show (13 : Nat).testBit 2 = true from rfl,
        show (13 : Nat).testBit 3 = true from rfl, Bool.true_and, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ite_true, ite_false, Nat.add_zero, Nat.zero_add]
      exact hres
    | 14 =>
      have hk3 := hpow_k 3 (by decide)
      have h3 := hgΔ3 2 4 8 (by omega) (by omega) (by omega)
      have h21 := hpair 2 1 (by decide) (by omega)
      have h31 := hpair 3 1 (by decide) hk3
      have h32 := hpair 3 2 (by decide) hk3
      have e2 := hL1 (by omega); have e4 := hL2 (by omega); have e8 := hL3 hk3
      change (g 14 + g 2 + g 4 + g 8) % 4 = (g 6 + g 10 + g 12) % 4 at h3
      change g 6 = _ at h21; change g 10 = _ at h31; change g 12 = _ at h32
      rw [← e2, ← e4, ← e8, h21, h31, h32] at h3
      have hres := solve_wt3 (g 14) (L 1) (L 2) (L 3) (Q 2 1) (Q 3 1) (Q 3 2) (hg_lt 14) h3
      dsimp only [P]; simp only [show (14 : Nat).testBit 0 = false from rfl,
        show (14 : Nat).testBit 1 = true from rfl, show (14 : Nat).testBit 2 = true from rfl,
        show (14 : Nat).testBit 3 = true from rfl, Bool.true_and, Bool.and_false,
        Bool.false_eq_true, ite_true, ite_false, Nat.add_zero, Nat.zero_add]
      exact hres
    | 15 =>
      have hk3 := hpow_k 3 (by decide)
      have h3a := hgΔ3 1 4 8 (by omega) (by omega) (by omega)
      have h3b := hgΔ3 2 4 8 (by omega) (by omega) (by omega)
      have h3c := hgΔ3 1 2 12 (by omega) (by omega) (by omega)
      have h10 := hpair 1 0 (by decide) (by omega)
      have h20 := hpair 2 0 (by decide) (by omega)
      have h21 := hpair 2 1 (by decide) (by omega)
      have h30 := hpair 3 0 (by decide) hk3
      have h31 := hpair 3 1 (by decide) hk3
      have h32 := hpair 3 2 (by decide) hk3
      have e1 := hL0 (by omega); have e2 := hL1 (by omega)
      have e4 := hL2 (by omega); have e8 := hL3 hk3
      change (g 13 + g 1 + g 4 + g 8) % 4 = (g 5 + g 9 + g 12) % 4 at h3a
      change (g 14 + g 2 + g 4 + g 8) % 4 = (g 6 + g 10 + g 12) % 4 at h3b
      change (g 15 + g 1 + g 2 + g 12) % 4 = (g 3 + g 13 + g 14) % 4 at h3c
      change g 3 = _ at h10; change g 5 = _ at h20; change g 6 = _ at h21
      change g 9 = _ at h30; change g 10 = _ at h31; change g 12 = _ at h32
      rw [← e1, ← e4, ← e8, h20, h30, h32] at h3a
      have h13 := solve_wt3 (g 13) (L 0) (L 2) (L 3) (Q 2 0) (Q 3 0) (Q 3 2) (hg_lt 13) h3a
      rw [← e2, ← e4, ← e8, h21, h31, h32] at h3b
      have h14 := solve_wt3 (g 14) (L 1) (L 2) (L 3) (Q 2 1) (Q 3 1) (Q 3 2) (hg_lt 14) h3b
      rw [← e1, ← e2, h10, h32] at h3c
      have hres := solve_wt4 (g 15) (L 0) (L 1) (L 2) (L 3) (Q 1 0) (Q 2 0) (Q 2 1) (Q 3 0) (Q 3 1) (Q 3 2) (g 13) (g 14) (hg_lt 15) (hg_lt 13) (hg_lt 14) h13 h14 h3c
      dsimp only [P]; simp only [show (15 : Nat).testBit 0 = true from rfl,
        show (15 : Nat).testBit 1 = true from rfl, show (15 : Nat).testBit 2 = true from rfl,
        show (15 : Nat).testBit 3 = true from rfl, Bool.true_and, ite_true]
      exact hres
    | _ + 16 => exact False.elim (by omega)
  -- Package `cs` and `bs` and prove `maskDot` matches `P y`:
  let cs : List Nat := (List.range k).map L
  let bs : List Nat := (List.range k).flatMap fun j => (List.range j).map fun m => Q j m
  have hcs_len : cs.length = k := by dsimp only [cs]; rw [List.length_map, List.length_range]
  have hcs_lt : ∀ c ∈ cs, c < 4 := by
    intro c hc; rcases List.mem_map.mp hc with ⟨j, _, rfl⟩; exact hL_lt j
  have hbs_len : bs.length = (chartQuadMasks rows off).length := by
    dsimp only [bs, chartQuadMasks]
    have hflat : ∀ (l : List Nat) (f1 f2 : Nat → Nat → Nat),
        (l.flatMap fun a => (List.range a).map (f1 a)).length =
        (l.flatMap fun a => (List.range a).map (f2 a)).length := by
      intro l f1 f2; induction l with
      | nil => rfl
      | cons a as ih => simp only [List.flatMap_cons, List.length_append, List.length_map, ih]
    exact hflat (List.range k) _ _
  have hbs_lt : ∀ b ∈ bs, b < 2 := by
    intro b hb
    rcases List.mem_flatMap.mp hb with ⟨j, _, hbm⟩
    rcases List.mem_map.mp hbm with ⟨m, _, rfl⟩
    exact hQ_lt j m
  refine ⟨cs, bs, hcs_len, hcs_lt, hbs_len, hbs_lt, ?_⟩
  intro x hx
  -- Find `y < 2^k` with `pull y rows off = x.val`:
  rw [hAsup, spec.hsupIff, List.any_eq_true] at hx
  rcases hx with ⟨y, hyr, hpeq⟩
  have hy : y < 2 ^ k := List.mem_range.mp hyr
  have hpx : pull y rows off = x.val := Nat.eq_of_beq_eq_true hpeq
  have hfx : ((θ x).val + 4 - (θ offF).val) % 4 = g y := by
    rw [hg_eq y hy]
    have : (⟨pull y rows off, spec.hpull16 y hy⟩ : Fin 16) = x := Fin.ext hpx
    rw [this]
  rw [hfx, hP_eq y hy, ← hpx]
  -- Match `P y` with `(maskDot lin cs (pull y rows off) + 2 * maskDot quad bs (pull y rows off)) % 4`
  -- by cases on `k ∈ {0, 1, 2, 3, 4}`!
  have hlin_at : ∀ j (hj : j < k),
      nib ((chartLinMasks rows off)[j]!) (pull y rows off) = if y.testBit j then 1 else 0 :=
    fun j hj => linMask_nib_at_pull spec hj hy
  have hquad_at : ∀ j (hj : j < k) m (hm : m < j),
      nib ((chartQuadMasks rows off)[j * (j - 1) / 2 + m]!) (pull y rows off) =
      if y.testBit j && y.testBit m then 1 else 0 :=
    fun j hj m hm => quadMask_nib_at_pull spec hj hm hy
  have hbit_zero : ∀ j, k ≤ j → y.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (pow2_le_pow2 hj))
  -- Helper: relate `maskDot` to explicit index sums for lengths 0..6:
  have hdot_lin : maskDot (chartLinMasks rows off) cs (pull y rows off) =
      (if y.testBit 0 then L 0 else 0) + (if y.testBit 1 then L 1 else 0) +
      (if y.testBit 2 then L 2 else 0) + (if y.testBit 3 then L 3 else 0) := by
    have hlen_l : (chartLinMasks rows off).length = k := by
      dsimp only [chartLinMasks]; rw [List.length_map, List.length_range]
    have hmb : ∀ (b : Bool) (v : Nat), v * (if b then 1 else 0) = if b then v else 0 := fun b v => by
      cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, Nat.mul_one, Nat.mul_zero]
    have hl_eq : ∀ (K : Nat) (ms : List Nat), K ≤ 4 → ms.length = K →
        (∀ j, K ≤ j → y.testBit j = false) →
        (∀ j (hj : j < K), nib (ms[j]!) (pull y rows off) = if y.testBit j then 1 else 0) →
        maskDot ms ((List.range K).map L) (pull y rows off) =
        (if y.testBit 0 then L 0 else 0) + (if y.testBit 1 then L 1 else 0) +
        (if y.testBit 2 then L 2 else 0) + (if y.testBit 3 then L 3 else 0) := by
      intro K ms hK hml hbz hmn
      match K, ms with
      | 0, [] =>
        simp only [hbz 0 (by decide), hbz 1 (by decide), hbz 2 (by decide),
          hbz 3 (by decide), Bool.false_eq_true, ite_false]; rfl
      | 1, [m0] =>
        have n0 : nib m0 (pull y rows off) = if y.testBit 0 then 1 else 0 := hmn 0 (by decide)
        change L 0 * nib m0 (pull y rows off) + 0 = _
        rw [n0, hmb, hbz 1 (by decide), hbz 2 (by decide), hbz 3 (by decide)]
        simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      | 2, [m0, m1] =>
        have n0 : nib m0 (pull y rows off) = if y.testBit 0 then 1 else 0 := hmn 0 (by decide)
        have n1 : nib m1 (pull y rows off) = if y.testBit 1 then 1 else 0 := hmn 1 (by decide)
        change L 0 * nib m0 (pull y rows off) + (L 1 * nib m1 (pull y rows off) + 0) = _
        rw [n0, n1, hmb, hmb, hbz 2 (by decide), hbz 3 (by decide)]
        simp only [Bool.false_eq_true, ite_false]; omega
      | 3, [m0, m1, m2] =>
        have n0 : nib m0 (pull y rows off) = if y.testBit 0 then 1 else 0 := hmn 0 (by decide)
        have n1 : nib m1 (pull y rows off) = if y.testBit 1 then 1 else 0 := hmn 1 (by decide)
        have n2 : nib m2 (pull y rows off) = if y.testBit 2 then 1 else 0 := hmn 2 (by decide)
        change L 0 * nib m0 (pull y rows off) + (L 1 * nib m1 (pull y rows off) + (L 2 * nib m2 (pull y rows off) + 0)) = _
        rw [n0, n1, n2, hmb, hmb, hmb, hbz 3 (by decide)]
        simp only [Bool.false_eq_true, ite_false]; omega
      | 4, [m0, m1, m2, m3] =>
        have n0 : nib m0 (pull y rows off) = if y.testBit 0 then 1 else 0 := hmn 0 (by decide)
        have n1 : nib m1 (pull y rows off) = if y.testBit 1 then 1 else 0 := hmn 1 (by decide)
        have n2 : nib m2 (pull y rows off) = if y.testBit 2 then 1 else 0 := hmn 2 (by decide)
        have n3 : nib m3 (pull y rows off) = if y.testBit 3 then 1 else 0 := hmn 3 (by decide)
        change L 0 * nib m0 (pull y rows off) + (L 1 * nib m1 (pull y rows off) + (L 2 * nib m2 (pull y rows off) + (L 3 * nib m3 (pull y rows off) + 0))) = _
        rw [n0, n1, n2, n3, hmb, hmb, hmb, hmb]; omega
      | 0, _ :: _ | 1, [] | 1, _ :: _ :: _ | 2, [] | 2, [_] | 2, _ :: _ :: _ :: _
      | 3, [] | 3, [_] | 3, [_, _] | 3, _ :: _ :: _ :: _ :: _
      | 4, [] | 4, [_] | 4, [_, _] | 4, [_, _, _] | 4, _ :: _ :: _ :: _ :: _ :: _ => simp only [List.length] at hml; omega
      | _ + 5, _ => omega
    exact hl_eq k (chartLinMasks rows off) spec.hk4 hlen_l hbit_zero hlin_at
  have hdot_quad : maskDot (chartQuadMasks rows off) bs (pull y rows off) =
      (if y.testBit 1 && y.testBit 0 then Q 1 0 else 0) +
      (if y.testBit 2 && y.testBit 0 then Q 2 0 else 0) +
      (if y.testBit 2 && y.testBit 1 then Q 2 1 else 0) +
      (if y.testBit 3 && y.testBit 0 then Q 3 0 else 0) +
      (if y.testBit 3 && y.testBit 1 then Q 3 1 else 0) +
      (if y.testBit 3 && y.testBit 2 then Q 3 2 else 0) := by
    have hmb : ∀ (b : Bool) (v : Nat), v * (if b then 1 else 0) = if b then v else 0 := fun b v => by
      cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, Nat.mul_one, Nat.mul_zero]
    have hq_eq : ∀ (K : Nat) (qs : List Nat), K ≤ 4 → qs.length = K * (K - 1) / 2 →
        (∀ j, K ≤ j → y.testBit j = false) →
        (∀ j (hj : j < K) m (hm : m < j),
          nib (qs[j * (j - 1) / 2 + m]!) (pull y rows off) =
          if y.testBit j && y.testBit m then 1 else 0) →
        maskDot qs ((List.range K).flatMap fun j => (List.range j).map fun m => Q j m) (pull y rows off) =
        (if y.testBit 1 && y.testBit 0 then Q 1 0 else 0) +
        (if y.testBit 2 && y.testBit 0 then Q 2 0 else 0) +
        (if y.testBit 2 && y.testBit 1 then Q 2 1 else 0) +
        (if y.testBit 3 && y.testBit 0 then Q 3 0 else 0) +
        (if y.testBit 3 && y.testBit 1 then Q 3 1 else 0) +
        (if y.testBit 3 && y.testBit 2 then Q 3 2 else 0) := by
      intro K qs hK hql hbz hqn
      match K, qs with
      | 0, [] =>
        simp only [hbz 1 (by decide), hbz 2 (by decide), hbz 3 (by decide),
          Bool.false_and, Bool.false_eq_true, ite_false]; rfl
      | 1, [] =>
        simp only [hbz 1 (by decide), hbz 2 (by decide), hbz 3 (by decide),
          Bool.false_and, Bool.false_eq_true, ite_false]; rfl
      | 2, [q0] =>
        have n0 : nib q0 (pull y rows off) = if y.testBit 1 && y.testBit 0 then 1 else 0 := hqn 1 (by decide) 0 (by decide)
        change Q 1 0 * nib q0 (pull y rows off) + 0 = _
        rw [n0, hmb, hbz 2 (by decide), hbz 3 (by decide)]
        simp only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero]
      | 3, [q0, q1, q2] =>
        have n0 : nib q0 (pull y rows off) = if y.testBit 1 && y.testBit 0 then 1 else 0 := hqn 1 (by decide) 0 (by decide)
        have n1 : nib q1 (pull y rows off) = if y.testBit 2 && y.testBit 0 then 1 else 0 := hqn 2 (by decide) 0 (by decide)
        have n2 : nib q2 (pull y rows off) = if y.testBit 2 && y.testBit 1 then 1 else 0 := hqn 2 (by decide) 1 (by decide)
        change Q 1 0 * nib q0 (pull y rows off) + (Q 2 0 * nib q1 (pull y rows off) + (Q 2 1 * nib q2 (pull y rows off) + 0)) = _
        rw [n0, n1, n2, hmb, hmb, hmb, hbz 3 (by decide)]
        simp only [Bool.false_and, Bool.false_eq_true, ite_false]; omega
      | 4, [q0, q1, q2, q3, q4, q5] =>
        have n0 : nib q0 (pull y rows off) = if y.testBit 1 && y.testBit 0 then 1 else 0 := hqn 1 (by decide) 0 (by decide)
        have n1 : nib q1 (pull y rows off) = if y.testBit 2 && y.testBit 0 then 1 else 0 := hqn 2 (by decide) 0 (by decide)
        have n2 : nib q2 (pull y rows off) = if y.testBit 2 && y.testBit 1 then 1 else 0 := hqn 2 (by decide) 1 (by decide)
        have n3 : nib q3 (pull y rows off) = if y.testBit 3 && y.testBit 0 then 1 else 0 := hqn 3 (by decide) 0 (by decide)
        have n4 : nib q4 (pull y rows off) = if y.testBit 3 && y.testBit 1 then 1 else 0 := hqn 3 (by decide) 1 (by decide)
        have n5 : nib q5 (pull y rows off) = if y.testBit 3 && y.testBit 2 then 1 else 0 := hqn 3 (by decide) 2 (by decide)
        change Q 1 0 * nib q0 (pull y rows off) + (Q 2 0 * nib q1 (pull y rows off) + (Q 2 1 * nib q2 (pull y rows off) +
               (Q 3 0 * nib q3 (pull y rows off) + (Q 3 1 * nib q4 (pull y rows off) + (Q 3 2 * nib q5 (pull y rows off) + 0))))) = _
        rw [n0, n1, n2, n3, n4, n5, hmb, hmb, hmb, hmb, hmb, hmb]; omega
      | 0, _ :: _ | 1, _ :: _ | 2, [] | 2, _ :: _ :: _
      | 3, [] | 3, [_] | 3, [_, _] | 3, _ :: _ :: _ :: _ :: _
      | 4, [] | 4, [_] | 4, [_, _] | 4, [_, _, _] | 4, [_, _, _, _] | 4, [_, _, _, _, _] | 4, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp only [List.length] at hql; omega
      | _ + 5, _ => omega
    have hqlen : (chartQuadMasks rows off).length = k * (k - 1) / 2 := by
      rw [← hbs_len]; dsimp only [bs]
      have h : ∀ l : List Nat,
          (l.flatMap fun a => (List.range a).map (fun m => Q a m)).length =
          (l.flatMap fun a => List.range a).length := by
        intro l; induction l with
        | nil => rfl
        | cons a as ih => simp only [List.flatMap_cons, List.length_append, List.length_map, ih]
      rw [h, quad_len_eq k spec.hk4]
    exact hq_eq k (chartQuadMasks rows off) spec.hk4 hqlen hbit_zero hquad_at
  rw [hdot_lin, hdot_quad]

-- ============================================================================
-- PART 3: BITMASK EVOLUTION THROUGH `enumerateL`, `enumerateQ`, `Rays.keys`
-- ============================================================================

private theorem nib_and_eq (a b x : Nat) : nib (a &&& b) x = (nib a x &&& nib b x) := by
  dsimp only [nib]
  apply Nat.eq_of_testBit_eq; intro k
  change (((a &&& b) >>> (4*x)) % 2^4).testBit k = (((a >>> (4*x)) % 2^4) &&& ((b >>> (4*x)) % 2^4)).testBit k
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and]
  cases decide (k < 4) <;> cases a.testBit (4*x + k) <;> cases b.testBit (4*x + k) <;> rfl

private theorem nib_xor_eq (a b x : Nat) : nib (a ^^^ b) x = (nib a x ^^^ nib b x) := by
  dsimp only [nib]
  apply Nat.eq_of_testBit_eq; intro k
  change (((a ^^^ b) >>> (4*x)) % 2^4).testBit k = (((a >>> (4*x)) % 2^4) ^^^ ((b >>> (4*x)) % 2^4)).testBit k
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_xor]
  cases decide (k < 4) <;> cases a.testBit (4*x + k) <;> cases b.testBit (4*x + k) <;> rfl

private theorem isMask16_and {a b : Nat} (ha : isMask16 a) (_hb : isMask16 b) : isMask16 (a &&& b) := by
  refine ⟨Nat.lt_of_le_of_lt Nat.and_le_left ha.1, fun x => ?_⟩
  rw [nib_and_eq]
  exact Nat.le_trans Nat.and_le_left (ha.2 x)

private theorem isMask16_xor {a b : Nat} (ha : isMask16 a) (hb : isMask16 b) : isMask16 (a ^^^ b) := by
  refine ⟨Nat.xor_lt_two_pow (n := 64) ha.1 hb.1, fun x => ?_⟩
  rw [nib_xor_eq]
  have h1 := ha.2 x; have h2 := hb.2 x
  have h01 : ∀ u v : Nat, u ≤ 1 → v ≤ 1 → (u ^^^ v) ≤ 1 := by
    intro u v hu hv
    match u, v with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => decide | _ + 2, _ | _, _ + 2 => omega
  exact h01 _ _ h1 h2

private theorem and_sub_xor {a b s : Nat} (ha : a &&& s = a) (hb : b &&& s = b) :
    (a ^^^ b) &&& s = (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro k
  have h1 := congrArg (fun n => n.testBit k) ha
  have h2 := congrArg (fun n => n.testBit k) hb
  rw [Nat.testBit_and] at h1 h2
  rw [Nat.testBit_and, Nat.testBit_xor]
  exact (by decide : ∀ x y z : Bool, (x && z) = x → (y && z) = y → ((x ^^ y) && z) = (x ^^ y)) _ _ _ h1 h2

private theorem and_sub_and {a b s : Nat} (hb : b &&& s = b) : (a &&& b) &&& s = (a &&& b) := by
  apply Nat.eq_of_testBit_eq; intro k
  have h2 := congrArg (fun n => n.testBit k) hb
  rw [Nat.testBit_and] at h2
  rw [Nat.testBit_and, Nat.testBit_and]
  exact (by decide : ∀ x y z : Bool, (y && z) = y → ((x && y) && z) = (x && y)) _ _ _ h2

def applyPhaseC (c lo hi m : Nat) : Nat × Nat :=
  match c with
  | 0 => (lo, hi)
  | 1 => phaseShift lo hi m
  | 2 => (lo, hi ^^^ m)
  | _ => let s := phaseShift lo hi m; (s.1, s.2 ^^^ m)

private theorem applyPhaseC_spec {sup lo hi m c : Nat}
    (hlo : isMask16 lo) (hhi : isMask16 hi) (hm : isMask16 m)
    (hloS : lo &&& sup = lo) (hhiS : hi &&& sup = hi) (hmS : m &&& sup = m) (hc : c < 4) :
    let res := applyPhaseC c lo hi m
    isMask16 res.1 ∧ isMask16 res.2 ∧ res.1 &&& sup = res.1 ∧ res.2 &&& sup = res.2 ∧
    ∀ x : Fin 16,
      (nib res.1 x.val + 2 * nib res.2 x.val) % 4 =
      (nib lo x.val + 2 * nib hi x.val + c * nib m x.val) % 4 := by
  have hc1 : ∀ l h mm : Nat, l ≤ 1 → h ≤ 1 → mm ≤ 1 →
      ((l ^^^ mm) + 2 * (h ^^^ (l &&& mm))) % 4 = (l + 2 * h + 1 * mm) % 4 := by
    intro l h mm hl hh hmm
    match l, h, mm with
    | 0, 0, 0 | 0, 0, 1 | 0, 1, 0 | 0, 1, 1 | 1, 0, 0 | 1, 0, 1 | 1, 1, 0 | 1, 1, 1 => decide
    | _ + 2, _, _ | _, _ + 2, _ | _, _, _ + 2 => omega
  have hc2 : ∀ l h mm : Nat, l ≤ 1 → h ≤ 1 → mm ≤ 1 →
      (l + 2 * (h ^^^ mm)) % 4 = (l + 2 * h + 2 * mm) % 4 := by
    intro l h mm hl hh hmm
    match l, h, mm with
    | 0, 0, 0 | 0, 0, 1 | 0, 1, 0 | 0, 1, 1 | 1, 0, 0 | 1, 0, 1 | 1, 1, 0 | 1, 1, 1 => decide
    | _ + 2, _, _ | _, _ + 2, _ | _, _, _ + 2 => omega
  have hc3 : ∀ l h mm : Nat, l ≤ 1 → h ≤ 1 → mm ≤ 1 →
      ((l ^^^ mm) + 2 * ((h ^^^ (l &&& mm)) ^^^ mm)) % 4 = (l + 2 * h + 3 * mm) % 4 := by
    intro l h mm hl hh hmm
    match l, h, mm with
    | 0, 0, 0 | 0, 0, 1 | 0, 1, 0 | 0, 1, 1 | 1, 0, 0 | 1, 0, 1 | 1, 1, 0 | 1, 1, 1 => decide
    | _ + 2, _, _ | _, _ + 2, _ | _, _, _ + 2 => omega
  match c with
  | 0 =>
    refine ⟨hlo, hhi, hloS, hhiS, fun x => ?_⟩
    change (nib lo x.val + 2 * nib hi x.val) % 4 = (nib lo x.val + 2 * nib hi x.val + 0 * nib m x.val) % 4
    omega
  | 1 =>
    refine ⟨isMask16_xor hlo hm, isMask16_xor hhi (isMask16_and hlo hm),
            and_sub_xor hloS hmS, and_sub_xor hhiS (and_sub_and hmS), fun x => ?_⟩
    change (nib (lo ^^^ m) x.val + 2 * nib (hi ^^^ (lo &&& m)) x.val) % 4 = _
    rw [nib_xor_eq, nib_xor_eq, nib_and_eq]
    exact hc1 _ _ _ (hlo.2 x) (hhi.2 x) (hm.2 x)
  | 2 =>
    refine ⟨hlo, isMask16_xor hhi hm, hloS, and_sub_xor hhiS hmS, fun x => ?_⟩
    change (nib lo x.val + 2 * nib (hi ^^^ m) x.val) % 4 = _
    rw [nib_xor_eq]
    exact hc2 _ _ _ (hlo.2 x) (hhi.2 x) (hm.2 x)
  | 3 =>
    refine ⟨isMask16_xor hlo hm, isMask16_xor (isMask16_xor hhi (isMask16_and hlo hm)) hm,
            and_sub_xor hloS hmS, and_sub_xor (and_sub_xor hhiS (and_sub_and hmS)) hmS, fun x => ?_⟩
    change (nib (lo ^^^ m) x.val + 2 * nib ((hi ^^^ (lo &&& m)) ^^^ m) x.val) % 4 = _
    rw [nib_xor_eq, nib_xor_eq, nib_xor_eq, nib_and_eq]
    exact hc3 _ _ _ (hlo.2 x) (hhi.2 x) (hm.2 x)
  | _ + 4 => exact False.elim (by omega)

def evalQ : Nat → List Nat → List Nat → Nat
  | hi, [], _ => hi
  | hi, _, [] => hi
  | hi, q :: qs, b :: bs => evalQ (if b == 1 then hi ^^^ q else hi) qs bs

def offQ : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | _ :: qs, b :: bs => b * 2 ^ qs.length + offQ qs bs

def evalL : Nat → Nat → List Nat → List Nat → Nat × Nat
  | lo, hi, [], _ => (lo, hi)
  | lo, hi, _, [] => (lo, hi)
  | lo, hi, m :: ms, c :: cs =>
    let p := applyPhaseC c lo hi m
    evalL p.1 p.2 ms cs

def offL (qlen : Nat) : List Nat → List Nat → Nat → Nat
  | [], _, oq => oq
  | _, [], oq => oq
  | _ :: ls, c :: cs, oq => c * (4 ^ ls.length * 2 ^ qlen) + offL qlen ls cs oq

private theorem enumerateQ_length (sup lo : Nat) (qs : List Nat) (hi : Nat) :
    (enumerateQ sup lo qs hi).length = 2 ^ qs.length := by
  induction qs generalizing hi with
  | nil => rfl
  | cons q qs ih =>
    dsimp only [enumerateQ, List.length]
    rw [List.length_append, ih, ih, Nat.pow_succ]; omega

private theorem enumerateL_length (sup : Nat) (qs ls : List Nat) (lo hi : Nat) :
    (enumerateL sup qs ls lo hi).length = 4 ^ ls.length * 2 ^ qs.length := by
  induction ls generalizing lo hi with
  | nil =>
    dsimp only [enumerateL, List.length]; rw [enumerateQ_length, Nat.pow_zero, Nat.one_mul]
  | cons m ms ih =>
    dsimp only [enumerateL, List.length]
    simp only [List.length_append, ih, Nat.pow_succ]; rw [Nat.mul_right_comm]; omega

private theorem offQ_lt (qs bs : List Nat) (hlen : bs.length = qs.length) (hb : ∀ b ∈ bs, b < 2) :
    offQ qs bs < 2 ^ qs.length := by
  induction qs generalizing bs with
  | nil =>
    cases bs with | nil => dsimp only [offQ, List.length]; decide | cons _ _ => simp only [List.length] at hlen; exact False.elim (by omega)
  | cons q qs ih =>
    cases bs with
    | nil => simp only [List.length] at hlen; exact False.elim (by omega)
    | cons b bs =>
      have hbl : bs.length = qs.length := by simp only [List.length] at hlen; omega
      have hb0 : b < 2 := hb b (List.mem_cons_self ..)
      have hbt := ih bs hbl (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      dsimp only [offQ, List.length]; rw [Nat.pow_succ]
      match b with | 0 => omega | 1 => omega | _ + 2 => omega

private theorem offQ_inj (qs bs1 bs2 : List Nat)
    (h1 : bs1.length = qs.length) (h2 : bs2.length = qs.length)
    (hb1 : ∀ b ∈ bs1, b < 2) (hb2 : ∀ b ∈ bs2, b < 2)
    (heq : offQ qs bs1 = offQ qs bs2) : bs1 = bs2 := by
  induction qs generalizing bs1 bs2 with
  | nil =>
    cases bs1 with
    | nil => cases bs2 with | nil => rfl | cons _ _ => simp only [List.length] at h2; omega
    | cons _ _ => simp only [List.length] at h1; omega
  | cons q qs ih =>
    cases bs1 with
    | nil => simp only [List.length] at h1; omega
    | cons b1 bs1 =>
      cases bs2 with
      | nil => simp only [List.length] at h2; omega
      | cons b2 bs2 =>
        have h1' : bs1.length = qs.length := by simp only [List.length] at h1; omega
        have h2' : bs2.length = qs.length := by simp only [List.length] at h2; omega
        have lt1 := offQ_lt qs bs1 h1' (fun x hx => hb1 x (List.mem_cons_of_mem _ hx))
        have lt2 := offQ_lt qs bs2 h2' (fun x hx => hb2 x (List.mem_cons_of_mem _ hx))
        have b1lt := hb1 b1 (List.mem_cons_self ..)
        have b2lt := hb2 b2 (List.mem_cons_self ..)
        dsimp only [offQ] at heq
        have hbeq : b1 = b2 := by
          cases Nat.decLt b1 b2 with
          | isTrue h => have : b1 + 1 ≤ b2 := h; have : (b1 + 1) * 2 ^ qs.length ≤ b2 * 2 ^ qs.length := Nat.mul_le_mul_right _ this; rw [Nat.add_mul, Nat.one_mul] at this; omega
          | isFalse h1ge =>
            cases Nat.decLt b2 b1 with
            | isTrue h => have : b2 + 1 ≤ b1 := h; have : (b2 + 1) * 2 ^ qs.length ≤ b1 * 2 ^ qs.length := Nat.mul_le_mul_right _ this; rw [Nat.add_mul, Nat.one_mul] at this; omega
            | isFalse h2ge => omega
        subst hbeq
        have htail : offQ qs bs1 = offQ qs bs2 := by omega
        rw [ih bs1 bs2 h1' h2' (fun x hx => hb1 x (List.mem_cons_of_mem _ hx))
              (fun x hx => hb2 x (List.mem_cons_of_mem _ hx)) htail]

private theorem offL_lt (qlen : Nat) (ls cs : List Nat) (oq : Nat)
    (hlen : cs.length = ls.length) (hc : ∀ c ∈ cs, c < 4) (hoq : oq < 2 ^ qlen) :
    offL qlen ls cs oq < 4 ^ ls.length * 2 ^ qlen := by
  induction ls generalizing cs with
  | nil =>
    cases cs with
    | nil => dsimp only [offL, List.length]; rw [Nat.pow_zero, Nat.one_mul]; exact hoq
    | cons _ _ => simp only [List.length] at hlen; exact False.elim (by omega)
  | cons m ms ih =>
    cases cs with
    | nil => simp only [List.length] at hlen; exact False.elim (by omega)
    | cons c cs =>
      have hcl : cs.length = ms.length := by simp only [List.length] at hlen; omega
      have hc0 : c < 4 := hc c (List.mem_cons_self ..)
      have hct := ih cs hcl (fun x hx => hc x (List.mem_cons_of_mem _ hx))
      dsimp only [offL, List.length]
      have hstep : (c + 1) * (4 ^ ms.length * 2 ^ qlen) ≤ 4 ^ (ms.length + 1) * 2 ^ qlen := by
        rw [Nat.pow_succ, Nat.mul_assoc]
        have : c + 1 ≤ 4 := by omega
        calc (c + 1) * (4 ^ ms.length * 2 ^ qlen)
            ≤ 4 * (4 ^ ms.length * 2 ^ qlen) := Nat.mul_le_mul_right _ this
          _ = 4 ^ ms.length * (4 * 2 ^ qlen) := by rw [← Nat.mul_assoc, Nat.mul_comm 4 (4 ^ ms.length), Nat.mul_assoc]
      rw [Nat.add_mul, Nat.one_mul] at hstep
      omega

private theorem offL_inj (qlen : Nat) (ls cs1 cs2 : List Nat) (oq1 oq2 : Nat)
    (h1 : cs1.length = ls.length) (h2 : cs2.length = ls.length)
    (hc1 : ∀ c ∈ cs1, c < 4) (hc2 : ∀ c ∈ cs2, c < 4)
    (hoq1 : oq1 < 2 ^ qlen) (hoq2 : oq2 < 2 ^ qlen)
    (heq : offL qlen ls cs1 oq1 = offL qlen ls cs2 oq2) : cs1 = cs2 ∧ oq1 = oq2 := by
  induction ls generalizing cs1 cs2 with
  | nil =>
    cases cs1 with
    | nil => cases cs2 with | nil => exact ⟨rfl, heq⟩ | cons _ _ => simp only [List.length] at h2; omega
    | cons _ _ => simp only [List.length] at h1; omega
  | cons m ms ih =>
    cases cs1 with
    | nil => simp only [List.length] at h1; omega
    | cons c1 cs1 =>
      cases cs2 with
      | nil => simp only [List.length] at h2; omega
      | cons c2 cs2 =>
        have h1' : cs1.length = ms.length := by simp only [List.length] at h1; omega
        have h2' : cs2.length = ms.length := by simp only [List.length] at h2; omega
        have lt1 := offL_lt qlen ms cs1 oq1 h1' (fun x hx => hc1 x (List.mem_cons_of_mem _ hx)) hoq1
        have lt2 := offL_lt qlen ms cs2 oq2 h2' (fun x hx => hc2 x (List.mem_cons_of_mem _ hx)) hoq2
        dsimp only [offL] at heq
        have hceq : c1 = c2 := by
          cases Nat.decLt c1 c2 with
          | isTrue h =>
            have hle : (c1 + 1) * (4 ^ ms.length * 2 ^ qlen) ≤ c2 * (4 ^ ms.length * 2 ^ qlen) :=
              Nat.mul_le_mul_right _ h
            rw [Nat.add_mul, Nat.one_mul] at hle; omega
          | isFalse h1ge =>
            cases Nat.decLt c2 c1 with
            | isTrue h =>
              have hle : (c2 + 1) * (4 ^ ms.length * 2 ^ qlen) ≤ c1 * (4 ^ ms.length * 2 ^ qlen) :=
                Nat.mul_le_mul_right _ h
              rw [Nat.add_mul, Nat.one_mul] at hle; omega
            | isFalse h2ge => omega
        subst hceq
        have htail : offL qlen ms cs1 oq1 = offL qlen ms cs2 oq2 := by omega
        obtain ⟨hcs, hoq⟩ := ih cs1 cs2 h1' h2'
          (fun x hx => hc1 x (List.mem_cons_of_mem _ hx))
          (fun x hx => hc2 x (List.mem_cons_of_mem _ hx)) htail
        exact ⟨congrArg (c1 :: ·) hcs, hoq⟩

private theorem getElem?_append_left' {α : Type} (l1 l2 : List α) (i : Nat) (hi : i < l1.length) :
    (l1 ++ l2)[i]? = l1[i]? := List.getElem?_append_left hi

private theorem getElem?_append_right' {α : Type} (l1 l2 : List α) (i : Nat) (hi : l1.length ≤ i) :
    (l1 ++ l2)[i]? = l2[i - l1.length]? := List.getElem?_append_right hi

private theorem enumerateQ_hit (sup lo hi : Nat) (qs bs : List Nat)
    (hlen : bs.length = qs.length) (hb : ∀ b ∈ bs, b < 2) :
    (enumerateQ sup lo qs hi)[offQ qs bs]? = some (quotientKey sup lo (evalQ hi qs bs)) := by
  induction qs generalizing hi bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp only [List.length] at hlen; exact False.elim (by omega)
  | cons q qs ih =>
    cases bs with
    | nil => simp only [List.length] at hlen; exact False.elim (by omega)
    | cons b bs =>
      have hbl : bs.length = qs.length := by simp only [List.length] at hlen; omega
      have hbt : ∀ x ∈ bs, x < 2 := fun x hx => hb x (List.mem_cons_of_mem _ hx)
      have hoq := offQ_lt qs bs hbl hbt
      have hb0 := hb b (List.mem_cons_self ..)
      dsimp only [enumerateQ, offQ, evalQ]
      match b with
      | 0 =>
        rw [Nat.zero_mul, Nat.zero_add, getElem?_append_left' _ _ _ (by rw [enumerateQ_length]; exact hoq)]
        exact ih hi bs hbl hbt
      | 1 =>
        rw [Nat.one_mul, getElem?_append_right' _ _ _ (by rw [enumerateQ_length]; omega)]
        rw [enumerateQ_length, Nat.add_sub_cancel_left]
        exact ih (hi ^^^ q) bs hbl hbt
      | _ + 2 => exact False.elim (by omega)

private theorem enumerateL_hit (sup : Nat) (qs ls : List Nat) (lo hi : Nat) (cs bs : List Nat)
    (hcl : cs.length = ls.length) (hbl : bs.length = qs.length)
    (hc : ∀ c ∈ cs, c < 4) (hb : ∀ b ∈ bs, b < 2) :
    let p := evalL lo hi ls cs
    (enumerateL sup qs ls lo hi)[offL qs.length ls cs (offQ qs bs)]? =
      some (quotientKey sup p.1 (evalQ p.2 qs bs)) := by
  have hoq := offQ_lt qs bs hbl hb
  induction ls generalizing lo hi cs with
  | nil =>
    cases cs with
    | nil =>
      dsimp only [enumerateL, evalL, offL]
      exact enumerateQ_hit sup lo hi qs bs hbl hb
    | cons _ _ => simp only [List.length] at hcl; omega
  | cons m ms ih =>
    cases cs with
    | nil => simp only [List.length] at hcl; omega
    | cons c cs =>
      have hcl' : cs.length = ms.length := by simp only [List.length] at hcl; omega
      have hct : ∀ x ∈ cs, x < 4 := fun x hx => hc x (List.mem_cons_of_mem _ hx)
      have hc0 := hc c (List.mem_cons_self ..)
      have htail := offL_lt qs.length ms cs (offQ qs bs) hcl' hct hoq
      let B := 4 ^ ms.length * 2 ^ qs.length
      dsimp only [enumerateL, evalL, offL]
      let s := phaseShift lo hi m
      let l0 := enumerateL sup qs ms lo hi
      let l1 := enumerateL sup qs ms s.1 s.2
      let l2 := enumerateL sup qs ms lo (hi ^^^ m)
      let l3 := enumerateL sup qs ms s.1 (s.2 ^^^ m)
      have hl0 : l0.length = B := enumerateL_length sup qs ms lo hi
      have hl1 : l1.length = B := enumerateL_length sup qs ms s.1 s.2
      have hl2 : l2.length = B := enumerateL_length sup qs ms lo (hi ^^^ m)
      match c with
      | 0 =>
        have hidx : 0 * B + offL qs.length ms cs (offQ qs bs) < B := by omega
        change (((l0 ++ l1) ++ l2) ++ l3)[0 * B + offL qs.length ms cs (offQ qs bs)]? = _
        rw [getElem?_append_left' _ l3 _ (by simp only [List.length_append, hl0, hl1, hl2]; omega)]
        rw [getElem?_append_left' _ l2 _ (by simp only [List.length_append, hl0, hl1]; omega)]
        rw [getElem?_append_left' l0 l1 _ (by rw [hl0]; exact hidx)]
        rw [Nat.zero_mul, Nat.zero_add]
        exact ih lo hi cs hcl' hct
      | 1 =>
        change (((l0 ++ l1) ++ l2) ++ l3)[1 * B + offL qs.length ms cs (offQ qs bs)]? = _
        rw [getElem?_append_left' _ l3 _ (by simp only [List.length_append, hl0, hl1, hl2]; omega)]
        rw [getElem?_append_left' _ l2 _ (by simp only [List.length_append, hl0, hl1]; omega)]
        rw [getElem?_append_right' l0 l1 _ (by rw [hl0]; omega)]
        rw [hl0, Nat.one_mul, Nat.add_sub_cancel_left]
        exact ih s.1 s.2 cs hcl' hct
      | 2 =>
        change (((l0 ++ l1) ++ l2) ++ l3)[2 * B + offL qs.length ms cs (offQ qs bs)]? = _
        rw [getElem?_append_left' _ l3 _ (by simp only [List.length_append, hl0, hl1, hl2]; omega)]
        rw [getElem?_append_right' (l0 ++ l1) l2 _ (by simp only [List.length_append, hl0, hl1]; omega)]
        have hsub : 2 * B + offL qs.length ms cs (offQ qs bs) - (l0 ++ l1).length =
                    offL qs.length ms cs (offQ qs bs) := by
          simp only [List.length_append, hl0, hl1]; omega
        rw [hsub]
        exact ih lo (hi ^^^ m) cs hcl' hct
      | 3 =>
        change (((l0 ++ l1) ++ l2) ++ l3)[3 * B + offL qs.length ms cs (offQ qs bs)]? = _
        rw [getElem?_append_right' ((l0 ++ l1) ++ l2) l3 _ (by simp only [List.length_append, hl0, hl1, hl2]; omega)]
        have hsub : 3 * B + offL qs.length ms cs (offQ qs bs) - ((l0 ++ l1) ++ l2).length =
                    offL qs.length ms cs (offQ qs bs) := by
          simp only [List.length_append, hl0, hl1, hl2]; omega
        rw [hsub]
        exact ih s.1 (s.2 ^^^ m) cs hcl' hct
      | _ + 4 => exact False.elim (by omega)

-- Exact phase invariant of `evalL` and `evalQ`:
private theorem evalQ_spec {sup lo hi : Nat} (qs bs : List Nat)
    (hlo : isMask16 lo) (hhi : isMask16 hi)
    (hloS : lo &&& sup = lo) (hhiS : hi &&& sup = hi)
    (hqs : ∀ q ∈ qs, isMask16 q ∧ q &&& sup = q)
    (hlen : bs.length = qs.length) (hb : ∀ b ∈ bs, b < 2) :
    let hi' := evalQ hi qs bs
    isMask16 hi' ∧ hi' &&& sup = hi' ∧
    ∀ x : Fin 16,
      (nib lo x.val + 2 * nib hi' x.val) % 4 =
      (nib lo x.val + 2 * nib hi x.val + 2 * maskDot qs bs x.val) % 4 := by
  induction qs generalizing hi bs with
  | nil =>
    cases bs with
    | nil => exact ⟨hhi, hhiS, fun _ => by dsimp only [evalQ, maskDot]; omega⟩
    | cons _ _ => simp only [List.length] at hlen; exact False.elim (by omega)
  | cons q qs ih =>
    cases bs with
    | nil => simp only [List.length] at hlen; exact False.elim (by omega)
    | cons b bs =>
      have hbl : bs.length = qs.length := by simp only [List.length] at hlen; omega
      have hbt := fun u hu => hb u (List.mem_cons_of_mem _ hu)
      have hqt := fun u hu => hqs u (List.mem_cons_of_mem _ hu)
      have ⟨hqm, hqS⟩ := hqs q (List.mem_cons_self ..)
      have hb0 := hb b (List.mem_cons_self ..)
      have hstep : isMask16 (if b == 1 then hi ^^^ q else hi) ∧
          (if b == 1 then hi ^^^ q else hi) &&& sup = (if b == 1 then hi ^^^ q else hi) ∧
          ∀ x : Fin 16,
            (nib lo x.val + 2 * nib (if b == 1 then hi ^^^ q else hi) x.val) % 4 =
            (nib lo x.val + 2 * nib hi x.val + 2 * (b * nib q x.val)) % 4 := by
        match b with
        | 0 => exact ⟨hhi, hhiS, fun _ => by simp only [show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true, ite_false]; omega⟩
        | 1 =>
          have h2 := applyPhaseC_spec (sup := sup) (lo := lo) (hi := hi) (m := q) (c := 2) hlo hhi hqm hloS hhiS hqS (by decide)
          refine ⟨h2.2.1, h2.2.2.2.1, fun x => ?_⟩
          have hx := h2.2.2.2.2 x
          simp only [show ((1 : Nat) == 1) = true from rfl, ite_true, applyPhaseC] at hx ⊢
          omega
        | _ + 2 => exact False.elim (by omega)
      obtain ⟨hhi1, hhi1S, hph1⟩ := hstep
      obtain ⟨hfin, hfinS, hph2⟩ := ih bs hhi1 hhi1S hqt hbl hbt
      refine ⟨hfin, hfinS, fun x => ?_⟩
      dsimp only [evalQ, maskDot]
      have a := hph2 x; have b' := hph1 x
      omega

private theorem evalL_spec {sup lo hi : Nat} (ls cs : List Nat)
    (hlo : isMask16 lo) (hhi : isMask16 hi)
    (hloS : lo &&& sup = lo) (hhiS : hi &&& sup = hi)
    (hls : ∀ m ∈ ls, isMask16 m ∧ m &&& sup = m)
    (hlen : cs.length = ls.length) (hc : ∀ c ∈ cs, c < 4) :
    let res := evalL lo hi ls cs
    isMask16 res.1 ∧ isMask16 res.2 ∧ res.1 &&& sup = res.1 ∧ res.2 &&& sup = res.2 ∧
    ∀ x : Fin 16,
      (nib res.1 x.val + 2 * nib res.2 x.val) % 4 =
      (nib lo x.val + 2 * nib hi x.val + maskDot ls cs x.val) % 4 := by
  induction ls generalizing lo hi cs with
  | nil =>
    cases cs with
    | nil => exact ⟨hlo, hhi, hloS, hhiS, fun _ => by dsimp only [evalL, maskDot]; omega⟩
    | cons _ _ => simp only [List.length] at hlen; exact False.elim (by omega)
  | cons m ms ih =>
    cases cs with
    | nil => simp only [List.length] at hlen; exact False.elim (by omega)
    | cons c cs =>
      have hcl : cs.length = ms.length := by simp only [List.length] at hlen; omega
      have hct := fun u hu => hc u (List.mem_cons_of_mem _ hu)
      have hmt := fun u hu => hls u (List.mem_cons_of_mem _ hu)
      have ⟨hmm, hmS⟩ := hls m (List.mem_cons_self ..)
      have hc0 := hc c (List.mem_cons_self ..)
      have h1 := applyPhaseC_spec hlo hhi hmm hloS hhiS hmS hc0
      obtain ⟨hl1, hh1, hl1S, hh1S, hph1⟩ := h1
      obtain ⟨hl2, hh2, hl2S, hh2S, hph2⟩ := ih cs hl1 hh1 hl1S hh1S hmt hcl hct
      refine ⟨hl2, hh2, hl2S, hh2S, fun x => ?_⟩
      dsimp only [evalL, maskDot]
      have a := hph2 x; have b' := hph1 x
      omega

-- Prefix lengths and injectivity of `flatMap` indexing into `Rays.keys`:
def chartPrefixLen (cs : List (List Nat × Nat)) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    match cs with
    | [] => 0
    | (rows, off) :: rest => (chartKeys rows off).length + chartPrefixLen rest n

private theorem flatMap_getElem?_at (cs : List (List Nat × Nat)) (i off_in : Nat)
    (rows : List Nat) (off : Nat)
    (hi : cs[i]? = some (rows, off)) (hoff : off_in < (chartKeys rows off).length) :
    (cs.flatMap (fun (r, o) => chartKeys r o))[chartPrefixLen cs i + off_in]? =
    (chartKeys rows off)[off_in]? := by
  induction cs generalizing i with
  | nil => cases i <;> cases hi
  | cons p rest ih =>
    rcases p with ⟨r0, o0⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero] at hi
      have heq := Option.some.inj hi
      cases heq
      dsimp only [chartPrefixLen]; rw [List.flatMap_cons]
      rw [Nat.zero_add, getElem?_append_left' _ _ _ hoff]
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hi
      dsimp only [chartPrefixLen]; rw [List.flatMap_cons]
      rw [Nat.add_assoc, getElem?_append_right' _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih i' hi

private theorem flatMap_index_inj (cs : List (List Nat × Nat))
    (i1 i2 o1 o2 : Nat) (r1 r2 : List Nat) (f1 f2 : Nat)
    (hi1 : cs[i1]? = some (r1, f1)) (hi2 : cs[i2]? = some (r2, f2))
    (ho1 : o1 < (chartKeys r1 f1).length) (ho2 : o2 < (chartKeys r2 f2).length)
    (heq : chartPrefixLen cs i1 + o1 = chartPrefixLen cs i2 + o2) :
    i1 = i2 ∧ o1 = o2 := by
  induction cs generalizing i1 i2 with
  | nil => cases i1 <;> cases hi1
  | cons p rest ih =>
    rcases p with ⟨r0, o0⟩
    cases i1 with
    | zero =>
      cases i2 with
      | zero => dsimp only [chartPrefixLen] at heq; exact ⟨rfl, by omega⟩
      | succ i2' =>
        simp only [List.getElem?_cons_zero] at hi1; cases Option.some.inj hi1
        dsimp only [chartPrefixLen] at heq; omega
    | succ i1' =>
      cases i2 with
      | zero =>
        simp only [List.getElem?_cons_zero] at hi2; cases Option.some.inj hi2
        dsimp only [chartPrefixLen] at heq; omega
      | succ i2' =>
        dsimp only [chartPrefixLen] at heq
        have htail : chartPrefixLen rest i1' + o1 = chartPrefixLen rest i2' + o2 := by omega
        obtain ⟨hi, ho⟩ := ih i1' i2' hi1 hi2 htail
        exact ⟨congrArg Nat.succ hi, ho⟩

private theorem mem_iff_getElem?_some {α : Type} {a : α} {l : List α} (h : a ∈ l) :
    ∃ i : Nat, l[i]? = some a := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head => exact ⟨0, rfl⟩
    | tail _ h' => obtain ⟨i, hi⟩ := ih h'; exact ⟨i + 1, hi⟩

-- Initial `cycloLo`, `cycloHi` masks match `invDiagExp`:
private theorem cycloLo_isMask16 : isMask16 cycloLo :=
  isMask16_of_bool (by decide)

private theorem cycloHi_isMask16 : isMask16 cycloHi :=
  isMask16_of_bool (by decide)

private theorem cyclo_phase_eq : ∀ x : Fin 16,
    (nib cycloLo x.val + 2 * nib cycloHi x.val) % 4 = invDiagExp x.val := by decide

private theorem iPow_phi_ne_zero (k : Nat) : Zi.phi (iPow k) ≠ 0 := by
  have hk : k % 4 < 4 := Nat.mod_lt k (by decide)
  dsimp only [iPow]; revert hk; generalize k % 4 = r
  match r with | 0 | 1 | 2 | 3 => intro _; decide | _ + 4 => intro h; omega

/-- Canonical normalized 4-qubit stabilizer state determined solely by `(rows, off, cs, bs)`. -/
def canonicalVec (rows : List Nat) (off : Nat) (cs bs : List Nat) (x : Fin 16) : Zi :=
  if nib (chartSupport rows off) x.val == 1 then
    iPow ((maskDot (chartLinMasks rows off) cs x.val +
           2 * maskDot (chartQuadMasks rows off) bs x.val) % 4)
  else 0

/-- Canonical ray coordinate inside `Rays.keys` (36,720 states). -/
structure RayCoord where
  cIdx : Nat
  rows : List Nat
  off  : Nat
  cs   : List Nat
  bs   : List Nat
  hc   : charts[cIdx]? = some (rows, off)
  hcl  : cs.length = rows.length
  hcc  : ∀ c ∈ cs, c < 4
  hbl  : bs.length = (chartQuadMasks rows off).length
  hbb  : ∀ b ∈ bs, b < 2

def RayCoord.idx (rc : RayCoord) : Nat :=
  chartPrefixLen charts rc.cIdx + offL (chartQuadMasks rc.rows rc.off).length rc.rows rc.cs
    (offQ (chartQuadMasks rc.rows rc.off) rc.bs)

def RayCoord.vec (rc : RayCoord) : Fin 16 → Zi :=
  canonicalVec rc.rows rc.off rc.cs rc.bs

private theorem rayCoord_inj (r1 r2 : RayCoord) (heq : r1.idx = r2.idx) :
    r1.vec = r2.vec := by
  have hlen1 : (chartKeys r1.rows r1.off).length =
      4 ^ r1.rows.length * 2 ^ (chartQuadMasks r1.rows r1.off).length := by
    dsimp only [chartKeys, chartLinMasks, chartQuadMasks]
    rw [enumerateL_length, List.length_map, List.length_range]
  have hlen2 : (chartKeys r2.rows r2.off).length =
      4 ^ r2.rows.length * 2 ^ (chartQuadMasks r2.rows r2.off).length := by
    dsimp only [chartKeys, chartLinMasks, chartQuadMasks]
    rw [enumerateL_length, List.length_map, List.length_range]
  have ho1 : offL (chartQuadMasks r1.rows r1.off).length r1.rows r1.cs
               (offQ (chartQuadMasks r1.rows r1.off) r1.bs) < (chartKeys r1.rows r1.off).length := by
    rw [hlen1]
    exact offL_lt _ r1.rows r1.cs _ r1.hcl r1.hcc (offQ_lt _ r1.bs r1.hbl r1.hbb)
  have ho2 : offL (chartQuadMasks r2.rows r2.off).length r2.rows r2.cs
               (offQ (chartQuadMasks r2.rows r2.off) r2.bs) < (chartKeys r2.rows r2.off).length := by
    rw [hlen2]
    exact offL_lt _ r2.rows r2.cs _ r2.hcl r2.hcc (offQ_lt _ r2.bs r2.hbl r2.hbb)
  obtain ⟨hci, hoff⟩ := flatMap_index_inj charts r1.cIdx r2.cIdx _ _ r1.rows r2.rows r1.off r2.off
    r1.hc r2.hc ho1 ho2 heq
  rcases r1 with ⟨c1, rows1, off1, cs1, bs1, hc1, hcl1, hcc1, hbl1, hbb1⟩
  rcases r2 with ⟨c2, rows2, off2, cs2, bs2, hc2, hcl2, hcc2, hbl2, hbb2⟩
  dsimp only at hci hoff
  subst hci
  rw [hc1] at hc2
  have hro := Option.some.inj hc2
  cases hro
  obtain ⟨hcs, hoq⟩ := offL_inj _ rows1 cs1 cs2 _ _ hcl1 hcl2 hcc1 hcc2
    (offQ_lt _ bs1 hbl1 hbb1) (offQ_lt _ bs2 hbl2 hbb2) hoff
  have hbs := offQ_inj _ bs1 bs2 hbl1 hbl2 hbb1 hbb2 hoq
  subst hcs; subst hbs; rfl

/-- COMPLETE CANONICALIZATION THEOREM:
    Every 4-qubit stabilizer state `v` satisfying the universal definition
    `IsStabilizerState4 v` maps to a canonical `RayCoord` inside `Rays.keys`
    whose key equals `f5Project (quotVecF5 evenZi oddZi (invDiag * v))`,
    and equals `rc.vec` up to a global phase `i^p0 ∈ {1, i, -1, -i}`! -/
theorem stabilizerState_canonical (v : Fin 16 → Zi) (hv : IsStabilizerState4 v) :
    ∃ (rc : RayCoord) (p0 : Nat),
      p0 < 4 ∧
      (∀ x : Fin 16, v x = iPow p0 * rc.vec x) ∧
      Rays.keys[rc.idx]? = some (f5Project (quotVecF5 evenZi oddZi (fun x => invDiag x * v x))) := by
  obtain ⟨A, x0, θ, hx0, haff, hv_eq, hΔ2, hΔ3⟩ := hv
  obtain ⟨hmem, hAsup⟩ := affine_rref_in_charts A x0 hx0 haff
  let rows := rrefRows4 (fun u => A (xor16 x0 u))
  let off := rrefOff4 A (pivotMask4 (fun u => A (xor16 x0 u)))
  have spec := chartSpec_of_mem hmem
  let offF : Fin 16 := ⟨off, spec.hoff16⟩
  obtain ⟨cs, bs, hcl, hcc, hbl, hbb, hphase⟩ :=
    quad_phase_on_chart A x0 θ hx0 haff hΔ2 hΔ3 hmem spec.hoff16 hAsup
  obtain ⟨cIdx, hcIdx⟩ := mem_iff_getElem?_some hmem
  let rc : RayCoord := ⟨cIdx, rows, off, cs, bs, hcIdx, hcl, hcc, hbl, hbb⟩
  refine ⟨rc, (θ offF).val, (θ offF).isLt, ?_, ?_⟩
  · -- `v x = iPow (θ offF).val * rc.vec x`:
    intro x
    rw [hv_eq x]
    dsimp only [RayCoord.vec, canonicalVec, rc]
    rw [← hAsup x]
    cases hAx : A x with
    | false => simp only [Bool.false_eq_true, ite_false, Zi.mul_zero]
    | true =>
      simp only [ite_true]
      rw [← hphase x hAx, ← iPow_add]
      have hmod : ((θ offF).val + ((θ x).val + 4 - (θ offF).val) % 4) % 4 = (θ x).val % 4 := by
        have := (θ x).isLt; have := (θ offF).isLt; omega
      dsimp only [iPow]; rw [hmod]
  · -- `Rays.keys[rc.idx]? = some (f5Project (quotVecF5 evenZi oddZi (invDiag * v)))`:
    let sup := chartSupport rows off
    let lin := chartLinMasks rows off
    let quad := chartQuadMasks rows off
    let lo0 := cycloLo &&& sup
    let hi0 := cycloHi &&& sup
    have hlo0 : isMask16 lo0 := isMask16_and cycloLo_isMask16 spec.hsupMask
    have hhi0 : isMask16 hi0 := isMask16_and cycloHi_isMask16 spec.hsupMask
    have hlo0S : lo0 &&& sup = lo0 := by
      apply Nat.eq_of_testBit_eq; intro k; simp only [lo0, Nat.testBit_and]
      cases cycloLo.testBit k <;> cases sup.testBit k <;> rfl
    have hhi0S : hi0 &&& sup = hi0 := by
      apply Nat.eq_of_testBit_eq; intro k; simp only [hi0, Nat.testBit_and]
      cases cycloHi.testBit k <;> cases sup.testBit k <;> rfl
    have hlin_len : lin.length = rows.length := by
      dsimp only [lin, chartLinMasks]; rw [List.length_map, List.length_range]
    have hcl_lin : cs.length = lin.length := by rw [hlin_len]; exact hcl
    have hlen_ck : (chartKeys rows off).length = 4 ^ rows.length * 2 ^ quad.length := by
      dsimp only [chartKeys, quad, chartQuadMasks, chartLinMasks]
      rw [enumerateL_length, List.length_map, List.length_range]
    have hoff_eq : offL quad.length rows cs (offQ quad bs) = offL quad.length lin cs (offQ quad bs) := by
      have hgen : ∀ (a b : List Nat) (c : List Nat) (oq : Nat), a.length = b.length →
          offL quad.length a c oq = offL quad.length b c oq := by
        intro a; induction a with
        | nil => intro b c oq h; cases b with | nil => rfl | cons _ _ => simp only [List.length] at h; omega
        | cons _ as ih =>
          intro b c oq h; cases b with
          | nil => simp only [List.length] at h; omega
          | cons _ bs' =>
            have h' : as.length = bs'.length := by simp only [List.length] at h; omega
            cases c with
            | nil => rfl
            | cons c0 cs' => dsimp only [offL]; rw [h', ih bs' cs' oq h']
      exact hgen rows lin cs (offQ quad bs) hlin_len.symm
    have hoff_lt : offL quad.length rows cs (offQ quad bs) < (chartKeys rows off).length := by
      rw [hlen_ck]
      exact offL_lt _ rows cs _ hcl hcc (offQ_lt _ bs hbl hbb)
    change (charts.flatMap (fun (r, o) => chartKeys r o))[chartPrefixLen charts cIdx + offL quad.length rows cs (offQ quad bs)]? = _
    rw [flatMap_getElem?_at charts cIdx _ rows off hcIdx hoff_lt, hoff_eq]
    have hhit := enumerateL_hit sup quad lin lo0 hi0 cs bs hcl_lin hbl hcc hbb
    change (enumerateL sup quad lin lo0 hi0)[offL quad.length lin cs (offQ quad bs)]? = _
    rw [hhit]
    apply congrArg some
    -- Now connect `quotientKey sup loF hiF` to `f5Project (quotVecF5 evenZi oddZi (invDiag * v))`:
    let pL := evalL lo0 hi0 lin cs
    let loF := pL.1
    let hiF := evalQ pL.2 quad bs
    obtain ⟨hloL, hhiL, hloLS, hhiLS, hphL⟩ := evalL_spec lin cs hlo0 hhi0 hlo0S hhi0S spec.hlinMask hcl_lin hcc
    obtain ⟨hhiF, hhiFS, hphQ⟩ := evalQ_spec quad bs hloL hhiL hloLS hhiLS spec.hquadMask hbl hbb
    rw [quotientKey_eq_f5Project sup loF hiF spec.hsupMask hloL hhiF hloLS hhiFS]
    -- Show `invDiag x * v x = iPow (θ offF).val * decodeMaskZi sup loF hiF x`:
    have hvec_eq : ∀ x : Fin 16,
        invDiag x * v x = iPow (θ offF).val * decodeMaskZi sup loF hiF x := by
      intro x
      rw [hv_eq x]; dsimp only [decodeMaskZi]
      rw [hAsup x]
      cases hsupx : (nib sup x.val == 1) with
      | false =>
        simp only [Bool.false_eq_true, ite_false, Zi.mul_zero]
      | true =>
        simp only [ite_true]
        have hAx : A x = true := by rw [hAsup x]; exact hsupx
        have hlo0x : nib lo0 x.val = nib cycloLo x.val := by
          dsimp only [lo0]; rw [nib_and_eq, Nat.eq_of_beq_eq_true hsupx]
          have h := cycloLo_isMask16.2 x; revert h; generalize nib cycloLo x.val = a
          match a with | 0 | 1 => intro _; rfl | _ + 2 => intro h; omega
        have hhi0x : nib hi0 x.val = nib cycloHi x.val := by
          dsimp only [hi0]; rw [nib_and_eq, Nat.eq_of_beq_eq_true hsupx]
          have h := cycloHi_isMask16.2 x; revert h; generalize nib cycloHi x.val = a
          match a with | 0 | 1 => intro _; rfl | _ + 2 => intro h; omega
        have hph_tot : (nib loF x.val + 2 * nib hiF x.val) % 4 =
            (invDiagExp x.val + ((θ x).val + 4 - (θ offF).val) % 4) % 4 := by
          have a := hphQ x; have b' := hphL x; have c' := cyclo_phase_eq x
          have d' := hphase x hAx
          rw [hlo0x, hhi0x] at b'
          have m4l : ∀ u v : Nat, (u % 4 + v) % 4 = (u + v) % 4 := fun u v => by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have m4r : ∀ u v : Nat, (u + v % 4) % 4 = (u + v) % 4 := fun u v => by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          dsimp only [loF, hiF, pL, offF]
          rw [a, ← m4l, b', m4l, Nat.add_assoc, ← m4l, c', ← m4r]
          change (invDiagExp x.val + (maskDot (chartLinMasks rows off) cs x.val + 2 * maskDot (chartQuadMasks rows off) bs x.val) % 4) % 4 = _
          rw [← d']
        rw [← iPow_mod4 (nib loF x.val + 2 * nib hiF x.val), hph_tot]
        dsimp only [invDiag]
        rw [← iPow_add, ← iPow_add]
        have hfinal : (invDiagExp x.val + (θ x).val) % 4 =
            ((θ offF).val + (invDiagExp x.val + ((θ x).val + 4 - (θ offF).val) % 4) % 4) % 4 := by
          have := (θ x).isLt; have := (θ offF).isLt; omega
        dsimp only [iPow]; rw [hfinal]
    -- Apply `f5Project_scale` with `Zi.phi (iPow (θ offF).val) ≠ 0`:
    have hq_scale : quotVecF5 evenZi oddZi (fun x => invDiag x * v x) =
        f5Scale (Zi.phi (iPow (θ offF).val))
                (quotVecF5 evenZi oddZi (decodeMaskZi sup loF hiF)) := by
      funext x; dsimp only [quotVecF5, quotVecZi, f5Scale]
      rw [hvec_eq x, hvec_eq 0, hvec_eq 1]
      simp only [Zi.phi_sub, Zi.phi_mul]
      have hms : ∀ u v w : Fin 5, u * v - u * w = u * (v - w) := by decide
      have hma : ∀ u v w : Fin 5, u * v * w = u * (v * w) := by decide
      rw [hma, hma, hms, hms]
    rw [hq_scale, f5Project_scale _ _ (iPow_phi_ne_zero (θ offF).val)]

-- ============================================================================
-- PART 4: FINAL EXACT THEOREM `χ(|T⟩^⊗4) = 4` OVER ANY `Cyclo8Ring R` (incl. C)
-- ============================================================================

private theorem f5Project_zero_of_all_zero (w : F5Vec) (hw : ∀ x, w x = 0) : f5Project w = 0 := by
  have hw0 : w = fun _ => 0 := funext hw
  subst hw0; decide

/-- 2-term collapse impossibility over ANY `Cyclo8Ring R`:
    No 2 stabilizer states can span `|T⟩^⊗4`! -/
private theorem two_term_impossible {R : Type} (C : Cyclo8Ring R)
    (s1 s2 : Fin 16 → Zi) (h1 : IsStabilizerState4 s1) (h2 : IsStabilizerState4 s2)
    (c1 c2 : R)
    (hspan : ∀ x : Fin 16,
      C.add (C.mul c1 (C.ofZi (s1 x))) (C.mul c2 (C.ofZi (s2 x))) =
      C.add (C.ofZi (E4 x)) (C.mul C.zeta8 (C.ofZi (O4 x)))) : False := by
  obtain ⟨rc1, _, _, _, hk1⟩ := stabilizerState_canonical s1 h1
  obtain ⟨rc2, _, _, _, hk2⟩ := stabilizerState_canonical s2 h2
  -- Multiply by `invDiag` and apply `ring_to_zi_split` with `s3 = 0, c3 = 0`:
  have hspan' : ∀ x : Fin 16,
      C.add (C.add (C.mul c1 (C.ofZi (invDiag x * s1 x)))
                   (C.mul c2 (C.ofZi (invDiag x * s2 x))))
            (C.mul C.zero (C.ofZi ((fun _ => (0 : Zi)) x))) =
      C.add (C.ofZi (evenZi x)) (C.mul C.zeta8 (C.ofZi (oddZi x))) := by
    intro x
    have h0 : C.mul C.zero (C.ofZi (0 : Zi)) = C.zero := C.zero_mul _
    rw [h0, C.add_zero]
    have hm := congrArg (C.mul (C.ofZi (invDiag x))) (hspan x)
    rw [C.mul_add, C.mul_add, ← C.mul_assoc, C.mul_comm (C.ofZi (invDiag x)) c1, C.mul_assoc, ← C.ofZi_mul,
        ← C.mul_assoc, C.mul_comm (C.ofZi (invDiag x)) c2, C.mul_assoc, ← C.ofZi_mul,
        ← C.ofZi_mul, ← C.mul_assoc, C.mul_comm (C.ofZi (invDiag x)) C.zeta8, C.mul_assoc, ← C.ofZi_mul,
        invDiag_mul_E4 x, invDiag_mul_O4 x] at hm
    exact hm
  obtain ⟨D, A1, A2, A3, B1, B2, B3, hD, hA, hB⟩ :=
    ring_to_zi_split C (fun x => invDiag x * s1 x) (fun x => invDiag x * s2 x)
      (fun _ => 0) evenZi oddZi evenZi_0 oddZi_0 c1 c2 C.zero hspan'
  have hA' : ∀ x, A1 * (invDiag x * s1 x) + A2 * (invDiag x * s2 x) = D * evenZi x := by
    intro x; have := hA x; rw [Zi.mul_zero, Zi.add_zero] at this; exact this
  have hB' : ∀ x, B1 * (invDiag x * s1 x) + B2 * (invDiag x * s2 x) = D * oddZi x := by
    intro x; have := hB x; rw [Zi.mul_zero, Zi.add_zero] at this; exact this
  rcases zi_split_two_to_zero _ _ evenZi oddZi evenZi_0 oddZi_0 evenZi_1 oddZi_1 D A1 A2 B1 B2 hD hA' hB' with hz1 | hz2
  · rw [f5Project_zero_of_all_zero _ hz1] at hk1
    exact Rays.nonzeroKey hk1 rfl
  · rw [f5Project_zero_of_all_zero _ hz2] at hk2
    exact Rays.nonzeroKey hk2 rfl

/-- MAIN LOWER-BOUND THEOREM:
    Over ANY commutative ring `R` containing `Z[ζ_8]` with `{1, ζ_8}` linearly
    independent over `Z[i]` (in particular `C`), NO 3 stabilizer states
    (`IsStabilizerState4`) can span `|T⟩^⊗4`. Therefore `χ(|T⟩^⊗4) ≥ 4`! -/
theorem stabilizerRankT4_ge_4 {R : Type} (C : Cyclo8Ring R)
    (s1 s2 s3 : Fin 16 → Zi)
    (h1 : IsStabilizerState4 s1) (h2 : IsStabilizerState4 s2) (h3 : IsStabilizerState4 s3)
    (c1 c2 c3 : R)
    (hspan : ∀ x : Fin 16,
      C.add (C.add (C.mul c1 (C.ofZi (s1 x))) (C.mul c2 (C.ofZi (s2 x))))
            (C.mul c3 (C.ofZi (s3 x))) =
      C.add (C.ofZi (E4 x)) (C.mul C.zeta8 (C.ofZi (O4 x)))) : False := by
  obtain ⟨rc1, p1, hp1, hv1, hk1⟩ := stabilizerState_canonical s1 h1
  obtain ⟨rc2, p2, hp2, hv2, hk2⟩ := stabilizerState_canonical s2 h2
  obtain ⟨rc3, p3, hp3, hv3, hk3⟩ := stabilizerState_canonical s3 h3
  -- Helper: if `rcA.idx = rcB.idx`, then `sB = u * sA` for `u = i^(pB + 4 - pA)`:
  have hprop : ∀ (sA sB : Fin 16 → Zi) (rcA rcB : RayCoord) (pA pB : Nat),
      pA < 4 → pB < 4 →
      (∀ x, sA x = iPow pA * rcA.vec x) → (∀ x, sB x = iPow pB * rcB.vec x) →
      rcA.idx = rcB.idx →
      ∃ u : Zi, ∀ x, sB x = u * sA x := by
    intro sA sB rcA rcB pA pB hpA hpB hsA hsB hidx
    have hveq := rayCoord_inj rcA rcB hidx
    refine ⟨iPow (pB + 4 - pA), fun x => ?_⟩
    rw [hsA x, hsB x, hveq, ← Zi.mul_assoc, ← iPow_add]
    have hmod : ((pB + 4 - pA) + pA) % 4 = pB % 4 := by omega
    dsimp only [iPow]; rw [hmod]
  -- Case split on whether any two ray indices coincide (constructive `Nat.decEq`!):
  cases Nat.decEq rc1.idx rc2.idx with
  | isTrue h12 =>
    obtain ⟨u, hu⟩ := hprop s1 s2 rc1 rc2 p1 p2 hp1 hp2 hv1 hv2 h12
    refine two_term_impossible C s1 s3 h1 h3 (C.add c1 (C.mul c2 (C.ofZi u))) c3 (fun x => ?_)
    rw [C.add_mul, C.mul_assoc, ← C.ofZi_mul, ← hu x]; exact hspan x
  | isFalse h12 =>
    cases Nat.decEq rc1.idx rc3.idx with
    | isTrue h13 =>
      obtain ⟨u, hu⟩ := hprop s1 s3 rc1 rc3 p1 p3 hp1 hp3 hv1 hv3 h13
      refine two_term_impossible C s1 s2 h1 h2 (C.add c1 (C.mul c3 (C.ofZi u))) c2 (fun x => ?_)
      rw [C.add_mul, C.mul_assoc, ← C.ofZi_mul, ← hu x, C.add_assoc, C.add_comm (C.mul c3 _) (C.mul c2 _), ← C.add_assoc]
      exact hspan x
    | isFalse h13 =>
      cases Nat.decEq rc2.idx rc3.idx with
      | isTrue h23 =>
        obtain ⟨u, hu⟩ := hprop s2 s3 rc2 rc3 p2 p3 hp2 hp3 hv2 hv3 h23
        refine two_term_impossible C s1 s2 h1 h2 c1 (C.add c2 (C.mul c3 (C.ofZi u))) (fun x => ?_)
        rw [C.add_mul, C.mul_assoc, ← C.ofZi_mul, ← hu x, ← C.add_assoc]; exact hspan x
      | isFalse h23 =>
        -- All 3 ray indices are PAIRWISE DISTINCT!
        have hspan' : ∀ x : Fin 16,
            C.add (C.add (C.mul c1 (C.ofZi (invDiag x * s1 x)))
                         (C.mul c2 (C.ofZi (invDiag x * s2 x))))
                  (C.mul c3 (C.ofZi (invDiag x * s3 x))) =
            C.add (C.ofZi (evenZi x)) (C.mul C.zeta8 (C.ofZi (oddZi x))) := by
          intro x
          have hm := congrArg (C.mul (C.ofZi (invDiag x))) (hspan x)
          rw [C.mul_add, C.mul_add, C.mul_add,
              ← C.mul_assoc, C.mul_comm (C.ofZi (invDiag x)) c1, C.mul_assoc, ← C.ofZi_mul,
              ← C.mul_assoc, C.mul_comm (C.ofZi (invDiag x)) c2, C.mul_assoc, ← C.ofZi_mul,
              ← C.mul_assoc, C.mul_comm (C.ofZi (invDiag x)) c3, C.mul_assoc, ← C.ofZi_mul,
              ← C.ofZi_mul, ← C.mul_assoc, C.mul_comm (C.ofZi (invDiag x)) C.zeta8, C.mul_assoc, ← C.ofZi_mul,
              invDiag_mul_E4 x, invDiag_mul_O4 x] at hm
          exact hm
        obtain ⟨D, A1, A2, A3, B1, B2, B3, hD, hA, hB⟩ :=
          ring_to_zi_split C (fun x => invDiag x * s1 x) (fun x => invDiag x * s2 x)
            (fun x => invDiag x * s3 x) evenZi oddZi evenZi_0 oddZi_0 c1 c2 c3 hspan'
        rcases zi_split_to_f5_quotient _ _ _ evenZi oddZi evenZi_0 oddZi_0 evenZi_1 oddZi_1
                 D A1 A2 A3 B1 B2 B3 hD hA hB with hz1 | hz2 | hz3 | ⟨α, β, hα, hβ, hq2, hq3⟩
        · rw [f5Project_zero_of_all_zero _ hz1] at hk1; exact Rays.nonzeroKey hk1 rfl
        · rw [f5Project_zero_of_all_zero _ hz2] at hk2; exact Rays.nonzeroKey hk2 rfl
        · rw [f5Project_zero_of_all_zero _ hz3] at hk3; exact Rays.nonzeroKey hk3 rfl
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

/-- EXACT STABILIZER RANK OF `|T⟩^⊗4`: `χ(|T⟩^⊗4) = 4`
    (upper bound `≤ 4` AND lower bound `¬ (≤ 3)`) over ANY `Cyclo8Ring R`! -/
theorem stabilizerRankT4_exact {R : Type} (C : Cyclo8Ring R) :
    (∃ (s1 s2 s3 s4 : Fin 16 → Zi),
      IsStabilizerState4 s1 ∧ IsStabilizerState4 s2 ∧
      IsStabilizerState4 s3 ∧ IsStabilizerState4 s4 ∧
      ∃ (c1 c2 c3 c4 : R),
      ∀ x : Fin 16,
        C.add (C.add (C.add (C.mul c1 (C.ofZi (s1 x))) (C.mul c2 (C.ofZi (s2 x))))
                     (C.mul c3 (C.ofZi (s3 x))))
              (C.mul c4 (C.ofZi (s4 x))) =
        C.add (C.ofZi (E4 x)) (C.mul C.zeta8 (C.ofZi (O4 x)))) ∧
    (¬ ∃ (s1 s2 s3 : Fin 16 → Zi) (c1 c2 c3 : R),
      IsStabilizerState4 s1 ∧ IsStabilizerState4 s2 ∧ IsStabilizerState4 s3 ∧
      ∀ x : Fin 16,
        C.add (C.add (C.mul c1 (C.ofZi (s1 x))) (C.mul c2 (C.ofZi (s2 x))))
              (C.mul c3 (C.ofZi (s3 x))) =
        C.add (C.ofZi (E4 x)) (C.mul C.zeta8 (C.ofZi (O4 x)))) :=
  ⟨stabilizerRankT4_le_4 C, fun ⟨s1, s2, s3, c1, c2, c3, h1, h2, h3, hspan⟩ =>
    stabilizerRankT4_ge_4 C s1 s2 s3 h1 h2 h3 c1 c2 c3 hspan⟩

end Wirkung.StabilizerRankT5
