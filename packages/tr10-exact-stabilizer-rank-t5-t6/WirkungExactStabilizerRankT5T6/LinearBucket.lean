import WirkungExactStabilizerRankT5T6.Core
import WirkungExactStabilizerRankT5T6.Galois65537
import WirkungExactStabilizerRankT5T6.QuotientDual

/-!
# Linear-Time `O(|C|)` Dual-Bucket Certificate Checker over `F_65537`

Using `quotient_collinear_of_decomp` and `dual_orthogonal_of_decomp`, this module
provides an `O(|C|)`-time verifiable certificate checker `verifyBucketCert` proving
that NO `k`-term stabilizer decomposition (`k ≤ 5`) of `(E, O)` exists inside a
finite candidate list `cands` over ANY `Cyclo8Ring R`, without Fermat's Little
Theorem and without quadratic pairwise checks.

Key trick:
- Each non-zero candidate `i` carries `(bid, inv)` where `inv` is explicitly checked
  to satisfy `(a0 * inv) % P == 1` on its first non-zero quotient coordinate `a0`,
  normalizing its quotient vector to `bucketKeys[bid - 1]`.
- `bucketKeys` is checked to be strictly lexicographically increasing (`O(B)`),
  so equal normalized quotient keys immediately imply equal bucket indices `b1 = b2`!
-/

namespace Wirkung.ExactStabilizerRankT5T6.LinearBucket

open Wirkung.ExactStabilizerRankT5T6
open Wirkung.ExactStabilizerRankT5T6.Galois65537
open Wirkung.ExactStabilizerRankT5T6.QuotientDual

/-! ### Strict lexicographic order on `List Nat` -/

def listLt : List Nat → List Nat → Bool
  | [], _ :: _ => true
  | x :: xs, y :: ys => if x < y then true else if x == y then listLt xs ys else false
  | _, _ => false

theorem listLt_irrefl (xs : List Nat) : listLt xs xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold listLt
    have h1 : ¬(x < x) := Nat.lt_irrefl x
    simp only [h1, nat_beq_self, ↓reduceIte]
    exact ih

theorem listLt_trans {xs ys zs : List Nat} (h1 : listLt xs ys = true) (h2 : listLt ys zs = true) :
    listLt xs zs = true := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => cases h1
    | cons _ _ =>
      cases zs with
      | nil => cases h2
      | cons _ _ => rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases h1
    | cons y ys =>
      cases zs with
      | nil => cases h2
      | cons z zs =>
        unfold listLt at h1 h2 ⊢
        cases Decidable.em (x < y) with
        | inl hxy =>
          cases Decidable.em (y < z) with
          | inl hyz =>
            have hxz : x < z := Nat.lt_trans hxy hyz
            simp only [hxz, ↓reduceIte]
          | inr hyz =>
            simp only [hyz, ↓reduceIte] at h2
            cases hyzeq : (y == z) with
            | false => rw [hyzeq] at h2; cases h2
            | true =>
              have hyz' : y = z := of_decide_eq_true hyzeq
              subst hyz'; simp only [hxy, ↓reduceIte]
        | inr hxy =>
          simp only [hxy, ↓reduceIte] at h1
          cases hxyeq : (x == y) with
          | false => rw [hxyeq] at h1; cases h1
          | true =>
            have hxy' : x = y := of_decide_eq_true hxyeq
            subst hxy'
            rw [hxyeq] at h1
            cases Decidable.em (x < z) with
            | inl hxz => simp only [hxz, ↓reduceIte]
            | inr hxz =>
              simp only [hxz, ↓reduceIte] at h2 ⊢
              cases hxzeq : (x == z) with
              | false => rw [hxzeq] at h2; cases h2
              | true => rw [hxzeq] at h2; exact ih h1 h2

def strictlySorted (arr : Array (List Nat)) : Bool :=
  (List.range (arr.size - 1)).all fun i =>
    listLt (arr.getD i []) (arr.getD (i + 1) [])

private theorem list_all_iff {α : Type} (l : List α) (p : α → Bool) :
    l.all p = true ↔ ∀ a ∈ l, p a = true := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, List.mem_cons]
    constructor
    · rintro ⟨hx, hxs⟩ a (rfl | hm)
      · exact hx
      · exact ih.mp hxs a hm
    · intro h
      exact ⟨h x (Or.inl rfl), ih.mpr (fun a hm => h a (Or.inr hm))⟩

theorem strictlySorted_lt {arr : Array (List Nat)} (hs : strictlySorted arr = true)
    {i j : Nat} (hij : i < j) (hj : j < arr.size) :
    listLt (arr.getD i []) (arr.getD j []) = true := by
  suffices ∀ d, ∀ i, i + d + 1 < arr.size → listLt (arr.getD i []) (arr.getD (i + d + 1) []) = true by
    have h := this (j - i - 1) i (by omega)
    have heq : i + (j - i - 1) + 1 = j := by omega
    rw [heq] at h; exact h
  intro d
  induction d with
  | zero =>
    intro i hi
    unfold strictlySorted at hs
    have hmem : i ∈ List.range (arr.size - 1) := List.mem_range.mpr (by omega)
    exact (list_all_iff _ _).mp hs i hmem
  | succ m ih =>
    intro i hi
    have h1 := ih i (by omega)
    have h2 : listLt (arr.getD (i + m + 1) []) (arr.getD (i + m + 2) []) = true := by
      unfold strictlySorted at hs
      have hmem : i + m + 1 ∈ List.range (arr.size - 1) := List.mem_range.mpr (by omega)
      exact (list_all_iff _ _).mp hs (i + m + 1) hmem
    exact listLt_trans h1 h2

theorem strictlySorted_inj {arr : Array (List Nat)} (hs : strictlySorted arr = true)
    {i j : Nat} (hi : i < arr.size) (hj : j < arr.size)
    (heq : arr.getD i [] = arr.getD j []) : i = j := by
  cases Nat.lt_trichotomy i j with
  | inl hlt =>
    have h := strictlySorted_lt hs hlt hj
    rw [heq, listLt_irrefl] at h; cases h
  | inr hge =>
    cases hge with
    | inl h => exact h
    | inr hgt =>
      have h := strictlySorted_lt hs hgt hi
      rw [heq, listLt_irrefl] at h; cases h

/-! ### Normalized quotient key equality from collinearity (Zero Fermat!) -/

theorem normKey_eq_of_collinear {N q : Nat} (U : Fin q → Fin N → Nat)
    (v1 v2 : Fin N → Nat) (inv1 inv2 : Nat)
    (t1 t2 : Fin q)
    (hfirst1 : ∀ t : Fin q, t.val < t1.val → dotF N (U t) v1 = 0)
    (hinv1 : (dotF N (U t1) v1 * inv1) % P = 1)
    (hfirst2 : ∀ t : Fin q, t.val < t2.val → dotF N (U t) v2 = 0)
    (hinv2 : (dotF N (U t2) v2 * inv2) % P = 1)
    (hcoll : collinearU U v1 v2) :
    ∀ t : Fin q, (dotF N (U t) v1 * inv1) % P = (dotF N (U t) v2 * inv2) % P := by
  have ha1_nz : dotF N (U t1) v1 % P ≠ 0 := by
    intro h0; rw [Nat.mul_mod, h0, Nat.zero_mul] at hinv1; cases hinv1
  have ha2_nz : dotF N (U t2) v2 % P ≠ 0 := by
    intro h0; rw [Nat.mul_mod, h0, Nat.zero_mul] at hinv2; cases hinv2
  -- First prove `t1 = t2`!
  have ht_eq : t1 = t2 := by
    cases Nat.lt_trichotomy t1.val t2.val with
    | inl hlt =>
      have h0 := hfirst2 t1 hlt
      have hc := hcoll t1 t2
      rw [h0, Nat.mul_zero] at hc
      have h0' : (dotF N (U t1) v1 * dotF N (U t2) v2) % P = 0 := hc
      have h2 := eq_zero_of_mul_mod_65537 ha1_nz h0'
      exact False.elim (ha2_nz h2)
    | inr hge =>
      cases hge with
      | inl h => exact Fin.ext h
      | inr hgt =>
        have h0 := hfirst1 t2 hgt
        have hc := hcoll t1 t2
        rw [h0, Nat.zero_mul] at hc
        have h0' : (dotF N (U t1) v1 * dotF N (U t2) v2) % P = 0 := hc
        have h2 := eq_zero_of_mul_mod_65537 ha1_nz h0'
        exact False.elim (ha2_nz h2)
  subst ht_eq
  -- Now for every `t : Fin q`:
  -- `(u1[t] * inv1) ≡ (u1[t] * inv1) * (u2[t1] * inv2) = (u1[t] * u2[t1]) * (inv1 * inv2)`
  -- `≡ (u1[t1] * u2[t]) * (inv1 * inv2) = (u1[t1] * inv1) * (u2[t] * inv2) ≡ u2[t] * inv2 (mod P)`!
  intro t
  let a := dotF N (U t1) v1
  let b := dotF N (U t1) v2
  let x := dotF N (U t) v1
  let y := dotF N (U t) v2
  have hc : (a * y) % P = (x * b) % P := hcoll t1 t
  have modL : ∀ u v : Nat, ((u % P) * v) % P = (u * v) % P := fun u v => by
    rw [Nat.mul_mod (u % P), Nat.mod_mod, ← Nat.mul_mod]
  have modR : ∀ u v : Nat, (u * (v % P)) % P = (u * v) % P := fun u v => by
    rw [Nat.mul_mod u (v % P), Nat.mod_mod, ← Nat.mul_mod]
  calc (x * inv1) % P
      = ((x * inv1) * 1) % P := by rw [Nat.mul_one]
    _ = ((x * inv1) * ((b * inv2) % P)) % P := by rw [hinv2]
    _ = ((x * inv1) * (b * inv2)) % P := modR _ _
    _ = ((x * b) * (inv1 * inv2)) % P := by
        congr 1
        calc x * inv1 * (b * inv2) = x * (inv1 * (b * inv2)) := Nat.mul_assoc _ _ _
          _ = x * (b * (inv1 * inv2)) := by rw [Nat.mul_left_comm inv1 b inv2]
          _ = x * b * (inv1 * inv2) := (Nat.mul_assoc _ _ _).symm
    _ = (((x * b) % P) * (inv1 * inv2)) % P := (modL _ _).symm
    _ = (((a * y) % P) * (inv1 * inv2)) % P := by rw [hc]
    _ = ((a * y) * (inv1 * inv2)) % P := modL _ _
    _ = ((a * inv1) * (y * inv2)) % P := by
        congr 1
        calc a * y * (inv1 * inv2) = a * (y * (inv1 * inv2)) := Nat.mul_assoc _ _ _
          _ = a * (inv1 * (y * inv2)) := by rw [Nat.mul_left_comm y inv1 inv2]
          _ = a * inv1 * (y * inv2) := (Nat.mul_assoc _ _ _).symm
    _ = (((a * inv1) % P) * (y * inv2)) % P := (modL _ _).symm
    _ = (1 * (y * inv2)) % P := by rw [hinv1]
    _ = (y * inv2) % P := by rw [Nat.one_mul]

/-! ### Self-contained `O(|C|)` certificate structure & theorem -/

structure DualBucketCert (N m q : Nat) where
  L : Fin m → Fin N → Nat
  U : Fin q → Fin N → Nat
  wZero : Fin N → Nat
  bucketKeys : Array (List Nat)
  bucketDuals : Array (Fin N → Nat)
  /-- Per candidate `i`: `(0, 0, 0)` if zero-quotient; `(b + 1, t0, inv)` otherwise. -/
  assign : Array (Nat × Nat × Nat)

def checkDualBucketCert {N m q : Nat}
    (B : Fin m → Fin N → Nat) (EF OF : Fin N → Nat)
    (cands : Array (Fin N → Nat)) (cert : DualBucketCert N m q) : Bool :=
  -- 1. `L · B == I_m` and `U · B == 0`
  ((List.finRange m).all fun i1 =>
    (List.finRange m).all fun i2 =>
      dotF N (cert.L i1) (B i2) == (if i1 == i2 then 1 else 0)) &&
  ((List.finRange q).all fun t =>
    (List.finRange m).all fun i =>
      dotF N (cert.U t) (B i) == 0) &&
  -- 2. `bucketKeys` strictly sorted & matching size with `bucketDuals`
  (cert.bucketKeys.size == cert.bucketDuals.size) &&
  (cert.assign.size == cands.size) &&
  strictlySorted cert.bucketKeys &&
  -- 3. `wZero` and every `bucketDuals[b]` non-orthogonal to `(EF, OF)`
  ((dotF N cert.wZero EF != 0) || (dotF N cert.wZero OF != 0)) &&
  ((List.range cert.bucketDuals.size).all fun b =>
    let wb := cert.bucketDuals.getD b (fun _ => 0)
    (dotF N wb EF != 0) || (dotF N wb OF != 0)) &&
  -- 4. Every candidate `i < cands.size` obeys its bucket assignment
  ((List.range cands.size).all fun i =>
    let v := cands.getD i (fun _ => 0)
    let (bid, t0, inv) := cert.assign.getD i (0, 0, 0)
    if bid == 0 then
      -- Zero-quotient candidate: `U · v = 0`, orthogonal to `wZero` AND all `bucketDuals`
      ((List.finRange q).all fun t => dotF N (cert.U t) v == 0) &&
      (dotF N cert.wZero v == 0) &&
      ((List.range cert.bucketDuals.size).all fun b =>
        dotF N (cert.bucketDuals.getD b (fun _ => 0)) v == 0)
    else
      let b := bid - 1
      (b < cert.bucketDuals.size) &&
      (t0 < q) &&
      -- `t0` is first non-zero coordinate and `(u[t0] * inv) % P == 1`
      ((List.finRange q).all fun t =>
        if t.val < t0 then dotF N (cert.U t) v == 0 else true) &&
      ((if h : t0 < q then (dotF N (cert.U ⟨t0, h⟩) v * inv) % P == 1 else false)) &&
      -- Normalized quotient matches `bucketKeys[b]`
      (((List.finRange q).map fun t => (dotF N (cert.U t) v * inv) % P) == cert.bucketKeys.getD b []) &&
      -- Orthogonal to `bucketDuals[b]`
      (dotF N (cert.bucketDuals.getD b (fun _ => 0)) v == 0))

/-- **Master `O(|C|)` Soundness Theorem:**
    If `checkDualBucketCert B (phi ∘ E) (phi ∘ O) cands cert = true`, then NO `k`-term
    stabilizer decomposition of `(E, O)` (`k ≤ 5`, `m + 1 = k`) has all its terms in `cands`
    over ANY `Cyclo8Ring R`! -/
theorem checkDualBucketCert_sound {R : Type} [Cyclo8Ring R]
    {N k m q : Nat} (hk : k ≤ 5) (hmk : m + 1 = k)
    (s : Fin k → Fin N → Zi) (c : Fin k → R) (E O : Fin N → Zi)
    (hl1 : ∀ j x, Zi.l1 (s j x) ≤ 1)
    (hdecomp : ∀ x : Fin N,
      sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (s j x))) =
      Cyclo8Ring.add (Cyclo8Ring.ofZi (E x)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (O x))))
    (B : Fin m → Fin N → Nat)
    (hB_orth : ∀ w : Fin N → Nat, (∀ j : Fin k, dotF N w (fun x => Zi.phi (s j x)) = 0) →
      ∀ i : Fin m, dotF N w (B i) = 0)
    (cands : Array (Fin N → Nat))
    (hs_mem : ∀ j : Fin k, ∃ i : Nat, i < cands.size ∧
      (fun x => Zi.phi (s j x)) = cands.getD i (fun _ => 0))
    (cert : DualBucketCert N m q)
    (hcheck : checkDualBucketCert B (fun x => Zi.phi (E x)) (fun x => Zi.phi (O x)) cands cert = true) :
    False := by
  -- Unpack boolean conjuncts from `hcheck`
  unfold checkDualBucketCert at hcheck
  simp only [Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨hLB_b, hUB_b⟩, hsz_b⟩, hasz_b⟩, hsort⟩, hw0_b⟩, hwb_b⟩, hcands_b⟩
  have hLB : ∀ i1 i2 : Fin m, dotF N (cert.L i1) (B i2) = if i1 = i2 then 1 else 0 := by
    intro i1 i2
    have h1 := (list_all_iff _ _).mp hLB_b i1 (List.mem_finRange i1)
    have h2 := (list_all_iff _ _).mp h1 i2 (List.mem_finRange i2)
    have h3 := of_decide_eq_true h2
    cases Decidable.em (i1 = i2) with
    | inl he => subst he; simp at h3 ⊢; exact h3
    | inr hne =>
      have : (i1 == i2) = false := by cases hc : (i1 == i2) with | false => rfl | true => exact False.elim (hne (of_decide_eq_true hc))
      simp [hne, this] at h3 ⊢; exact h3
  have hUB : ∀ t : Fin q, ∀ i : Fin m, dotF N (cert.U t) (B i) = 0 := by
    intro t i
    have h1 := (list_all_iff _ _).mp hUB_b t (List.mem_finRange t)
    have h2 := (list_all_iff _ _).mp h1 i (List.mem_finRange i)
    exact of_decide_eq_true h2
  have hsz : cert.bucketKeys.size = cert.bucketDuals.size := of_decide_eq_true hsz_b
  have hcoll := quotient_collinear_of_decomp hk hmk s c E O hl1 hdecomp B hB_orth cert.L hLB cert.U hUB
  -- Constructive witness extraction for `hs_mem` using `List.finRange k`!
  -- Actually we only need to check whether ANY `j : Fin k` has `bid > 0`!
  -- Note: `hs_mem` already gives `∃ i, ...`, so we can decide directly via `∀ j` vs `∃ j` without `Classical.choice`:
  -- Every `j : Fin k` satisfies `∃ i < cands.size, SF j = cands.getD i _`, so check `isZeroU cert.U (SF j)`!
  have hcheck_i : ∀ i, i < cands.size →
      let v := cands.getD i (fun _ => 0)
      let p := cert.assign.getD i (0, 0, 0)
      (p.1 = 0 ∧ (∀ t : Fin q, dotF N (cert.U t) v = 0) ∧
        dotF N cert.wZero v = 0 ∧
        (∀ b, b < cert.bucketDuals.size → dotF N (cert.bucketDuals.getD b (fun _ => 0)) v = 0)) ∨
      (p.1 ≠ 0 ∧ p.1 - 1 < cert.bucketDuals.size ∧ p.2.1 < q ∧
        (∀ t : Fin q, t.val < p.2.1 → dotF N (cert.U t) v = 0) ∧
        (∀ h : p.2.1 < q, (dotF N (cert.U ⟨p.2.1, h⟩) v * p.2.2) % P = 1) ∧
        ((List.finRange q).map fun t => (dotF N (cert.U t) v * p.2.2) % P) =
          cert.bucketKeys.getD (p.1 - 1) [] ∧
        dotF N (cert.bucketDuals.getD (p.1 - 1) (fun _ => 0)) v = 0) := by
    intro i hi
    have hci := (list_all_iff _ _).mp hcands_b i (List.mem_range.mpr hi)
    dsimp only at hci ⊢
    rcases hp : cert.assign.getD i (0, 0, 0) with ⟨bid, t0, inv⟩
    have hp' : (if h : i < cert.assign.size then cert.assign.getInternal i h else (0, 0, 0)) = (bid, t0, inv) := hp
    rw [hp'] at hci
    dsimp only at hci ⊢
    cases hbid : (bid == 0) with
    | true =>
      simp only [hbid, ↓reduceIte, Bool.and_eq_true] at hci
      left
      refine ⟨of_decide_eq_true hbid, ?_, of_decide_eq_true hci.1.2, ?_⟩
      · intro t; exact of_decide_eq_true ((list_all_iff _ _).mp hci.1.1 t (List.mem_finRange t))
      · intro b hb; exact of_decide_eq_true ((list_all_iff _ _).mp hci.2 b (List.mem_range.mpr hb))
    | false =>
      simp only [hbid, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hci
      rcases hci with ⟨⟨⟨⟨⟨hb_lt, ht0_lt⟩, hfirst⟩, hinv⟩, hkey⟩, horth⟩
      have hb_lt' : bid - 1 < cert.bucketDuals.size := of_decide_eq_true hb_lt
      have ht0_lt' : t0 < q := of_decide_eq_true ht0_lt
      have hbid_ne : bid ≠ 0 := fun h0 => by rw [h0] at hbid; cases hbid
      right
      refine ⟨hbid_ne, hb_lt', ht0_lt', ?_, ?_, beq_iff_eq.mp hkey, of_decide_eq_true horth⟩
      · intro t ht
        have := (list_all_iff _ _).mp hfirst t (List.mem_finRange t)
        simp only [ht, ↓reduceIte] at this
        exact of_decide_eq_true this
      · intro hlt; simp only [hlt, ↓reduceDIte] at hinv; exact of_decide_eq_true hinv
  -- Decide constructively whether all `j : Fin k` have `isZeroU cert.U (SF j)` or some `j0` has `∃ t, dotF ≠ 0`!
  have hex : (∃ j : Fin k, ∃ t : Fin q, dotF N (cert.U t) (fun x => Zi.phi (s j x)) ≠ 0) ∨
             (∀ j : Fin k, ∀ t : Fin q, dotF N (cert.U t) (fun x => Zi.phi (s j x)) = 0) := by
    cases hf : (List.finRange k).findSome? (fun j =>
      (List.finRange q).findSome? (fun t =>
        if dotF N (cert.U t) (fun x => Zi.phi (s j x)) ≠ 0 then some (j, t) else none)) with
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
      cases Decidable.em (dotF N (cert.U t') (fun x => Zi.phi (s j' x)) ≠ 0) with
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
      cases Decidable.em (dotF N (cert.U t) (fun x => Zi.phi (s j x)) = 0) with
      | inl hz => exact hz
      | inr hnz => simp [hnz] at h2
  rcases hex with ⟨j0, t0_nz, hnz0⟩ | hallz
  · -- Case 1: `s j0` is non-zero in the quotient → lies in some unique bucket `b0`!
    rcases hs_mem j0 with ⟨i0, hi0, hveq0⟩
    rcases hcheck_i i0 hi0 with ⟨_, hzero0, _, _⟩ |
        ⟨_, hb0_lt, ht0_lt, hfirst0, hinv0, hkey0, horth0⟩
    · rw [hveq0] at hnz0; exact hnz0 (hzero0 t0_nz)
    · let b0 := (cert.assign.getD i0 (0, 0, 0)).1 - 1
      let wb0 := cert.bucketDuals.getD b0 (fun _ => 0)
      have horth_all : ∀ j : Fin k, dotF N wb0 (fun x => Zi.phi (s j x)) = 0 := by
        intro j
        rcases hs_mem j with ⟨ij, hij, hveqj⟩
        rw [hveqj]
        rcases hcheck_i ij hij with ⟨_, _, _, hallb⟩ |
            ⟨_, hbj_lt, htj_lt, hfirstj, hinvj, hkeyj, horthj⟩
        · exact hallb b0 hb0_lt
        · -- Both `s j0` and `s j` are non-zero & collinear → equal normalized keys → `bj = b0`!
          have hcol := hcoll j0 j
          rw [hveq0, hveqj] at hcol
          have hnorm := normKey_eq_of_collinear cert.U
            (cands.getD i0 (fun _ => 0)) (cands.getD ij (fun _ => 0))
            (cert.assign.getD i0 (0, 0, 0)).2.2 (cert.assign.getD ij (0, 0, 0)).2.2
            ⟨(cert.assign.getD i0 (0, 0, 0)).2.1, ht0_lt⟩
            ⟨(cert.assign.getD ij (0, 0, 0)).2.1, htj_lt⟩
            hfirst0 (hinv0 ht0_lt) hfirstj (hinvj htj_lt) hcol
          have hlist_eq : cert.bucketKeys.getD b0 [] =
              cert.bucketKeys.getD ((cert.assign.getD ij (0, 0, 0)).1 - 1) [] := by
            rw [← hkey0, ← hkeyj]
            have hmap : ∀ (l : List (Fin q)) (f1 f2 : Fin q → Nat),
                (∀ t, f1 t = f2 t) → l.map f1 = l.map f2 := by
              intro l f1 f2 h; induction l with
              | nil => rfl
              | cons x xs ih => simp [h x, ih]
            exact hmap (List.finRange q) _ _ hnorm
          have hbeq : b0 = (cert.assign.getD ij (0, 0, 0)).1 - 1 :=
            strictlySorted_inj hsort (by omega) (by omega) hlist_eq
          dsimp only [wb0]; rw [hbeq]; exact horthj
      have hres := dual_orthogonal_of_decomp hk s c E O hl1 hdecomp wb0 horth_all
      have hwb0 := (list_all_iff _ _).mp hwb_b b0 (List.mem_range.mpr hb0_lt)
      dsimp only [wb0] at hres
      rw [hres.1, hres.2] at hwb0; cases hwb0
  · -- Case 2: all `s j` are zero in the quotient → all orthogonal to `wZero`!
    have horth_all : ∀ j : Fin k, dotF N cert.wZero (fun x => Zi.phi (s j x)) = 0 := by
      intro j
      rcases hs_mem j with ⟨ij, hij, hveqj⟩
      rw [hveqj]
      rcases hcheck_i ij hij with ⟨_, _, hw0v, _⟩ | ⟨_, _, htj_lt, _, hinvj, _, _⟩
      · exact hw0v
      · -- Contradiction: `s j` has `dotF U t = 0` for all `t`, so `(0 * inv) % P = 1` impossible!
        have hz := hallz j ⟨(cert.assign.getD ij (0, 0, 0)).2.1, htj_lt⟩
        rw [hveqj] at hz
        have h1 := hinvj htj_lt
        rw [hz, Nat.zero_mul] at h1; cases h1
    have hres := dual_orthogonal_of_decomp hk s c E O hl1 hdecomp cert.wZero horth_all
    rw [hres.1, hres.2] at hw0_b; cases hw0_b

/-! ### Fast `O(|C|)` Option-Dual Bucket Checker (Zero Dual Vector on Light Buckets!) -/

/-- Fast allocation-free `dotF` over `Array Nat` matching `sumF` identically by structural recursion. -/
def dotArr (N : Nat) (u v : Array Nat) : Nat :=
  match N with
  | 0 => 0
  | m + 1 => (dotArr m u v + (u.getD m 0 * v.getD m 0) % P) % P

theorem dotArr_eq_dotF (N : Nat) (u v : Array Nat) :
    dotArr N u v = dotF N (fun x => u.getD x.val 0) (fun x => v.getD x.val 0) := by
  induction N with
  | zero => rfl
  | succ m ih =>
    change (dotArr m u v + (u.getD m 0 * v.getD m 0) % P) % P =
           (dotF m (fun x => u.getD x.val 0) (fun x => v.getD x.val 0) + (u.getD m 0 * v.getD m 0) % P) % P
    rw [ih]

/-- Count elements of `List.range n` satisfying `p`. -/
def countRange (n : Nat) (p : Nat → Bool) : Nat :=
  match n with
  | 0 => 0
  | m + 1 => countRange m p + (if p m then 1 else 0)

/-- Pigeonhole on `Fin k → Nat`: an injective map `f : Fin k → Nat` landing in `{i < n | p i = true}`
    implies `k ≤ countRange n p`! -/
theorem card_le_countRange_of_inj {k n : Nat} (p : Nat → Bool)
    (f : Fin k → Nat)
    (hlt : ∀ j : Fin k, f j < n)
    (hp : ∀ j : Fin k, p (f j) = true)
    (hinj : ∀ j1 j2 : Fin k, f j1 = f j2 → j1 = j2) :
    k ≤ countRange n p := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ m => exact False.elim (Nat.not_lt_zero _ (hlt ⟨0, Nat.zero_lt_succ m⟩))
  | succ m ih =>
    unfold countRange
    -- Decide constructively whether some `j0 : Fin k` hits `m`!
    cases hfind : (List.finRange k).find? (fun j => f j == m) with
    | none =>
      -- No `j` hits `m`, so all `f j < m`!
      have hlt' : ∀ j : Fin k, f j < m := by
        intro j
        have hnone : ∀ (l : List (Fin k)), l.find? (fun j => f j == m) = none →
            ∀ x ∈ l, (f x == m) = false := by
          intro l; induction l with
          | nil => intro _ _ hm; cases hm
          | cons hd tl it =>
            intro hc x hx; dsimp only [List.find?] at hc
            cases hhd : (f hd == m) with
            | true => rw [hhd] at hc; cases hc
            | false =>
              rw [hhd] at hc
              cases hx with
              | head => exact hhd
              | tail _ hm => exact it hc x hm
        have hne_b := hnone (List.finRange k) hfind j (List.mem_finRange j)
        have hne : f j ≠ m := fun heq => by rw [heq, nat_beq_self] at hne_b; cases hne_b
        have := hlt j; omega
      have hle := ih f hlt' hp hinj
      omega
    | some j0 =>
      -- `f j0 = m`, so `p m = true`, and skipping `j0` gives an injection `Fin (k - 1) → {i < m | p i}`!
      have hmem : ∀ (l : List (Fin k)) (a : Fin k), l.find? (fun j => f j == m) = some a → (f a == m) = true := by
        intro l a; induction l with
        | nil => intro h; cases h
        | cons hd tl it =>
          intro h; dsimp only [List.find?] at h
          cases hhd : (f hd == m) with
          | true => rw [hhd] at h; injection h with he; subst he; exact hhd
          | false => rw [hhd] at h; exact it h
      have hj0_eq : f j0 = m := of_decide_eq_true (hmem _ _ hfind)
      have hpm : p m = true := by rw [← hj0_eq]; exact hp j0
      simp only [hpm, ↓reduceIte]
      cases k with
      | zero => exact Fin.elim0 j0
      | succ k' =>
        let skip : Fin k' → Fin (k' + 1) := fun j =>
          if j.val < j0.val then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
          else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        have hskip_ne : ∀ j : Fin k', skip j ≠ j0 := by
          intro j heq
          dsimp only [skip] at heq
          cases Decidable.em (j.val < j0.val) with
          | inl h => simp only [h, ↓reduceIte] at heq; have := congrArg Fin.val heq; dsimp only at this; omega
          | inr h => simp only [h, ↓reduceIte] at heq; have := congrArg Fin.val heq; dsimp only at this; omega
        have hskip_inj : ∀ j1 j2 : Fin k', skip j1 = skip j2 → j1 = j2 := by
          intro j1 j2 heq; dsimp only [skip] at heq
          cases Decidable.em (j1.val < j0.val) <;> cases Decidable.em (j2.val < j0.val) <;>
            simp_all only [↓reduceIte] <;>
            (have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega))
        have hle := ih (fun j => f (skip j))
          (fun j => by
            have hltj := hlt (skip j)
            have hne : f (skip j) ≠ m := fun he => hskip_ne j (hinj (skip j) j0 (he.trans hj0_eq.symm))
            omega)
          (fun j => hp (skip j))
          (fun j1 j2 heq => hskip_inj j1 j2 (hinj (skip j1) (skip j2) heq))
        omega

/-- Optimized `DualBucketCert` allowing `none` on light buckets (`zeroCount + bucketCount[b] < k`),
    stored using `Array Nat` for zero-allocation kernel reduction! -/
structure DualBucketCertOpt (N m q : Nat) where
  L : Array (Array Nat)
  U : Array (Array Nat)
  wZero : Array Nat
  bucketKeys : Array (List Nat)
  /-- `some wb` checks dual orthogonality; `none` checks `zeroCount + bucketCount[b] < m + 1`! -/
  bucketDuals : Array (Option (Array Nat))
  /-- Per candidate `i`: `(0, 0, 0)` if zero-quotient; `(b + 1, t0, inv)` otherwise. -/
  assign : Array (Nat × Nat × Nat)

def checkDualBucketCertOpt {N m q : Nat}
    (B : Array (Array Nat)) (EF OF : Array Nat)
    (cands : Array (Array Nat)) (cert : DualBucketCertOpt N m q) : Bool :=
  let zeroCnt := countRange cands.size (fun i => (cert.assign.getD i (0, 0, 0)).1 == 0)
  (B.size == m) && (cert.L.size == m) && (cert.U.size == q) &&
  -- 1. `L · B == I_m` and `U · B == 0`
  ((List.range m).all fun i1 =>
    (List.range m).all fun i2 =>
      dotArr N (cert.L.getD i1 #[]) (B.getD i2 #[]) == (if i1 == i2 then 1 else 0)) &&
  ((List.range q).all fun t =>
    (List.range m).all fun i =>
      dotArr N (cert.U.getD t #[]) (B.getD i #[]) == 0) &&
  -- 2. `bucketKeys` strictly sorted & matching size with `bucketDuals`
  (cert.bucketKeys.size == cert.bucketDuals.size) &&
  (cert.assign.size == cands.size) &&
  strictlySorted cert.bucketKeys &&
  -- 3. `wZero` non-orthogonal to `(EF, OF)`, and every `bucketDuals[b]` either non-orth or light (`< m + 1`)
  ((dotArr N cert.wZero EF != 0) || (dotArr N cert.wZero OF != 0)) &&
  ((List.range cert.bucketDuals.size).all fun b =>
    match cert.bucketDuals.getD b none with
    | some wb => (dotArr N wb EF != 0) || (dotArr N wb OF != 0)
    | none =>
      let bCnt := countRange cands.size (fun i => (cert.assign.getD i (0, 0, 0)).1 == b + 1)
      decide (zeroCnt + bCnt < m + 1)) &&
  -- 4. Every candidate `i < cands.size` obeys its bucket assignment
  ((List.range cands.size).all fun i =>
    let v := cands.getD i #[]
    let (bid, t0, inv) := cert.assign.getD i (0, 0, 0)
    if bid == 0 then
      ((List.range q).all fun t => dotArr N (cert.U.getD t #[]) v == 0) &&
      (dotArr N cert.wZero v == 0) &&
      ((List.range cert.bucketDuals.size).all fun b =>
        match cert.bucketDuals.getD b none with
        | some wb => dotArr N wb v == 0
        | none => true)
    else
      let b := bid - 1
      (b < cert.bucketDuals.size) &&
      (t0 < q) &&
      ((List.range t0).all fun t => dotArr N (cert.U.getD t #[]) v == 0) &&
      ((dotArr N (cert.U.getD t0 #[]) v * inv) % P == 1) &&
      (((List.range q).map fun t => (dotArr N (cert.U.getD t #[]) v * inv) % P) == cert.bucketKeys.getD b []) &&
      (match cert.bucketDuals.getD b none with
       | some wb => dotArr N wb v == 0
       | none => true))

/-- **Master `O(|C|)` Option-Dual Soundness Theorem (Zero Dual Vectors on Light Buckets!):**
    If `checkDualBucketCertOpt B EF OF cands cert = true`, then NO `k`-term stabilizer
    decomposition (`k ≤ 5`, `m + 1 = k`) with pairwise-distinct candidate indices in `cands`
    exists over ANY `Cyclo8Ring R`! -/
theorem checkDualBucketCertOpt_sound {R : Type} [Cyclo8Ring R]
    {N k m q : Nat} (hk : k ≤ 5) (hmk : m + 1 = k)
    (s : Fin k → Fin N → Zi) (c : Fin k → R) (E O : Fin N → Zi)
    (hl1 : ∀ j x, Zi.l1 (s j x) ≤ 1)
    (hdecomp : ∀ x : Fin N,
      sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (s j x))) =
      Cyclo8Ring.add (Cyclo8Ring.ofZi (E x)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (O x))))
    (B : Array (Array Nat)) (EF OF : Array Nat)
    (hEF : ∀ x : Fin N, EF.getD x.val 0 = Zi.phi (E x))
    (hOF : ∀ x : Fin N, OF.getD x.val 0 = Zi.phi (O x))
    (hB_orth : ∀ w : Fin N → Nat, (∀ j : Fin k, dotF N w (fun x => Zi.phi (s j x)) = 0) →
      ∀ i : Fin m, dotF N w (fun x => (B.getD i.val #[]).getD x.val 0) = 0)
    (cands : Array (Array Nat))
    (idx : Fin k → Nat)
    (hidx_lt : ∀ j : Fin k, idx j < cands.size)
    (hidx_inj : ∀ j1 j2 : Fin k, idx j1 = idx j2 → j1 = j2)
    (hs_mem : ∀ j : Fin k, ∀ x : Fin N, Zi.phi (s j x) = (cands.getD (idx j) #[]).getD x.val 0)
    (cert : DualBucketCertOpt N m q)
    (hcheck : checkDualBucketCertOpt B EF OF cands cert = true) :
    False := by
  unfold checkDualBucketCertOpt at hcheck
  simp only [Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hLB_b⟩, hUB_b⟩, hsz_b⟩, _⟩, hsort⟩, hw0_b⟩, hwb_b⟩, hcands_b⟩
  let toF : Array Nat → Fin N → Nat := fun arr x => arr.getD x.val 0
  have hdot : ∀ u v : Array Nat, dotArr N u v = dotF N (toF u) (toF v) := dotArr_eq_dotF N
  let BF : Fin m → Fin N → Nat := fun i => toF (B.getD i.val #[])
  let LF : Fin m → Fin N → Nat := fun i => toF (cert.L.getD i.val #[])
  let UF : Fin q → Fin N → Nat := fun t => toF (cert.U.getD t.val #[])
  have hLB : ∀ i1 i2 : Fin m, dotF N (LF i1) (BF i2) = if i1 = i2 then 1 else 0 := by
    intro i1 i2
    have h1 := (list_all_iff _ _).mp hLB_b i1.val (List.mem_range.mpr i1.isLt)
    have h2 := (list_all_iff _ _).mp h1 i2.val (List.mem_range.mpr i2.isLt)
    have h3 := of_decide_eq_true h2
    rw [hdot] at h3
    cases Decidable.em (i1 = i2) with
    | inl he => subst he; simp only [nat_beq_self, ↓reduceIte] at h3 ⊢; exact h3
    | inr hne =>
      have hne' : ¬(i1.val = i2.val) := fun h => hne (Fin.ext h)
      have hbeq : (i1.val == i2.val) = false := by
        cases hc : (i1.val == i2.val) with | false => rfl | true => exact False.elim (hne' (of_decide_eq_true hc))
      simp only [hne, hbeq, Bool.false_eq_true, ↓reduceIte] at h3 ⊢; exact h3
  have hUB : ∀ t : Fin q, ∀ i : Fin m, dotF N (UF t) (BF i) = 0 := by
    intro t i
    have h1 := (list_all_iff _ _).mp hUB_b t.val (List.mem_range.mpr t.isLt)
    have h2 := (list_all_iff _ _).mp h1 i.val (List.mem_range.mpr i.isLt)
    have h3 := of_decide_eq_true h2
    rw [hdot] at h3; exact h3
  have hsz : cert.bucketKeys.size = cert.bucketDuals.size := of_decide_eq_true hsz_b
  have hcoll := quotient_collinear_of_decomp hk hmk s c E O hl1 hdecomp BF hB_orth LF hLB UF hUB
  have hEF_eq : toF EF = fun x => Zi.phi (E x) := funext hEF
  have hOF_eq : toF OF = fun x => Zi.phi (O x) := funext hOF
  have hSF_eq : ∀ j : Fin k, (fun x => Zi.phi (s j x)) = toF (cands.getD (idx j) #[]) :=
    fun j => funext (hs_mem j)
  -- Per-candidate properties extracted from `hcands_b`
  have hcheck_i : ∀ i, i < cands.size →
      let v := cands.getD i #[]
      let p := cert.assign.getD i (0, 0, 0)
      (p.1 = 0 ∧ (∀ t : Fin q, dotF N (UF t) (toF v) = 0) ∧
        dotF N (toF cert.wZero) (toF v) = 0 ∧
        (∀ b, b < cert.bucketDuals.size → ∀ wb, cert.bucketDuals.getD b none = some wb →
          dotF N (toF wb) (toF v) = 0)) ∨
      (p.1 ≠ 0 ∧ p.1 - 1 < cert.bucketDuals.size ∧ p.2.1 < q ∧
        (∀ t : Fin q, t.val < p.2.1 → dotF N (UF t) (toF v) = 0) ∧
        (∀ h : p.2.1 < q, (dotF N (UF ⟨p.2.1, h⟩) (toF v) * p.2.2) % P = 1) ∧
        ((List.range q).map fun t => (dotArr N (cert.U.getD t #[]) v * p.2.2) % P) =
          cert.bucketKeys.getD (p.1 - 1) [] ∧
        (∀ wb, cert.bucketDuals.getD (p.1 - 1) none = some wb → dotF N (toF wb) (toF v) = 0)) := by
    intro i hi
    have hci := (list_all_iff _ _).mp hcands_b i (List.mem_range.mpr hi)
    dsimp only at hci ⊢
    rcases hp : cert.assign.getD i (0, 0, 0) with ⟨bid, t0, inv⟩
    have hp' : (if h : i < cert.assign.size then cert.assign.getInternal i h else (0, 0, 0)) = (bid, t0, inv) := hp
    rw [hp'] at hci; dsimp only at hci ⊢
    cases hbid : (bid == 0) with
    | true =>
      simp only [hbid, ↓reduceIte, Bool.and_eq_true] at hci
      left
      refine ⟨of_decide_eq_true hbid, ?_, ?_, ?_⟩
      · intro t
        have h := of_decide_eq_true ((list_all_iff _ _).mp hci.1.1 t.val (List.mem_range.mpr t.isLt))
        rw [hdot] at h; exact h
      · have h := of_decide_eq_true hci.1.2; rw [hdot] at h; exact h
      · intro b hb wb hwb
        have h := (list_all_iff _ _).mp hci.2 b (List.mem_range.mpr hb)
        rw [hwb] at h; have h' := of_decide_eq_true h; rw [hdot] at h'; exact h'
    | false =>
      simp only [hbid, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hci
      rcases hci with ⟨⟨⟨⟨⟨hb_lt, ht0_lt⟩, hfirst⟩, hinv⟩, hkey⟩, horth⟩
      have hb_lt' : bid - 1 < cert.bucketDuals.size := of_decide_eq_true hb_lt
      have ht0_lt' : t0 < q := of_decide_eq_true ht0_lt
      have hbid_ne : bid ≠ 0 := fun h0 => by rw [h0] at hbid; cases hbid
      right
      refine ⟨hbid_ne, hb_lt', ht0_lt', ?_, ?_, beq_iff_eq.mp hkey, ?_⟩
      · intro t ht
        have h := of_decide_eq_true ((list_all_iff _ _).mp hfirst t.val (List.mem_range.mpr ht))
        rw [hdot] at h; exact h
      · intro _; have h := of_decide_eq_true hinv; rw [hdot] at h; exact h
      · intro wb hwb; rw [hwb] at horth; have h := of_decide_eq_true horth; rw [hdot] at h; exact h
  -- Decide constructively whether some `j0 : Fin k` is non-zero in the quotient!
  have hex : (∃ j : Fin k, ∃ t : Fin q, dotF N (UF t) (fun x => Zi.phi (s j x)) ≠ 0) ∨
             (∀ j : Fin k, ∀ t : Fin q, dotF N (UF t) (fun x => Zi.phi (s j x)) = 0) := by
    cases hf : (List.finRange k).findSome? (fun j =>
      (List.finRange q).findSome? (fun t =>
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
    rcases hcheck_i (idx j0) (hidx_lt j0) with ⟨_, hzero0, _, _⟩ |
        ⟨hbid0_ne, hb0_lt, ht0_lt, hfirst0, hinv0, hkey0, horth0⟩
    · rw [hSF_eq j0] at hnz0; exact hnz0 (hzero0 t0_nz)
    · let b0 := (cert.assign.getD (idx j0) (0, 0, 0)).1 - 1
      -- Show EVERY `j : Fin k` has `assign[idx j].1 = 0 ∨ assign[idx j].1 = b0 + 1`!
      have hall_in_b0 : ∀ j : Fin k,
          (cert.assign.getD (idx j) (0, 0, 0)).1 = 0 ∨
          (cert.assign.getD (idx j) (0, 0, 0)).1 = b0 + 1 := by
        intro j
        rcases hcheck_i (idx j) (hidx_lt j) with ⟨h0, _, _, _⟩ |
            ⟨hbidj_ne, hbj_lt, htj_lt, hfirstj, hinvj, hkeyj, _⟩
        · exact Or.inl h0
        · right
          have hcol := hcoll j0 j
          rw [hSF_eq j0, hSF_eq j] at hcol
          have hnorm := normKey_eq_of_collinear UF
            (toF (cands.getD (idx j0) #[])) (toF (cands.getD (idx j) #[]))
            (cert.assign.getD (idx j0) (0, 0, 0)).2.2 (cert.assign.getD (idx j) (0, 0, 0)).2.2
            ⟨(cert.assign.getD (idx j0) (0, 0, 0)).2.1, ht0_lt⟩
            ⟨(cert.assign.getD (idx j) (0, 0, 0)).2.1, htj_lt⟩
            hfirst0 (hinv0 ht0_lt) hfirstj (hinvj htj_lt) hcol
          have hlist_eq : cert.bucketKeys.getD b0 [] =
              cert.bucketKeys.getD ((cert.assign.getD (idx j) (0, 0, 0)).1 - 1) [] := by
            rw [← hkey0, ← hkeyj]
            have hmap : ∀ (l : List Nat) (f1 f2 : Nat → Nat),
                (∀ t ∈ l, f1 t = f2 t) → l.map f1 = l.map f2 := by
              intro l f1 f2 h; induction l with
              | nil => rfl
              | cons x xs ih =>
                simp only [List.map_cons, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]
            apply hmap (List.range q); intro t ht
            have ht' : t < q := List.mem_range.mp ht
            rw [hdot, hdot]
            exact hnorm ⟨t, ht'⟩
          have hbeq : b0 = (cert.assign.getD (idx j) (0, 0, 0)).1 - 1 :=
            strictlySorted_inj hsort (by omega) (by omega) hlist_eq
          omega
      have hwb0_check := (list_all_iff _ _).mp hwb_b b0 (List.mem_range.mpr hb0_lt)
      cases hopt : cert.bucketDuals.getD b0 none with
      | some wb =>
        rw [hopt] at hwb0_check; dsimp only at hwb0_check
        have horth_all : ∀ j : Fin k, dotF N (toF wb) (fun x => Zi.phi (s j x)) = 0 := by
          intro j; rw [hSF_eq j]
          rcases hcheck_i (idx j) (hidx_lt j) with ⟨_, _, _, hallb⟩ | ⟨hbidj_ne, _, _, _, _, _, horthj⟩
          · exact hallb b0 hb0_lt wb hopt
          · rcases hall_in_b0 j with h0 | hb1
            · exact False.elim (hbidj_ne h0)
            · have hsub : (cert.assign.getD (idx j) (0, 0, 0)).1 - 1 = b0 := by omega
              rw [hsub] at horthj; exact horthj wb hopt
        have hres := dual_orthogonal_of_decomp hk s c E O hl1 hdecomp (toF wb) horth_all
        rw [hdot, hdot, hEF_eq, hOF_eq, hres.1, hres.2] at hwb0_check; cases hwb0_check
      | none =>
        -- Light bucket: `zeroCnt + bCnt < m + 1 = k`, contradicting injectivity of `idx : Fin k → Nat`!
        rw [hopt] at hwb0_check; dsimp only at hwb0_check
        have hlt_cnt : countRange cands.size (fun i => (cert.assign.getD i (0, 0, 0)).1 == 0) +
            countRange cands.size (fun i => (cert.assign.getD i (0, 0, 0)).1 == b0 + 1) < m + 1 :=
          of_decide_eq_true hwb0_check
        have hcount_or : ∀ (n : Nat) (p1 p2 : Nat → Bool),
            countRange n (fun i => p1 i || p2 i) ≤ countRange n p1 + countRange n p2 := by
          intro n p1 p2; induction n with
          | zero => exact Nat.zero_le _
          | succ t it => unfold countRange; cases p1 t <;> cases p2 t <;> simp <;> omega
        have hle_or := card_le_countRange_of_inj
          (fun i => ((cert.assign.getD i (0, 0, 0)).1 == 0) || ((cert.assign.getD i (0, 0, 0)).1 == b0 + 1))
          idx hidx_lt
          (fun j => by
            rcases hall_in_b0 j with h0 | hb1
            · rw [h0]; rfl
            · rw [hb1]; simp only [nat_beq_self, Bool.or_true])
          hidx_inj
        have hsum := hcount_or cands.size
          (fun i => (cert.assign.getD i (0, 0, 0)).1 == 0)
          (fun i => (cert.assign.getD i (0, 0, 0)).1 == b0 + 1)
        omega
  · -- Case 2: all `s j` are zero in the quotient → all orthogonal to `wZero`!
    have horth_all : ∀ j : Fin k, dotF N (toF cert.wZero) (fun x => Zi.phi (s j x)) = 0 := by
      intro j; rw [hSF_eq j]
      rcases hcheck_i (idx j) (hidx_lt j) with ⟨_, _, hw0v, _⟩ | ⟨_, _, htj_lt, _, hinvj, _, _⟩
      · exact hw0v
      · have hz := hallz j ⟨(cert.assign.getD (idx j) (0, 0, 0)).2.1, htj_lt⟩
        rw [hSF_eq j] at hz
        have h1 := hinvj htj_lt
        rw [hz, Nat.zero_mul] at h1; cases h1
    have hres := dual_orthogonal_of_decomp hk s c E O hl1 hdecomp (toF cert.wZero) horth_all
    rw [hdot, hdot, hEF_eq, hOF_eq, hres.1, hres.2] at hw0_b; cases hw0_b

end Wirkung.ExactStabilizerRankT5T6.LinearBucket
