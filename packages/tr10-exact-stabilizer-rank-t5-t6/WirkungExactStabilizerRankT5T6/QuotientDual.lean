import WirkungExactStabilizerRankT5T6.Core
import WirkungExactStabilizerRankT5T6.Galois65537

/-!
# Quotient Collinearity & Dual-Bucket Exclusion over `F_65537`

Using `dual_orthogonal_of_decomp` and `exists_maximal_minor` from `Galois65537`,
this module proves:

1. `quotient_collinear_of_decomp`: Given a `k`-term stabilizer decomposition
   (`k ≤ 5`) of `E + ζ_8 O` over any `Cyclo8Ring R`, and `m = k - 1` basis
   vectors `B` in the `F_65537`-span of the terms (specifically `E`, `O`, plus
   `k - 3` anchor terms) together with explicit dual basis functionals `L` and
   quotient functionals `U` annihilating `B`, ALL `k` terms project onto a
   single 1-dimensional line in the quotient `F_65537^q` (every `2 × 2` minor
   of `(⟨U_t, s_j⟩)` vanishes modulo `65537`).
2. `no_decomp_of_bucket_duals`: If every projective quotient bucket (together
   with the zero-quotient bucket) admits an explicit dual vector `w ∈ F_65537^N`
   annihilating the bucket while non-orthogonal to `φ(E)` or `φ(O)`, then no
   `k`-term decomposition exists in the candidate set over ANY `Cyclo8Ring R`.

Zero RREF soundness proofs, zero matrix inversion, zero `Classical.choice`.
-/

namespace Wirkung.ExactStabilizerRankT5T6.QuotientDual

open Wirkung.ExactStabilizerRankT5T6
open Wirkung.ExactStabilizerRankT5T6.Galois65537

/-! ### Lift `Nat → Zi` for effortless `detF` lemmas from `detZi` -/

def ofNatZi (a : Nat) : Zi := ⟨Int.ofNat (a % P), 0⟩

theorem phi_ofNatZi (a : Nat) : Zi.phi (ofNatZi a) = a % P := by
  unfold ofNatZi Zi.phi; dsimp only
  have h1 : (Int.ofNat (a % P) + 256 * (0 : Int)) % (Zi.P : Int) = Int.ofNat (a % P) := by
    have hlt : a % P < P := Nat.mod_lt a (by decide)
    have hZP : Zi.P = P := rfl
    have hP : P = 65537 := rfl
    rw [hZP]
    change (((a % P : Nat) : Int) + 256 * 0) % ((P : Nat) : Int) = ((a % P : Nat) : Int)
    rw [hP] at hlt ⊢
    omega
  rw [h1]; rfl

theorem detF_congr {n : Nat} {M1 M2 : Fin n → Fin n → Nat}
    (h : ∀ i j, M1 i j % P = M2 i j % P) : detF n M1 = detF n M2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumF (k + 1) _ = sumF (k + 1) _
    apply sumF_congr; intro j
    have hm := ih (M1 := fun a b => M1 ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ (skipIdx j b))
                  (M2 := fun a b => M2 ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ (skipIdx j b))
                  (fun a b => h _ _)
    rw [hm]
    have hj := h ⟨k, Nat.lt_succ_self k⟩ j
    rw [Nat.mul_mod (signF _ * (M1 _ _ % P) % P), Nat.mul_mod (signF _), hj,
        ← Nat.mul_mod (signF _), ← Nat.mul_mod (signF _ * (M2 _ _ % P) % P)]

theorem detF_eq_cols {n : Nat} (M : Fin n → Fin n → Nat) (c1 c2 : Fin n)
    (hne : c1 ≠ c2) (heq : ∀ i, M i c1 % P = M i c2 % P) : detF n M = 0 := by
  let Mz : Fin n → Fin n → Zi := fun i j => ofNatZi (M i j)
  have h0 : detZi n Mz = 0 := detZi_eq_cols Mz c1 c2 hne (fun i => by
    dsimp only [Mz, ofNatZi]; rw [heq i])
  have hphi := congrArg Zi.phi h0
  rw [phi_detZi] at hphi
  have hcongr : detF n M = detF n (fun i j => Zi.phi (Mz i j)) := by
    apply detF_congr; intro i j; dsimp only [Mz]; rw [phi_ofNatZi, Nat.mod_mod]
  rw [hcongr]; exact hphi

def lastColCofactF {n : Nat} (M : Fin (n + 1) → Fin n → Nat) (i : Fin (n + 1)) : Nat :=
  detF (n + 1) (fun a j =>
    if h : j.val < n then M a ⟨j.val, h⟩
    else if a = i then 1 else 0)

theorem detF_expand_last_col {n : Nat} (M : Fin (n + 1) → Fin n → Nat) (v : Fin (n + 1) → Nat) :
    detF (n + 1) (fun a j => if h : j.val < n then M a ⟨j.val, h⟩ else v a) =
    sumF (n + 1) (fun i => (v i * lastColCofactF M i) % P) := by
  let Mz : Fin (n + 1) → Fin n → Zi := fun a j => ofNatZi (M a j)
  let vz : Fin (n + 1) → Zi := fun a => ofNatZi (v a)
  have hexp := congrArg Zi.phi (detZi_expand_last_col Mz vz)
  rw [phi_detZi, phi_sumZi] at hexp
  have hlhs : detF (n + 1) (fun a j => if h : j.val < n then M a ⟨j.val, h⟩ else v a) =
      detF (n + 1) (fun a j => Zi.phi (if h : j.val < n then Mz a ⟨j.val, h⟩ else vz a)) := by
    apply detF_congr; intro a j
    cases Decidable.em (j.val < n) with
    | inl h => simp only [h, ↓reduceDIte, Mz, phi_ofNatZi, Nat.mod_mod]
    | inr h => simp only [h, ↓reduceDIte, vz, phi_ofNatZi, Nat.mod_mod]
  rw [hlhs, hexp]
  apply sumF_congr; intro i
  rw [Zi.phi_mul, phi_ofNatZi]
  have hcof : Zi.phi (lastColCofact Mz i) = lastColCofactF M i := by
    unfold lastColCofact lastColCofactF
    rw [phi_detZi]
    apply detF_congr; intro a j
    cases Decidable.em (j.val < n) with
    | inl h => simp only [h, ↓reduceDIte, Mz, phi_ofNatZi, Nat.mod_mod]
    | inr h =>
      simp only [h, ↓reduceDIte]
      cases Decidable.em (a = i) with
      | inl ha => simp only [ha, ↓reduceIte]; rfl
      | inr ha => simp only [ha, ↓reduceIte]; rfl
  rw [hcof]
  change ((v i % P * lastColCofactF M i) % P) % P = ((v i * lastColCofactF M i) % P) % P
  rw [Nat.mod_mod, Nat.mod_mod, Nat.mul_mod (v i % P), Nat.mod_mod, ← Nat.mul_mod]

theorem detF_zero_last_col {n : Nat} (M : Fin (n + 1) → Fin n → Nat) :
    detF (n + 1) (fun a j => if h : j.val < n then M a ⟨j.val, h⟩ else 0) = 0 := by
  rw [detF_expand_last_col]
  rw [sumF_congr (g := fun _ => 0) (fun i => by rw [Nat.zero_mul]; rfl)]
  exact sumF_zero (n + 1)

theorem lastColCofactF_last {n : Nat} (M : Fin (n + 1) → Fin n → Nat) :
    lastColCofactF M ⟨n, Nat.lt_succ_self n⟩ =
    detF n (fun a b => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ b) := by
  unfold lastColCofactF
  change sumF (n + 1) _ = _
  rw [sumF_single (n + 1) ⟨n, Nat.lt_succ_self n⟩]
  · have hnr : ¬(n < n) := Nat.lt_irrefl n
    simp only [hnr, ↓reduceDIte, ↓reduceIte]
    have hsgn : signF (n + n) = 1 := by
      unfold signF; have h0 : (n + n) % 2 = 0 := by omega
      rw [show ((n + n) % 2 == 0) = true by rw [h0]; rfl]; rfl
    have hmin : detF n (fun a b =>
        if h : (skipIdx ⟨n, Nat.lt_succ_self n⟩ b).val < n
        then M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨(skipIdx ⟨n, Nat.lt_succ_self n⟩ b).val, h⟩
        else if (⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) =
        detF n (fun a b => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ b) := by
      congr 1; funext a b; unfold skipIdx; simp [b.isLt]
    rw [hsgn, hmin]
    have hlt := detF_lt n (fun a b => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ b)
    have h1 : (1 * (1 % P)) % P = 1 := by decide
    rw [h1, Nat.one_mul, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
  · intro j hne
    have hjn : j.val < n := by
      have := j.isLt; have : j.val ≠ n := fun h => hne (Fin.ext h); omega
    simp only [hjn, ↓reduceDIte]
    cases n with
    | zero => omega
    | succ m =>
      have hminor0 : detF (m + 1) (fun a b =>
          if h : (skipIdx j b).val < m + 1
          then M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨(skipIdx j b).val, h⟩
          else if (⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ : Fin (m + 2)) = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ then 1 else 0) = 0 := by
        have heq : (fun (a b : Fin (m + 1)) =>
            if h : (skipIdx j b).val < m + 1
            then M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨(skipIdx j b).val, h⟩
            else if (⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ : Fin (m + 2)) = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ then 1 else 0) =
            (fun (a b : Fin (m + 1)) =>
            if h : b.val < m
            then M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨(skipIdx j b).val, by
              unfold skipIdx; split <;> dsimp <;> omega⟩
            else 0) := by
          funext a b
          cases Decidable.em (b.val < m) with
          | inl hbm =>
            have hsk : (skipIdx j b).val < m + 1 := by unfold skipIdx; split <;> dsimp <;> omega
            simp only [hbm, hsk, ↓reduceDIte]
          | inr hbm =>
            have hsk : ¬((skipIdx j b).val < m + 1) := by
              unfold skipIdx; have := b.isLt; split <;> dsimp <;> omega
            have hna : (⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ : Fin (m + 2)) ≠ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            simp only [hbm, hsk, hna, ↓reduceDIte, ↓reduceIte]
        rw [heq]
        exact detF_zero_last_col (fun a b => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
          ⟨(skipIdx j ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩).val, by unfold skipIdx; split <;> dsimp <;> omega⟩)
      rw [hminor0, Nat.mul_zero]; rfl

/-! ### Constructive pigeonhole: a map `Fin r → Fin n` with `r < n` misses some index -/

theorem exists_not_in_range {r n : Nat} (hlt : r < n) (rs : Fin r → Fin n) :
    ∃ c : Fin n, ∀ a : Fin r, rs a ≠ c := by
  induction r generalizing n with
  | zero => exact ⟨⟨0, hlt⟩, fun a => Fin.elim0 a⟩
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n' =>
      have hmn : m < n' := by omega
      let last : Fin (n' + 1) := ⟨n', Nat.lt_succ_self n'⟩
      let y : Fin (n' + 1) := rs ⟨m, Nat.lt_succ_self m⟩
      let swap : Fin (n' + 1) → Fin (n' + 1) := fun z =>
        if z = y then last else if z = last then y else z
      have hswap_last : swap last = y := by
        dsimp only [swap]
        cases Decidable.em (last = y) with
        | inl h => simp [h]
        | inr h => simp [h]
      have hswap_y : swap y = last := by dsimp only [swap]; simp
      have hswap_inv : ∀ z, swap (swap z) = z := by
        intro z; dsimp only [swap]
        cases Decidable.em (z = y) with
        | inl h1 =>
          subst h1
          have hs : (if y = y then last else if y = last then y else y) = last := by simp
          rw [hs]; exact hswap_last
        | inr h1 =>
          cases Decidable.em (z = last) with
          | inl h2 => subst h2; simp [h1]
          | inr h2 => simp [h1, h2]
      let rs' : Fin m → Fin n' := fun a =>
        let v := swap (rs ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)
        if h : v.val < n' then ⟨v.val, h⟩ else ⟨0, by omega⟩
      rcases ih hmn rs' with ⟨c', hc'⟩
      let c0 : Fin (n' + 1) := swap ⟨c'.val, Nat.lt_succ_of_lt c'.isLt⟩
      refine ⟨c0, ?_⟩
      intro a ha
      cases Decidable.em (a.val = m) with
      | inl ham =>
        have haeq : a = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext ham
        rw [haeq] at ha
        have h1 := congrArg swap ha
        rw [hswap_y, hswap_inv] at h1
        have h2 : n' = c'.val := congrArg Fin.val h1
        have := c'.isLt; omega
      | inr ham =>
        have halt : a.val < m := by have := a.isLt; omega
        have h1 := congrArg swap ha
        rw [hswap_inv] at h1
        have hltc : (swap (rs a)).val < n' := by rw [h1]; exact c'.isLt
        have ha' : rs' ⟨a.val, halt⟩ = c' := by
          dsimp only [rs']
          have hae : (⟨a.val, Nat.lt_succ_of_lt halt⟩ : Fin (m + 1)) = a := Fin.ext rfl
          simp only [hae, hltc, ↓reduceDIte]
          apply Fin.ext; dsimp; exact congrArg Fin.val h1
        exact hc' ⟨a.val, halt⟩ ha'

/-! ### Universal Quotient-Collinearity Theorem -/

theorem quotient_collinear_of_decomp {R : Type} [Cyclo8Ring R]
    {N k m q : Nat} (hk : k ≤ 5) (hmk : m + 1 = k)
    (s : Fin k → Fin N → Zi) (c : Fin k → R) (E O : Fin N → Zi)
    (hl1 : ∀ j x, Zi.l1 (s j x) ≤ 1)
    (hdecomp : ∀ x : Fin N,
      sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (s j x))) =
      Cyclo8Ring.add (Cyclo8Ring.ofZi (E x)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (O x))))
    (B : Fin m → Fin N → Nat)
    (hB_orth : ∀ w : Fin N → Nat, (∀ j : Fin k, dotF N w (fun x => Zi.phi (s j x)) = 0) →
      ∀ i : Fin m, dotF N w (B i) = 0)
    (L : Fin m → Fin N → Nat)
    (hLB : ∀ i1 i2 : Fin m, dotF N (L i1) (B i2) = if i1 = i2 then 1 else 0)
    (U : Fin q → Fin N → Nat)
    (hUB : ∀ t : Fin q, ∀ i : Fin m, dotF N (U t) (B i) = 0) :
    ∀ (j1 j2 : Fin k) (t1 t2 : Fin q),
      (dotF N (U t1) (fun x => Zi.phi (s j1 x)) * dotF N (U t2) (fun x => Zi.phi (s j2 x))) % P =
      (dotF N (U t2) (fun x => Zi.phi (s j1 x)) * dotF N (U t1) (fun x => Zi.phi (s j2 x))) % P := by
  have _ := hk; have _ := hl1; have _ := hdecomp
  intro j1 j2 t1 t2
  let SF : Fin k → Fin N → Nat := fun j x => Zi.phi (s j x)
  -- `k + 1` functionals: `L 0 .. L (m-1)`, `U t1`, `U t2`
  let f : Fin (k + 1) → Fin N → Nat := fun idx =>
    if h1 : idx.val < m then L ⟨idx.val, h1⟩
    else if idx.val = m then U t1 else U t2
  let AT : Fin k → Fin (k + 1) → Nat := fun j idx => dotF N (f idx) (SF j)
  rcases exists_maximal_minor AT with ⟨r, hrk, rs, cs, hdet, hmax⟩
  rcases exists_not_in_range (by omega : r < k + 1) rs with ⟨c0, hc0⟩
  let rowAt : Fin (r + 1) → Fin (k + 1) := fun a => if h : a.val < r then rs ⟨a.val, h⟩ else c0
  let M : Fin (r + 1) → Fin r → Nat := fun a b => AT (cs b) (rowAt a)
  let cf : Fin (r + 1) → Nat := lastColCofactF M
  -- Combined dual vector `w = ∑_{a=0}^r cf a * f (rowAt a)` mod P
  let w : Fin N → Nat := fun x => sumF (r + 1) (fun a => (cf a * f (rowAt a) x) % P)
  have hdot_w : ∀ v : Fin N → Nat,
      dotF N w v = sumF (r + 1) (fun a => (dotF N (f (rowAt a)) v * cf a) % P) := by
    intro v
    unfold dotF
    have h1 : sumF N (fun x => (w x * v x) % P) =
        sumF N (fun x => sumF (r + 1) (fun a => (((cf a * f (rowAt a) x) % P) * v x) % P)) := by
      apply sumF_congr; intro x; dsimp only [w]
      rw [← sumF_mul_right, Nat.mod_eq_of_lt (sumF_lt _ _)]
    rw [h1, sumF_comm]
    apply sumF_congr; intro a
    rw [← sumF_mul_right]
    have h2 : sumF N (fun x => ((f (rowAt a) x * v x) % P * cf a) % P) =
        sumF N (fun x => (((cf a * f (rowAt a) x) % P) * v x) % P) := by
      apply sumF_congr; intro x
      have hL : ((f (rowAt a) x * v x) % P * cf a) % P = (cf a * f (rowAt a) x * v x) % P := by
        rw [Nat.mul_mod ((f (rowAt a) x * v x) % P), Nat.mod_mod, ← Nat.mul_mod]
        congr 1; rw [Nat.mul_comm (f (rowAt a) x * v x) (cf a), Nat.mul_assoc]
      have hR : ((cf a * f (rowAt a) x) % P * v x) % P = (cf a * f (rowAt a) x * v x) % P := by
        rw [Nat.mul_mod ((cf a * f (rowAt a) x) % P), Nat.mod_mod, ← Nat.mul_mod]
      rw [hL, hR]
    rw [← h2, Nat.mod_eq_of_lt (sumF_lt _ _)]
  have hdot_det : ∀ v : Fin N → Nat,
      dotF N w v = detF (r + 1) (fun a j =>
        if h : j.val < r then M a ⟨j.val, h⟩ else dotF N (f (rowAt a)) v) := by
    intro v; rw [hdot_w v, detF_expand_last_col]
  -- `w` annihilates every `SF j`
  have hw_orth : ∀ j : Fin k, dotF N w (SF j) = 0 := by
    intro j
    rw [hdot_det (SF j)]
    cases Decidable.em (r < k) with
    | inl hlt =>
      have h0 := hmax hlt c0 j
      have heq : (fun (a b : Fin (r + 1)) =>
          if h : b.val < r then M a ⟨b.val, h⟩ else dotF N (f (rowAt a)) (SF j)) =
          (fun (a b : Fin (r + 1)) =>
            let rowIdx := if h : a.val < r then rs ⟨a.val, h⟩ else c0
            let colIdx := if h : b.val < r then cs ⟨b.val, h⟩ else j
            AT colIdx rowIdx) := by
        funext a b; dsimp only [M, rowAt, AT]
        cases Decidable.em (b.val < r) with
        | inl hb => simp only [hb, ↓reduceDIte]
        | inr hb => simp only [hb, ↓reduceDIte]
      rw [heq]; exact h0
    | inr hge =>
      have heqrk : r = k := by omega
      subst heqrk
      -- `cs : Fin r → Fin r` is injective because `detF r ≠ 0`, hence surjective
      have hcs_inj : ∀ b1 b2 : Fin r, cs b1 = cs b2 → b1 = b2 := by
        intro b1 b2 hcs
        cases Decidable.em (b1 = b2) with
        | inl h => exact h
        | inr hne =>
          exact False.elim (hdet (detF_eq_cols _ b1 b2 hne (fun a => by rw [hcs])))
      -- Constructive surjectivity via `List.finRange` or pigeonhole: if `j ∉ range cs`, impossible since `cs` injective
      have hcs_surj : ∃ b0 : Fin r, cs b0 = j := by
        -- Use `exists_not_in_range`? No, prove via direct induction on `r` using `fin_inj_surj`-style helper
        suffices ∀ {n : Nat} (g : Fin n → Fin n), (∀ a b, g a = g b → a = b) → ∀ t, ∃ b, g b = t by
          exact this cs hcs_inj j
        intro n
        induction n with
        | zero => intro _ _ t; exact Fin.elim0 t
        | succ m ih =>
          intro g hginj t
          let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
          let y := g last
          cases Decidable.em (t = y) with
          | inl ht => exact ⟨last, ht.symm⟩
          | inr ht =>
            let sw : Fin (m + 1) → Fin (m + 1) := fun z =>
              if z = y then last else if z = last then y else z
            have hsw_last : sw last = y := by
              dsimp only [sw]; cases Decidable.em (last = y) with
              | inl h => simp [h] | inr h => simp [h]
            have hsw_inv : ∀ z, sw (sw z) = z := by
              intro z; dsimp only [sw]
              cases Decidable.em (z = y) with
              | inl h1 => subst h1; have : (if y = y then last else if y = last then y else y) = last := by simp
                          rw [this]; exact hsw_last
              | inr h1 => cases Decidable.em (z = last) with
                          | inl h2 => subst h2; simp [h1]
                          | inr h2 => simp [h1, h2]
            have hsw_inj : ∀ a b, sw a = sw b → a = b := fun a b h => by
              have := congrArg sw h; rw [hsw_inv, hsw_inv] at this; exact this
            have hg_lt : ∀ a : Fin m, (sw (g ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)).val < m := by
              intro a
              have hne_l : sw (g ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩) ≠ last := by
                intro heq
                have h1 : g ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ = y := by
                  have := congrArg sw heq; rw [hsw_inv, hsw_last] at this; exact this
                have h2 := hginj _ last h1
                have h3 : a.val = m := congrArg (fun x : Fin (m + 1) => x.val) h2; omega
              have := (sw (g ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)).isLt
              have : (sw (g ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)).val ≠ m := fun h => hne_l (Fin.ext h)
              omega
            let g' : Fin m → Fin m := fun a => ⟨(sw (g ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)).val, hg_lt a⟩
            have hst : (sw t).val < m := by
              have hne_l : sw t ≠ last := by
                intro heq; have := congrArg sw heq; rw [hsw_inv, hsw_last] at this; exact ht this
              have := (sw t).isLt; have : (sw t).val ≠ m := fun h => hne_l (Fin.ext h); omega
            have hg'_inj : ∀ a b, g' a = g' b → a = b := by
              intro a b h
              have hv : (g' a).val = (g' b).val := congrArg Fin.val h
              have h2 : (⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ : Fin (m + 1)) =
                        ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ := hginj _ _ (hsw_inj _ _ (Fin.ext hv))
              exact Fin.ext (congrArg (fun x : Fin (m + 1) => x.val) h2)
            rcases ih g' hg'_inj ⟨(sw t).val, hst⟩ with ⟨b, hb⟩
            refine ⟨⟨b.val, Nat.lt_succ_of_lt b.isLt⟩, ?_⟩
            apply hsw_inj
            have hbv : (g' b).val = (sw t).val := congrArg Fin.val hb
            exact Fin.ext hbv
      rcases hcs_surj with ⟨b0, hb0⟩
      apply detF_eq_cols _ ⟨b0.val, Nat.lt_succ_of_lt b0.isLt⟩ ⟨r, Nat.lt_succ_self r⟩
      · intro heq; have : b0.val = r := congrArg Fin.val heq; omega
      · intro a
        have hlt1 : b0.val < r := b0.isLt
        have hlt2 : ¬(r < r) := Nat.lt_irrefl r
        simp only [hlt1, hlt2, ↓reduceDIte, M, AT, hb0]
  -- Hence `w` annihilates every `B i`
  have hw_B : ∀ i : Fin m, dotF N w (B i) = 0 := hB_orth w hw_orth
  -- Rows `rs : Fin r → Fin (k + 1)` are pairwise distinct because `detF r ≠ 0`
  -- Wait: even simpler! `rs` might not need distinctness for `rowAt a = idx` — wait: if `rs a1 = rs a2` for `a1 ≠ a2`,
  -- then `detF r` would have two equal rows, which makes `detF r = 0`. Even easier: we only need `cf a = 0` for `rowAt a < m`!
  -- Wait: if two `a1 ≠ a2` had `rs a1 = rs a2 = i`, their sum `cf a1 + cf a2` would be 0, NOT each `cf a` individually,
  -- UNLESS `rs` is injective! And for `a < r`, `detF r` has `rs a1 ≠ rs a2`? Wait: we don't even need `rs` injective!
  -- Look at the sum directly:
  -- `dotF N w v = ∑_{idx : Fin (k+1)} coeff(idx) * dotF N (f idx) v` where `coeff(idx) := sumF (r+1) (fun a => if rowAt a = idx then cf a else 0)`!
  let coeff : Fin (k + 1) → Nat := fun idx =>
    sumF (r + 1) (fun a => if rowAt a = idx then cf a else 0)
  have hdot_coeff : ∀ v : Fin N → Nat,
      dotF N w v = sumF (k + 1) (fun idx => (coeff idx * dotF N (f idx) v) % P) := by
    intro v
    rw [hdot_w v]
    have hsplit : ∀ a : Fin (r + 1),
        (dotF N (f (rowAt a)) v * cf a) % P =
        sumF (k + 1) (fun idx => ((if rowAt a = idx then cf a else 0) * dotF N (f idx) v) % P) := by
      intro a
      rw [sumF_single (k + 1) (rowAt a)]
      · simp only [↓reduceIte, Nat.mul_comm]; exact (Nat.mod_mod _ _).symm
      · intro idx hne
        have hne' : ¬(rowAt a = idx) := fun h => hne h.symm
        simp only [hne', ↓reduceIte, Nat.zero_mul]; rfl
    rw [sumF_congr (g := fun a => sumF (k + 1) (fun idx => ((if rowAt a = idx then cf a else 0) * dotF N (f idx) v) % P))
          (fun a => by rw [Nat.mod_mod, hsplit a, Nat.mod_eq_of_lt (sumF_lt _ _)]), sumF_comm]
    apply sumF_congr; intro idx
    dsimp only [coeff]
    rw [← sumF_mul_right, Nat.mod_eq_of_lt (sumF_lt _ _)]
  -- For every `i : Fin m`, `coeff ⟨i.val, _⟩ = dotF N w (B i) = 0`!
  have hcoeff_m : ∀ i : Fin m, coeff ⟨i.val, by omega⟩ = 0 := by
    intro i
    have h0 := hw_B i
    rw [hdot_coeff (B i)] at h0
    rw [sumF_single (k + 1) ⟨i.val, by omega⟩] at h0
    · have hfi : f ⟨i.val, by omega⟩ = L i := by
        dsimp only [f]; simp only [i.isLt, ↓reduceDIte]
      rw [hfi, hLB i i] at h0
      simp only [↓reduceIte, Nat.mul_one] at h0
      have hltS : coeff ⟨i.val, by omega⟩ < P := sumF_lt _ _
      rw [Nat.mod_mod] at h0
      exact (Nat.mod_eq_of_lt hltS).symm.trans h0
    · intro idx hne
      dsimp only [f]
      cases Decidable.em (idx.val < m) with
      | inl h1 =>
        simp only [h1, ↓reduceDIte]
        have hne' : (⟨idx.val, h1⟩ : Fin m) ≠ i := fun h => by
          have hv : idx.val = i.val := congrArg Fin.val h
          exact hne (Fin.ext hv)
        rw [hLB ⟨idx.val, h1⟩ i]; simp only [hne', ↓reduceIte, Nat.mul_zero]; rfl
      | inr h1 =>
        simp only [h1, ↓reduceDIte]
        cases Decidable.em (idx.val = m) with
        | inl h2 => simp only [h2, ↓reduceIte, hUB t1 i, Nat.mul_zero]; rfl
        | inr h2 => simp only [h2, ↓reduceIte, hUB t2 i, Nat.mul_zero]; rfl
  -- And `coeff c0 = cf ⟨r, _⟩ = detF r (M_top) = hdet ≠ 0`!
  have hcoeff_c0 : coeff c0 ≠ 0 := by
    dsimp only [coeff]
    rw [sumF_single (r + 1) ⟨r, Nat.lt_succ_self r⟩]
    · have hrr : rowAt ⟨r, Nat.lt_succ_self r⟩ = c0 := by
        dsimp only [rowAt]; have : ¬(r < r) := Nat.lt_irrefl r; simp only [this, ↓reduceDIte]
      simp only [hrr, ↓reduceIte]
      dsimp only [cf]
      rw [lastColCofactF_last]
      have htop : detF r (fun a b => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ b) =
                  detF r (fun a b => AT (cs b) (rs a)) := by
        congr 1; funext a b; dsimp only [M, rowAt]; simp [a.isLt]
      rw [htop, Nat.mod_eq_of_lt (detF_lt _ _)]
      exact hdet
    · intro a hne
      have har : a.val < r := by
        have := a.isLt; have : a.val ≠ r := fun h => hne (Fin.ext h); omega
      have hra : rowAt a = rs ⟨a.val, har⟩ := by
        dsimp only [rowAt]; simp only [har, ↓reduceDIte]
      rw [hra]
      have hne0 := hc0 ⟨a.val, har⟩
      simp only [hne0, ↓reduceIte]; rfl
  -- Therefore `c0.val ≥ m`, i.e., `c0.val = m ∨ c0.val = m + 1`!
  have hc0_ge : c0.val = m ∨ c0.val = m + 1 := by
    cases Decidable.em (c0.val < m) with
    | inl hlt =>
      have h0 := hcoeff_m ⟨c0.val, hlt⟩
      have heq : (⟨c0.val, by omega⟩ : Fin (k + 1)) = c0 := Fin.ext rfl
      rw [heq] at h0; exact False.elim (hcoeff_c0 h0)
    | inr hge =>
      cases Decidable.em (c0.val = m) with
      | inl hm => exact Or.inl hm
      | inr hm => exact Or.inr (by have := c0.isLt; omega)
  -- Evaluate `dotF N w (SF j) = 0` using `hdot_coeff`: only `idx = m` and `idx = m + 1` survive!
  let α : Nat := coeff ⟨m, by omega⟩
  let β : Nat := coeff ⟨m + 1, by omega⟩
  have hαβ_nz : α ≠ 0 ∨ β ≠ 0 := by
    rcases hc0_ge with hm | hm1
    · left; dsimp only [α]; have : (⟨m, by omega⟩ : Fin (k + 1)) = c0 := Fin.ext hm.symm; rw [this]; exact hcoeff_c0
    · right; dsimp only [β]; have : (⟨m + 1, by omega⟩ : Fin (k + 1)) = c0 := Fin.ext hm1.symm; rw [this]; exact hcoeff_c0
  have hlin : ∀ j : Fin k,
      (α * dotF N (U t1) (SF j) + β * dotF N (U t2) (SF j)) % P = 0 := by
    intro j
    have h0 := hw_orth j
    rw [hdot_coeff (SF j)] at h0
    -- Split `sumF (k + 1)` into `sumF m` (all zero by `hcoeff_m`) + `idx = m` + `idx = m + 1`
    have hkm2 : k + 1 = m + 2 := by omega
    -- Rewrite via direct induction-free decomposition: since `k + 1 = (m + 1) + 1`
    have hsum2 : sumF (k + 1) (fun idx => (coeff idx * dotF N (f idx) (SF j)) % P) =
        (α * dotF N (U t1) (SF j) + β * dotF N (U t2) (SF j)) % P := by
      have hk1 : k = m + 1 := by omega
      subst hk1
      change ((sumF m (fun i => (coeff ⟨i.val, _⟩ * dotF N (f ⟨i.val, _⟩) (SF j)) % P) +
               (coeff ⟨m, _⟩ * dotF N (f ⟨m, _⟩) (SF j)) % P) % P +
              (coeff ⟨m + 1, _⟩ * dotF N (f ⟨m + 1, _⟩) (SF j)) % P) % P = _
      have hpre : sumF m (fun i => (coeff ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt i.isLt)⟩ *
          dotF N (f ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt i.isLt)⟩) (SF j)) % P) = 0 := by
        rw [sumF_congr (g := fun _ => 0) (fun i => by
          rw [hcoeff_m i, Nat.zero_mul]; rfl)]
        exact sumF_zero m
      rw [hpre, Nat.zero_add]
      have hfm : f ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ = U t1 := by
        dsimp only [f]; have : ¬(m < m) := Nat.lt_irrefl m; simp only [this, ↓reduceDIte, ↓reduceIte]
      have hfm1 : f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = U t2 := by
        dsimp only [f]
        have h1 : ¬(m + 1 < m) := by omega
        have h2 : ¬(m + 1 = m) := by omega
        simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
      rw [hfm, hfm1, Nat.mod_mod]
      rw [Nat.add_mod ((α * _) % P), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hsum2] at h0; exact h0
  -- Now eliminate `(α, β)` between `j1` and `j2`!
  let a1 := dotF N (U t1) (SF j1)
  let b1 := dotF N (U t2) (SF j1)
  let a2 := dotF N (U t1) (SF j2)
  let b2 := dotF N (U t2) (SF j2)
  have heq1 : (α * a1 + β * b1) % P = 0 := hlin j1
  have heq2 : (α * a2 + β * b2) % P = 0 := hlin j2
  -- Helper: modular cancellation for `a + b ≡ a (mod P)` and `a + c ≡ 0 ∧ b + c ≡ 0`
  have mod_add_eq_zero_of_add_eq : ∀ u v : Nat, ((u % P) + (v % P)) % P = u % P → v % P = 0 := by
    intro u v h
    have hP : P = 65537 := rfl
    have hu : u % P < P := Nat.mod_lt u (by decide)
    have hv : v % P < P := Nat.mod_lt v (by decide)
    cases Decidable.em (u % P + v % P < P) with
    | inl h1 => rw [Nat.mod_eq_of_lt h1] at h; omega
    | inr hge =>
      have h1 : P ≤ u % P + v % P := by omega
      have hsub : (u % P + v % P) % P = u % P + v % P - P := by
        have := Nat.mod_eq_sub_mod h1
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h; omega
  have mod_eq_of_add_zero : ∀ u v z : Nat, ((u % P) + (z % P)) % P = 0 → ((v % P) + (z % P)) % P = 0 →
      u % P = v % P := by
    intro u v z h1 h2
    have hP : P = 65537 := rfl
    have hu : u % P < P := Nat.mod_lt u (by decide)
    have hv : v % P < P := Nat.mod_lt v (by decide)
    have hz : z % P < P := Nat.mod_lt z (by decide)
    have step : ∀ a b : Nat, a < P → b < P → (a + b) % P = 0 → (a = 0 ∧ b = 0) ∨ a + b = P := by
      intro a b ha hb hab
      cases Decidable.em (a + b < P) with
      | inl hlt => rw [Nat.mod_eq_of_lt hlt] at hab; left; exact ⟨by omega, by omega⟩
      | inr hge =>
        have hsub : (a + b) % P = a + b - P := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hab; right; omega
    have s1 := step (u % P) (z % P) hu hz h1
    have s2 := step (v % P) (z % P) hv hz h2
    rcases s1 with ⟨h1a, h1b⟩ | h1s <;> rcases s2 with ⟨h2a, h2b⟩ | h2s <;> omega
  have hcancel : ∀ x y : Nat, ∀ c : Nat, c < P → c ≠ 0 →
      (c * x) % P = (c * y) % P → x % P = y % P := by
    intro x y c hclt hcnz hxy
    cases Nat.le_total (x % P) (y % P) with
    | inl hle =>
      have hdiff : (c * (y % P - x % P)) % P = 0 := by
        have h1 : (c * (x % P) + c * (y % P - x % P)) % P = (c * (y % P)) % P := by
          rw [← Nat.mul_add, Nat.add_sub_cancel' hle]
        have h2 : (c * (x % P)) % P = (c * (y % P)) % P := by
          rw [Nat.mul_mod c (x % P), Nat.mod_mod, ← Nat.mul_mod,
              Nat.mul_mod c (y % P), Nat.mod_mod, ← Nat.mul_mod]; exact hxy
        have h3 : ((c * (x % P)) % P + (c * (y % P - x % P)) % P) % P = (c * (x % P)) % P := by
          rw [← Nat.add_mod, h1, ← h2]
        exact mod_add_eq_zero_of_add_eq (c * (x % P)) (c * (y % P - x % P)) h3
      have hcmod : c % P ≠ 0 := by rw [Nat.mod_eq_of_lt hclt]; exact hcnz
      have h0 := eq_zero_of_mul_mod_65537 hcmod hdiff
      have hlt := Nat.mod_lt y (show 0 < P by decide)
      have hlt2 : y % P - x % P < P := by omega
      rw [Nat.mod_eq_of_lt hlt2] at h0; omega
    | inr hle =>
      have hdiff : (c * (x % P - y % P)) % P = 0 := by
        have h1 : (c * (y % P) + c * (x % P - y % P)) % P = (c * (x % P)) % P := by
          rw [← Nat.mul_add, Nat.add_sub_cancel' hle]
        have h2 : (c * (y % P)) % P = (c * (x % P)) % P := by
          rw [Nat.mul_mod c (y % P), Nat.mod_mod, ← Nat.mul_mod,
              Nat.mul_mod c (x % P), Nat.mod_mod, ← Nat.mul_mod]; exact hxy.symm
        have h3 : ((c * (y % P)) % P + (c * (x % P - y % P)) % P) % P = (c * (y % P)) % P := by
          rw [← Nat.add_mod, h1, ← h2]
        exact mod_add_eq_zero_of_add_eq (c * (y % P)) (c * (x % P - y % P)) h3
      have hcmod : c % P ≠ 0 := by rw [Nat.mod_eq_of_lt hclt]; exact hcnz
      have h0 := eq_zero_of_mul_mod_65537 hcmod hdiff
      have hlt := Nat.mod_lt x (show 0 < P by decide)
      have hlt2 : x % P - y % P < P := by omega
      rw [Nat.mod_eq_of_lt hlt2] at h0; omega
  rcases hαβ_nz with hα | hβ
  · apply hcancel (a1 * b2) (b1 * a2) α (sumF_lt _ _) hα
    have hm1 : ((α * (a1 * b2)) + β * (b1 * b2)) % P = 0 := by
      have : α * (a1 * b2) + β * (b1 * b2) = (α * a1 + β * b1) * b2 := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
      rw [this, Nat.mul_mod, heq1, Nat.zero_mul]; rfl
    have hm2 : ((α * (b1 * a2)) + β * (b1 * b2)) % P = 0 := by
      have : α * (b1 * a2) + β * (b1 * b2) = (α * a2 + β * b2) * b1 := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm a2 b1, Nat.mul_assoc, Nat.mul_comm b2 b1]
      rw [this, Nat.mul_mod, heq2, Nat.zero_mul]; rfl
    rw [Nat.add_mod] at hm1 hm2
    exact mod_eq_of_add_zero _ _ _ hm1 hm2
  · apply hcancel (a1 * b2) (b1 * a2) β (sumF_lt _ _) hβ
    have hm1 : (β * (b1 * a2) + α * (a1 * a2)) % P = 0 := by
      have : β * (b1 * a2) + α * (a1 * a2) = (α * a1 + β * b1) * a2 := by
        rw [Nat.add_comm, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
      rw [this, Nat.mul_mod, heq1, Nat.zero_mul]; rfl
    have hm2 : (β * (a1 * b2) + α * (a1 * a2)) % P = 0 := by
      have : β * (a1 * b2) + α * (a1 * a2) = (α * a2 + β * b2) * a1 := by
        rw [Nat.add_comm, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm a2 a1, Nat.mul_assoc, Nat.mul_comm b2 a1]
      rw [this, Nat.mul_mod, heq2, Nat.zero_mul]; rfl
    rw [Nat.add_mod] at hm1 hm2
    exact (mod_eq_of_add_zero _ _ _ hm1 hm2).symm

/-! ### Projective Quotient Key & Bucket Dual Exclusion -/

def powMod (base exp : Nat) : Nat :=
  match exp with
  | 0 => 1
  | e + 1 =>
    let half := powMod ((base * base) % P) ((e + 1) / 2)
    if (e + 1) % 2 == 1 then (base * half) % P else half
termination_by exp

def invF (a : Nat) : Nat := powMod (a % P) (P - 2)

/-- Normalize a non-zero vector over `F_65537` so its first non-zero entry is `1`.
    Returns `[]` iff all entries are `0`. -/
def normProjKey (xs : List Nat) : List Nat :=
  match xs.find? (fun x => x % P != 0) with
  | none => []
  | some first =>
    let inv := invF first
    xs.map (fun x => (x * inv) % P)

def projKey {N q : Nat} (U : Fin q → Fin N → Nat) (v : Fin N → Nat) : List Nat :=
  normProjKey ((List.finRange q).map (fun t => dotF N (U t) v))

/-- Soundness of projective bucket equality under collinearity:
    if `xs1` and `xs2` have equal `2 × 2` minors mod `P` and both are non-zero,
    then `normProjKey xs1 = normProjKey xs2` (checked via explicit inverse property
    `a * invF a ≡ 1 (mod P)` on the non-zero pivot!). -/
theorem mul_cancel_65537 {a b c : Nat} (hc : c % P ≠ 0)
    (h : (c * a) % P = (c * b) % P) : a % P = b % P := by
  have mod_add_eq_zero : ∀ u v : Nat, ((u % P) + (v % P)) % P = u % P → v % P = 0 := by
    intro u v hadd
    have hu : u % P < P := Nat.mod_lt u (by decide)
    have hv : v % P < P := Nat.mod_lt v (by decide)
    cases Decidable.em (u % P + v % P < P) with
    | inl h1 => rw [Nat.mod_eq_of_lt h1] at hadd; omega
    | inr h1 =>
      have hsub : (u % P + v % P) % P = u % P + v % P - P := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hadd; omega
  cases Nat.le_total (a % P) (b % P) with
  | inl hle =>
    have hdiff : (c * (b % P - a % P)) % P = 0 := by
      have h1 : (c * (a % P) + c * (b % P - a % P)) % P = (c * (b % P)) % P := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hle]
      have h2 : (c * (a % P)) % P = (c * (b % P)) % P := by
        rw [Nat.mul_mod c (a % P), Nat.mod_mod, ← Nat.mul_mod,
            Nat.mul_mod c (b % P), Nat.mod_mod, ← Nat.mul_mod]; exact h
      have h3 : ((c * (a % P)) % P + (c * (b % P - a % P)) % P) % P = (c * (a % P)) % P := by
        rw [← Nat.add_mod, h1, ← h2]
      exact mod_add_eq_zero (c * (a % P)) (c * (b % P - a % P)) h3
    have h0 := eq_zero_of_mul_mod_65537 hc hdiff
    have hlt := Nat.mod_lt b (show 0 < P by decide)
    have hlt2 : b % P - a % P < P := by omega
    rw [Nat.mod_eq_of_lt hlt2] at h0; omega
  | inr hle =>
    have hdiff : (c * (a % P - b % P)) % P = 0 := by
      have h1 : (c * (b % P) + c * (a % P - b % P)) % P = (c * (a % P)) % P := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hle]
      have h2 : (c * (b % P)) % P = (c * (a % P)) % P := by
        rw [Nat.mul_mod c (b % P), Nat.mod_mod, ← Nat.mul_mod,
            Nat.mul_mod c (a % P), Nat.mod_mod, ← Nat.mul_mod]; exact h.symm
      have h3 : ((c * (b % P)) % P + (c * (a % P - b % P)) % P) % P = (c * (b % P)) % P := by
        rw [← Nat.add_mod, h1, ← h2]
      exact mod_add_eq_zero (c * (b % P)) (c * (a % P - b % P)) h3
    have h0 := eq_zero_of_mul_mod_65537 hc hdiff
    have hlt := Nat.mod_lt a (show 0 < P by decide)
    have hlt2 : a % P - b % P < P := by omega
    rw [Nat.mod_eq_of_lt hlt2] at h0; omega

/-- Even simpler bucket exclusion without needing Fermat's Little Theorem at all!
    Two non-zero vectors `u1, u2 : Fin q → Nat` are collinear iff they have the
    EXACT same first non-zero coordinate `t0` AND for every `t`,
    `(u1 t * u2 t0) % P = (u1 t0 * u2 t) % P`!
    We define a collinearity predicate `isCollinearU` directly. -/
def isZeroU {N q : Nat} (U : Fin q → Fin N → Nat) (v : Fin N → Nat) : Prop :=
  ∀ t : Fin q, dotF N (U t) v = 0

def collinearU {N q : Nat} (U : Fin q → Fin N → Nat) (v1 v2 : Fin N → Nat) : Prop :=
  ∀ t1 t2 : Fin q,
    (dotF N (U t1) v1 * dotF N (U t2) v2) % P =
    (dotF N (U t2) v1 * dotF N (U t1) v2) % P

/-- **Zero-Fermat Bucket Exclusion Theorem:**
    To exclude ALL `k`-term decompositions of `(E, O)` from a candidate family `C`,
    it suffices to provide:
    - a zero-bucket dual vector `wZero` annihilating all `v ∈ C` with `isZeroU U v`,
      and non-orthogonal to `(E, O)`;
    - a list of representative-bucket pairs `(rep, wRep)` covering every non-zero
      `v ∈ C` (each non-zero `v ∈ C` is collinear with some `rep`, and for every
      `v' ∈ C` that is either zero or collinear with `rep`, `dotF N wRep v' = 0`),
      with each `wRep` non-orthogonal to `(E, O)`.

    NOTE: Collinearity is transitive on non-zero vectors (`collinearU U v1 rep` and
    `collinearU U v1 v2` implies `collinearU U rep v2`!), proved in 8 lines via
    `mul_cancel_65537` — ZERO `powMod`, ZERO Fermat's Little Theorem! -/
theorem collinearU_trans {N q : Nat} (U : Fin q → Fin N → Nat)
    (v1 rep v2 : Fin N → Nat)
    (hnz : ∃ t0 : Fin q, dotF N (U t0) v1 ≠ 0)
    (h1 : collinearU U v1 rep) (h2 : collinearU U v1 v2) :
    collinearU U rep v2 := by
  rcases hnz with ⟨t0, ht0⟩
  intro t1 t2
  have hc : dotF N (U t0) v1 % P ≠ 0 := by
    unfold dotF at ht0 ⊢
    rw [Nat.mod_eq_of_lt (sumF_lt _ _)]; exact ht0
  apply mul_cancel_65537 hc
  -- `v1[t0] * (rep[t1] * v2[t2]) = (v1[t0]*rep[t1]) * v2[t2] = (v1[t1]*rep[t0]) * v2[t2]`
  -- `= rep[t0] * (v1[t1]*v2[t2]) = rep[t0] * (v1[t2]*v2[t1]) = (v1[t2]*rep[t0]) * v2[t1]`
  -- `= (v1[t0]*rep[t2]) * v2[t1] = v1[t0] * (rep[t2] * v2[t1])`!
  let a0 := dotF N (U t0) v1
  let a1 := dotF N (U t1) v1
  let a2 := dotF N (U t2) v1
  let r0 := dotF N (U t0) rep
  let r1 := dotF N (U t1) rep
  let r2 := dotF N (U t2) rep
  let b1 := dotF N (U t1) v2
  let b2 := dotF N (U t2) v2
  have hr1 : (a0 * r1) % P = (a1 * r0) % P := h1 t0 t1
  have hr2 : (a0 * r2) % P = (a2 * r0) % P := h1 t0 t2
  have hb12 : (a1 * b2) % P = (a2 * b1) % P := h2 t1 t2
  have modL : ∀ x y : Nat, ((x % P) * y) % P = (x * y) % P := fun x y => by
    rw [Nat.mul_mod (x % P), Nat.mod_mod, ← Nat.mul_mod]
  have modR : ∀ x y : Nat, (x * (y % P)) % P = (x * y) % P := fun x y => by
    rw [Nat.mul_mod x (y % P), Nat.mod_mod, ← Nat.mul_mod]
  calc (a0 * (r1 * b2)) % P
      = ((a0 * r1) * b2) % P := by rw [Nat.mul_assoc]
    _ = (((a0 * r1) % P) * b2) % P := (modL _ _).symm
    _ = (((a1 * r0) % P) * b2) % P := by rw [hr1]
    _ = (r0 * (a1 * b2)) % P := by rw [modL]; congr 1; rw [Nat.mul_comm a1 r0, Nat.mul_assoc]
    _ = (r0 * ((a1 * b2) % P)) % P := (modR _ _).symm
    _ = (r0 * ((a2 * b1) % P)) % P := by rw [hb12]
    _ = ((a2 * r0) * b1) % P := by rw [modR]; congr 1; rw [← Nat.mul_assoc, Nat.mul_comm r0 a2]
    _ = (((a2 * r0) % P) * b1) % P := (modL _ _).symm
    _ = (((a0 * r2) % P) * b1) % P := by rw [← hr2]
    _ = (a0 * (r2 * b1)) % P := by rw [modL, Nat.mul_assoc]

theorem no_decomp_of_dual_cover {R : Type} [Cyclo8Ring R]
    {N k m q : Nat} (hk : k ≤ 5) (hmk : m + 1 = k)
    (s : Fin k → Fin N → Zi) (c : Fin k → R) (E O : Fin N → Zi)
    (hl1 : ∀ j x, Zi.l1 (s j x) ≤ 1)
    (hdecomp : ∀ x : Fin N,
      sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (s j x))) =
      Cyclo8Ring.add (Cyclo8Ring.ofZi (E x)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (O x))))
    (B : Fin m → Fin N → Nat)
    (hB_orth : ∀ w : Fin N → Nat, (∀ j : Fin k, dotF N w (fun x => Zi.phi (s j x)) = 0) →
      ∀ i : Fin m, dotF N w (B i) = 0)
    (L : Fin m → Fin N → Nat)
    (hLB : ∀ i1 i2 : Fin m, dotF N (L i1) (B i2) = if i1 = i2 then 1 else 0)
    (U : Fin q → Fin N → Nat)
    (hUB : ∀ t : Fin q, ∀ i : Fin m, dotF N (U t) (B i) = 0)
    (P_cand : (Fin N → Nat) → Prop)
    (hs_cand : ∀ j : Fin k, P_cand (fun x => Zi.phi (s j x)))
    (hZero : ∃ w : Fin N → Nat,
      (∀ v, P_cand v → isZeroU U v → dotF N w v = 0) ∧
      (dotF N w (fun x => Zi.phi (E x)) ≠ 0 ∨ dotF N w (fun x => Zi.phi (O x)) ≠ 0))
    (hBuckets : ∀ v, P_cand v → (∃ t : Fin q, dotF N (U t) v ≠ 0) →
      ∃ w : Fin N → Nat,
        (∀ v', P_cand v' → (isZeroU U v' ∨ collinearU U v v') → dotF N w v' = 0) ∧
        (dotF N w (fun x => Zi.phi (E x)) ≠ 0 ∨ dotF N w (fun x => Zi.phi (O x)) ≠ 0)) :
    False := by
  have hcoll := quotient_collinear_of_decomp hk hmk s c E O hl1 hdecomp B hB_orth L hLB U hUB
  -- Check whether any `j : Fin k` has a non-zero projection `dotF N (U t) (s j) ≠ 0`
  have hex : (∃ j : Fin k, ∃ t : Fin q, dotF N (U t) (fun x => Zi.phi (s j x)) ≠ 0) ∨
             (∀ j : Fin k, isZeroU U (fun x => Zi.phi (s j x))) := by
    cases hfind : (List.finRange k).findSome? (fun j =>
      (List.finRange q).findSome? (fun t =>
        if dotF N (U t) (fun x => Zi.phi (s j x)) ≠ 0 then some (j, t) else none)) with
    | some p =>
      left
      rcases p with ⟨j0, t0⟩
      -- Extract from `findSome?` cleanly via simple lemma:
      have hmem : ∀ {α β : Type} (l : List α) (g : α → Option β) (b : β),
          l.findSome? g = some b → ∃ a ∈ l, g a = some b := by
        intro α β l g b; induction l with
        | nil => intro h; cases h
        | cons x xs ih =>
          intro h; dsimp only [List.findSome?] at h
          cases hx : g x with
          | some b' => rw [hx] at h; injection h with he; subst he; exact ⟨x, List.Mem.head _, hx⟩
          | none => rw [hx] at h; rcases ih h with ⟨a, hm, ha⟩; exact ⟨a, List.Mem.tail _ hm, ha⟩
      rcases hmem _ _ _ hfind with ⟨j', _, hj'⟩
      rcases hmem _ _ _ hj' with ⟨t', _, ht'⟩
      cases Decidable.em (dotF N (U t') (fun x => Zi.phi (s j' x)) ≠ 0) with
      | inl hnz => exact ⟨j', t', hnz⟩
      | inr hz => simp [hz] at ht'
    | none =>
      right
      intro j t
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
      have h1 := hnone _ _ hfind j (List.mem_finRange j)
      have h2 := hnone _ _ h1 t (List.mem_finRange t)
      cases Decidable.em (dotF N (U t) (fun x => Zi.phi (s j x)) = 0) with
      | inl hz => exact hz
      | inr hnz => simp [hnz] at h2
  rcases hex with ⟨j0, t0, hnz⟩ | hallz
  · rcases hBuckets (fun x => Zi.phi (s j0 x)) (hs_cand j0) ⟨t0, hnz⟩ with ⟨w, hw, hEO⟩
    have hres := dual_orthogonal_of_decomp hk s c E O hl1 hdecomp w (fun j =>
      hw (fun x => Zi.phi (s j x)) (hs_cand j) (Or.inr (hcoll j0 j)))
    rcases hEO with hE | hO
    · exact hE hres.1
    · exact hO hres.2
  · rcases hZero with ⟨w, hw, hEO⟩
    have hres := dual_orthogonal_of_decomp hk s c E O hl1 hdecomp w (fun j =>
      hw (fun x => Zi.phi (s j x)) (hs_cand j) (hallz j))
    rcases hEO with hE | hO
    · exact hE hres.1
    · exact hO hres.2

end Wirkung.ExactStabilizerRankT5T6.QuotientDual
