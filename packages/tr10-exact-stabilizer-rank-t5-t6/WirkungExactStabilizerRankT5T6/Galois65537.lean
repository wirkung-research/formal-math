/-
  Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
  Pure Lean 4.36.0 Core (import Init only, zero Mathlib, zero Classical.choice):
    - Constructive Laplace-expansion determinant over Z[i] and F_65537.
    - Elementary Leibniz bound: l1 (detZi r M) ≤ fact r (≤ 120 for r ≤ 5),
      giving zero bad reduction modulo p = (256 - i) above 65537.
    - Adjacent column swap (`detZi_swap_adj`), equal-column vanishing (`detZi_eq_cols`),
      and multilinearity in the last row over Z[i] and F_65537.
    - Universal dual-orthogonality theorem (`dual_orthogonal_of_decomp`):
      for any k ≤ 5, any Cyclo8Ring R, any {0, ±1, ±i}-valued columns s_0..s_{k-1},
      if E + ζ_8 O ∈ span_R(s_0..s_{k-1}), then every w ∈ F_65537^N orthogonal to
      all φ(s_j) is also orthogonal to both φ(E) and φ(O).
-/
import WirkungExactStabilizerRankT5T6.Core

namespace Wirkung.ExactStabilizerRankT5T6.Galois65537

abbrev P : Nat := Zi.P

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Finite sum over `Fin n` in `Zi` (reduces definitionally on `0` and `k+1`). -/
def sumZi : (n : Nat) → (Fin n → Zi) → Zi
  | 0, _ => 0
  | k + 1, f => sumZi k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩

/-- Finite sum over `Fin n` in `F_65537` (`Nat` reduced mod `65537`). -/
def sumF : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => (sumF k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩) % P

/-- Finite sum over `Fin n` in `Cyclo8Ring R`. -/
def sumR {R : Type} [Cyclo8Ring R] : (n : Nat) → (Fin n → R) → R
  | 0, _ => Cyclo8Ring.zero
  | k + 1, f => Cyclo8Ring.add
      (sumR k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨k, Nat.lt_succ_self k⟩)

def dotF (N : Nat) (w v : Fin N → Nat) : Nat :=
  sumF N (fun x => (w x * v x) % P)

def signZi (k : Nat) : Zi := if k % 2 == 0 then 1 else -1
def signF (k : Nat) : Nat := if k % 2 == 0 then 1 else P - 1

def skipIdx {n : Nat} (i : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if j.val < i.val then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

def swapAdjIdx {n : Nat} (c : Nat) (hc : c + 1 < n) (j : Fin n) : Fin n :=
  if j.val = c then ⟨c + 1, hc⟩
  else if j.val = c + 1 then ⟨c, Nat.lt_of_succ_lt hc⟩
  else j

/-- Laplace expansion along the LAST row (`row = n`) over `Zi`. -/
def detZi : (n : Nat) → (Fin n → Fin n → Zi) → Zi
  | 0, _ => 1
  | n + 1, M =>
    sumZi (n + 1) (fun j =>
      signZi (n + j.val) * M ⟨n, Nat.lt_succ_self n⟩ j *
      detZi n (fun a b => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ (skipIdx j b)))

/-- Laplace expansion along the LAST row (`row = n`) over `F_65537`. -/
def detF : (n : Nat) → (Fin n → Fin n → Nat) → Nat
  | 0, _ => 1
  | n + 1, M =>
    sumF (n + 1) (fun j =>
      (((signF (n + j.val) * (M ⟨n, Nat.lt_succ_self n⟩ j % P)) % P) *
      detF n (fun a b => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ (skipIdx j b))) % P)

/-! ### Sum helpers -/

private theorem zi_add4 (a b c d : Zi) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Zi.add_assoc a b, ← Zi.add_assoc b c d, Zi.add_comm b c, Zi.add_assoc c b d, ← Zi.add_assoc]

private theorem r_add4 {R : Type} [Cyclo8Ring R] (a b c d : R) :
    Cyclo8Ring.add (Cyclo8Ring.add a b) (Cyclo8Ring.add c d) =
    Cyclo8Ring.add (Cyclo8Ring.add a c) (Cyclo8Ring.add b d) := by
  rw [Cyclo8Ring.add_assoc a b, ← Cyclo8Ring.add_assoc b c d,
      Cyclo8Ring.add_comm b c, Cyclo8Ring.add_assoc c b d, ← Cyclo8Ring.add_assoc]

theorem sumZi_zero (n : Nat) : sumZi n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => change sumZi k _ + 0 = 0; rw [ih, Zi.add_zero]

theorem sumZi_neg (n : Nat) (f : Fin n → Zi) : sumZi n (fun i => -f i) = -sumZi n f := by
  induction n with
  | zero => rfl
  | succ k ih => change sumZi k _ + (-f _) = -(sumZi k _ + f _); rw [ih, ← Zi.neg_add]

theorem sumZi_add (n : Nat) (f g : Fin n → Zi) :
    sumZi n (fun i => f i + g i) = sumZi n f + sumZi n g := by
  induction n with
  | zero => exact (Zi.add_zero 0).symm
  | succ k ih =>
    change sumZi k (fun i => f ⟨i.val, _⟩ + g ⟨i.val, _⟩) + (f _ + g _) =
           (sumZi k _ + f _) + (sumZi k _ + g _)
    rw [ih]; exact zi_add4 _ _ _ _

theorem sumZi_mul_left (n : Nat) (a : Zi) (f : Fin n → Zi) :
    sumZi n (fun i => a * f i) = a * sumZi n f := by
  induction n with
  | zero => exact (Zi.mul_zero a).symm
  | succ k ih => change sumZi k _ + a * f _ = a * (sumZi k _ + f _); rw [ih, ← Zi.left_distrib]

theorem sumZi_congr {n : Nat} {f g : Fin n → Zi} (h : ∀ i, f i = g i) : sumZi n f = sumZi n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumZi k _ + f _ = sumZi k _ + g _
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

theorem sumR_zero {R : Type} [Cyclo8Ring R] (n : Nat) :
    sumR n (fun _ => (Cyclo8Ring.zero : R)) = Cyclo8Ring.zero := by
  induction n with
  | zero => rfl
  | succ k ih => change Cyclo8Ring.add (sumR k _) Cyclo8Ring.zero = _; rw [ih, Cyclo8Ring.add_zero]

theorem sumR_congr {R : Type} [Cyclo8Ring R] {n : Nat} {f g : Fin n → R}
    (h : ∀ i, f i = g i) : sumR n f = sumR n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change Cyclo8Ring.add (sumR k _) (f _) = Cyclo8Ring.add (sumR k _) (g _)
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

theorem sumR_add {R : Type} [Cyclo8Ring R] (n : Nat) (f g : Fin n → R) :
    sumR n (fun i => Cyclo8Ring.add (f i) (g i)) = Cyclo8Ring.add (sumR n f) (sumR n g) := by
  induction n with
  | zero => exact (Cyclo8Ring.add_zero Cyclo8Ring.zero).symm
  | succ k ih =>
    change Cyclo8Ring.add (sumR k (fun i => Cyclo8Ring.add (f _) (g _))) (Cyclo8Ring.add (f _) (g _)) =
           Cyclo8Ring.add (Cyclo8Ring.add (sumR k _) (f _)) (Cyclo8Ring.add (sumR k _) (g _))
    rw [ih]; exact r_add4 _ _ _ _

theorem sumR_mul_left {R : Type} [Cyclo8Ring R] (n : Nat) (a : R) (f : Fin n → R) :
    sumR n (fun i => Cyclo8Ring.mul a (f i)) = Cyclo8Ring.mul a (sumR n f) := by
  induction n with
  | zero => exact (Cyclo8Ring.mul_zero a).symm
  | succ k ih =>
    change Cyclo8Ring.add (sumR k _) (Cyclo8Ring.mul a (f _)) =
           Cyclo8Ring.mul a (Cyclo8Ring.add (sumR k _) (f _))
    rw [ih, ← Cyclo8Ring.left_distrib]

theorem sumR_ofZi {R : Type} [Cyclo8Ring R] (n : Nat) (f : Fin n → Zi) :
    sumR n (fun i => Cyclo8Ring.ofZi (R := R) (f i)) = Cyclo8Ring.ofZi (sumZi n f) := by
  induction n with
  | zero => exact Cyclo8Ring.ofZi_zero.symm
  | succ k ih =>
    change Cyclo8Ring.add (sumR k _) (Cyclo8Ring.ofZi (f _)) = Cyclo8Ring.ofZi (sumZi k _ + f _)
    rw [ih, ← Cyclo8Ring.ofZi_add]

theorem sumR_comm {R : Type} [Cyclo8Ring R] (m n : Nat) (f : Fin m → Fin n → R) :
    sumR m (fun i => sumR n (fun j => f i j)) = sumR n (fun j => sumR m (fun i => f i j)) := by
  induction m with
  | zero =>
    change Cyclo8Ring.zero = sumR n (fun _ => Cyclo8Ring.zero)
    exact (sumR_zero n).symm
  | succ k ih =>
    change Cyclo8Ring.add (sumR k (fun i => sumR n (fun j => f ⟨i.val, _⟩ j))) (sumR n (fun j => f ⟨k, _⟩ j)) =
           sumR n (fun j => Cyclo8Ring.add (sumR k (fun i => f ⟨i.val, _⟩ j)) (f ⟨k, _⟩ j))
    rw [ih, ← sumR_add]

theorem sumF_lt (n : Nat) (f : Fin n → Nat) : sumF n f < P := by
  cases n with
  | zero => change 0 < P; decide
  | succ k => exact Nat.mod_lt _ (by decide)

theorem sumF_zero (n : Nat) : sumF n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => change (sumF k _ + 0) % P = 0; rw [ih]; rfl

theorem sumF_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i % P = g i % P) :
    sumF n f = sumF n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (sumF k _ + f _) % P = (sumF k _ + g _) % P
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    have h1 := h ⟨k, Nat.lt_succ_self k⟩
    rw [Nat.add_mod, h1, ← Nat.add_mod]

theorem sumF_add (n : Nat) (f g : Fin n → Nat) :
    sumF n (fun i => (f i + g i) % P) = (sumF n f + sumF n g) % P := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (sumF k (fun i => (f _ + g _) % P) + (f _ + g _) % P) % P =
           ((sumF k _ + f _) % P + (sumF k _ + g _) % P) % P
    rw [ih]
    let A := sumF k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let B := sumF k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let a := f ⟨k, Nat.lt_succ_self k⟩
    let b := g ⟨k, Nat.lt_succ_self k⟩
    change ((A + B) % P + (a + b) % P) % P = ((A + a) % P + (B + b) % P) % P
    rw [Nat.add_mod ((A + B) % P), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_mod ((A + a) % P), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega

theorem sumF_mul_left (n : Nat) (a : Nat) (f : Fin n → Nat) :
    sumF n (fun i => (a * f i) % P) = (a * sumF n f) % P := by
  induction n with
  | zero => simp [sumF]
  | succ k ih =>
    change (sumF k (fun i => (a * f _) % P) + (a * f _) % P) % P =
           (a * ((sumF k _ + f _) % P)) % P
    rw [ih]
    let S := sumF k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let t := f ⟨k, Nat.lt_succ_self k⟩
    change ((a * S) % P + (a * t) % P) % P = (a * ((S + t) % P)) % P
    calc ((a * S) % P + (a * t) % P) % P
        = (a * S + a * t) % P := by rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (a * (S + t)) % P := by rw [← Nat.mul_add]
      _ = (a * ((S + t) % P)) % P := by
        rw [Nat.mul_mod a ((S + t) % P), Nat.mod_mod, ← Nat.mul_mod]

theorem sumF_mul_right (n : Nat) (f : Fin n → Nat) (a : Nat) :
    sumF n (fun i => (f i * a) % P) = (sumF n f * a) % P := by
  rw [sumF_congr (g := fun i => (a * f i) % P) (fun i => by rw [Nat.mul_comm])]
  rw [sumF_mul_left, Nat.mul_comm]

theorem sumF_comm (m n : Nat) (f : Fin m → Fin n → Nat) :
    sumF m (fun i => sumF n (fun j => f i j)) = sumF n (fun j => sumF m (fun i => f i j)) := by
  induction m with
  | zero =>
    change 0 = sumF n (fun _ => 0)
    exact (sumF_zero n).symm
  | succ k ih =>
    change (sumF k (fun i => sumF n (fun j => f ⟨i.val, _⟩ j)) + sumF n (fun j => f ⟨k, _⟩ j)) % P =
           sumF n (fun j => (sumF k (fun i => f ⟨i.val, _⟩ j) + f ⟨k, _⟩ j) % P)
    rw [ih, ← sumF_add]

theorem sumF_single (n : Nat) (t : Fin n) (f : Fin n → Nat)
    (hz : ∀ i : Fin n, i ≠ t → f i % P = 0) :
    sumF n f = f t % P := by
  induction n with
  | zero => exact Fin.elim0 t
  | succ k ih =>
    change (sumF k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩) % P = _
    cases Decidable.em (t.val = k) with
    | inl ht =>
      have hteq : t = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext ht
      subst hteq
      have hpre : sumF k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
        rw [sumF_congr (g := fun _ => 0)]
        · exact sumF_zero k
        · intro i; apply hz; intro heq; have : i.val = k := congrArg Fin.val heq; omega
      rw [hpre, Nat.zero_add]
    | inr ht =>
      have htk : t.val < k := by have := t.isLt; omega
      have hlast : f ⟨k, Nat.lt_succ_self k⟩ % P = 0 := by
        apply hz; intro heq; exact ht (congrArg Fin.val heq).symm
      have hrec := ih ⟨t.val, htk⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (by
        intro i hne; apply hz; intro heq
        have hv : i.val = t.val := congrArg Fin.val heq
        exact hne (Fin.ext hv))
      have hteq : (⟨t.val, Nat.lt_succ_of_lt htk⟩ : Fin (k + 1)) = t := Fin.ext rfl
      rw [hteq] at hrec
      rw [Nat.add_mod, hlast, Nat.add_zero, Nat.mod_mod, hrec, Nat.mod_mod]

theorem phi_sumZi (n : Nat) (f : Fin n → Zi) :
    Zi.phi (sumZi n f) = sumF n (fun i => Zi.phi (f i)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change Zi.phi (sumZi k _ + f _) = (sumF k _ + Zi.phi (f _)) % P
    rw [Zi.phi_add, ih]

theorem phi_signZi (k : Nat) : Zi.phi (signZi k) = signF k := by
  unfold signZi signF; cases k % 2 == 0 <;> decide

theorem phi_detZi (n : Nat) (M : Fin n → Fin n → Zi) :
    Zi.phi (detZi n M) = detF n (fun i j => Zi.phi (M i j)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change Zi.phi (sumZi (k + 1) _) = sumF (k + 1) _
    rw [phi_sumZi]
    apply sumF_congr; intro j
    rw [Zi.phi_mul, Zi.phi_mul, phi_signZi, ih, Nat.mod_eq_of_lt (Zi.phi_lt _)]

theorem detF_lt (n : Nat) (M : Fin n → Fin n → Nat) : detF n M < P := by
  cases n with
  | zero => change 1 < P; decide
  | succ k => exact sumF_lt _ _

/-! ### Leibniz L1 bound & no-bad-reduction mod 65537 -/

theorem l1_sumZi (n : Nat) (f : Fin n → Zi) (B : Nat) (h : ∀ i, Zi.l1 (f i) ≤ B) :
    Zi.l1 (sumZi n f) ≤ n * B := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact Nat.le_refl 0
  | succ k ih =>
    change Zi.l1 (sumZi k _ + f _) ≤ (k + 1) * B
    have h1 := Zi.l1_add (sumZi k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                         (f ⟨k, Nat.lt_succ_self k⟩)
    have h2 := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h3 := h ⟨k, Nat.lt_succ_self k⟩
    have h4 : (k + 1) * B = k * B + B := Nat.succ_mul k B
    omega

theorem l1_signZi (k : Nat) : Zi.l1 (signZi k) = 1 := by
  unfold signZi; cases k % 2 == 0 <;> decide

theorem l1_detZi (n : Nat) (M : Fin n → Fin n → Zi)
    (hM : ∀ i j, Zi.l1 (M i j) ≤ 1) : Zi.l1 (detZi n M) ≤ fact n := by
  induction n with
  | zero => change 1 ≤ 1; exact Nat.le_refl 1
  | succ k ih =>
    change Zi.l1 (sumZi (k + 1) _) ≤ (k + 1) * fact k
    apply l1_sumZi; intro j
    have h1 := Zi.l1_mul (signZi (k + j.val) * M ⟨k, Nat.lt_succ_self k⟩ j)
      (detZi k (fun a b => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ (skipIdx j b)))
    have h2 := Zi.l1_mul (signZi (k + j.val)) (M ⟨k, Nat.lt_succ_self k⟩ j)
    rw [l1_signZi] at h2
    have h3 := hM ⟨k, Nat.lt_succ_self k⟩ j
    have h4 := ih (fun a b => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ (skipIdx j b))
      (fun a b => hM ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ (skipIdx j b))
    have h5 : Zi.l1 (signZi (k + j.val) * M ⟨k, Nat.lt_succ_self k⟩ j) ≤ 1 := by omega
    calc Zi.l1 _ ≤ Zi.l1 (signZi (k + j.val) * M ⟨k, Nat.lt_succ_self k⟩ j) *
                   Zi.l1 (detZi k (fun a b => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ (skipIdx j b))) := h1
      _ ≤ 1 * fact k := Nat.mul_le_mul h5 h4
      _ = fact k := Nat.one_mul _

theorem no_bad_reduction (n : Nat) (hn : n ≤ 5) (M : Fin n → Fin n → Zi)
    (hM : ∀ i j, Zi.l1 (M i j) ≤ 1)
    (h0 : detF n (fun i j => Zi.phi (M i j)) = 0) : detZi n M = 0 := by
  apply Zi.eq_zero_of_phi_eq_zero
  · have h1 := l1_detZi n M hM
    have h2 : fact n ≤ 120 := by
      match n, hn with
      | 0, _ => decide | 1, _ => decide | 2, _ => decide
      | 3, _ => decide | 4, _ => decide | 5, _ => decide
    omega
  · rw [phi_detZi]; exact h0

/-! ### Adjacent column swap & equal-column vanishing for `detZi` -/

private theorem signZi_succ (k : Nat) : signZi (k + 1) = -signZi k := by
  unfold signZi
  have h : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases h with h0 | h1
  · have h2 : (k + 1) % 2 = 1 := by omega
    rw [show (k % 2 == 0) = true by rw [h0]; rfl, show ((k + 1) % 2 == 0) = false by rw [h2]; rfl]; rfl
  · have h2 : (k + 1) % 2 = 0 := by omega
    rw [show (k % 2 == 0) = false by rw [h1]; rfl, show ((k + 1) % 2 == 0) = true by rw [h2]; rfl]; rfl

private theorem sumZi_swap_adj {n : Nat} (c : Nat) (hc : c + 1 < n) (f : Fin n → Zi) :
    sumZi n (fun j => f (swapAdjIdx c hc j)) = sumZi n f := by
  induction n with
  | zero => exact False.elim (by omega)
  | succ k ih =>
    cases Decidable.em (c + 1 = k) with
    | inl hck =>
      cases k with
      | zero => exact False.elim (by omega)
      | succ m =>
        have hcm : c = m := by omega
        change (sumZi m (fun i => f (swapAdjIdx c hc ⟨i.val, _⟩)) +
                f (swapAdjIdx c hc ⟨m, _⟩)) + f (swapAdjIdx c hc ⟨m + 1, _⟩) =
               (sumZi m (fun i => f ⟨i.val, _⟩) + f ⟨m, _⟩) + f ⟨m + 1, _⟩
        have hpre : sumZi m (fun i => f (swapAdjIdx c hc ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt i.isLt)⟩)) =
            sumZi m (fun i => f ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt i.isLt)⟩) := by
          apply sumZi_congr; intro i; congr 1
          apply Fin.ext; unfold swapAdjIdx
          have hi := i.isLt
          have h1 : i.val ≠ c := by omega
          have h2 : i.val ≠ c + 1 := by omega
          simp only [h1, h2, ↓reduceIte]
        have hm1 : swapAdjIdx c hc ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
          apply Fin.ext; unfold swapAdjIdx
          dsimp; split <;> omega
        have hm2 : swapAdjIdx c hc ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ := by
          apply Fin.ext; unfold swapAdjIdx
          dsimp; split
          · omega
          · split <;> omega
        rw [hpre, hm1, hm2, Zi.add_assoc, Zi.add_comm (f ⟨m + 1, _⟩) (f ⟨m, _⟩), ← Zi.add_assoc]
    | inr hck =>
      have hc' : c + 1 < k := by omega
      change sumZi k (fun i => f (swapAdjIdx c hc ⟨i.val, _⟩)) + f (swapAdjIdx c hc ⟨k, _⟩) =
             sumZi k (fun i => f ⟨i.val, _⟩) + f ⟨k, _⟩
      have hlast : swapAdjIdx c hc ⟨k, Nat.lt_succ_self k⟩ = ⟨k, Nat.lt_succ_self k⟩ := by
        apply Fin.ext; unfold swapAdjIdx
        have h1 : k ≠ c := by omega
        have h2 : k ≠ c + 1 := by omega
        simp only [h1, h2, ↓reduceIte]
      rw [hlast]
      have hrec := ih hc' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      have heq : sumZi k (fun i => f (swapAdjIdx c hc ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
          sumZi k (fun i => f ⟨(swapAdjIdx c hc' i).val, Nat.lt_succ_of_lt (swapAdjIdx c hc' i).isLt⟩) := by
        apply sumZi_congr; intro i; congr 1
        apply Fin.ext; unfold swapAdjIdx
        cases Decidable.em (i.val = c) with
        | inl h1 => simp only [h1, ↓reduceIte]
        | inr h1 =>
          cases Decidable.em (i.val = c + 1) with
          | inl h2 => simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
          | inr h2 => simp only [h1, h2, ↓reduceIte]
      rw [heq, hrec]

private theorem val_skipIdx {k : Nat} (j : Fin (k + 1)) (b : Fin k) :
    (skipIdx j b).val = if b.val < j.val then b.val else b.val + 1 := by
  unfold skipIdx; split <;> rfl

private theorem val_swapAdjIdx {n : Nat} (c : Nat) (hc : c + 1 < n) (j : Fin n) :
    (swapAdjIdx c hc j).val =
      if j.val = c then c + 1 else if j.val = c + 1 then c else j.val := by
  unfold swapAdjIdx
  cases Decidable.em (j.val = c) with
  | inl h1 => simp only [h1, ↓reduceIte]
  | inr h1 =>
    cases Decidable.em (j.val = c + 1) with
    | inl h2 => simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
    | inr h2 => simp only [h1, h2, ↓reduceIte]

private theorem skip_swap_eq_c {k : Nat} {c : Nat} (hc : c + 1 < k + 1)
    (j : Fin (k + 1)) (hjc : j.val = c) (b : Fin k) :
    swapAdjIdx c hc (skipIdx j b) = skipIdx ⟨c + 1, hc⟩ b := by
  apply Fin.ext; simp only [val_swapAdjIdx, val_skipIdx]
  repeat (any_goals split)
  all_goals omega

private theorem skip_swap_eq_c1 {k : Nat} {c : Nat} (hc : c + 1 < k + 1)
    (j : Fin (k + 1)) (hjc1 : j.val = c + 1) (b : Fin k) :
    swapAdjIdx c hc (skipIdx j b) = skipIdx ⟨c, Nat.lt_of_succ_lt hc⟩ b := by
  apply Fin.ext; simp only [val_swapAdjIdx, val_skipIdx]
  repeat (any_goals split)
  all_goals omega

private theorem skip_swap_lt {k : Nat} {c : Nat} (hc : c + 1 < k + 1)
    (j : Fin (k + 1)) (hjc : j.val < c) (hc' : (c - 1) + 1 < k) (b : Fin k) :
    swapAdjIdx c hc (skipIdx j b) = skipIdx j (swapAdjIdx (c - 1) hc' b) := by
  apply Fin.ext; simp only [val_swapAdjIdx, val_skipIdx]
  repeat (any_goals split)
  all_goals omega

private theorem skip_swap_gt {k : Nat} {c : Nat} (hc : c + 1 < k + 1)
    (j : Fin (k + 1)) (hjc : c + 1 < j.val) (hc' : c + 1 < k) (b : Fin k) :
    swapAdjIdx c hc (skipIdx j b) = skipIdx j (swapAdjIdx c hc' b) := by
  apply Fin.ext; simp only [val_swapAdjIdx, val_skipIdx]
  repeat (any_goals split)
  all_goals omega

theorem detZi_swap_adj {n : Nat} (M : Fin n → Fin n → Zi) (c : Nat) (hc : c + 1 < n) :
    detZi n (fun i j => M i (swapAdjIdx c hc j)) = -detZi n M := by
  induction n generalizing c with
  | zero => omega
  | succ k ih =>
    change sumZi (k + 1) _ = -sumZi (k + 1) _
    rw [← sumZi_neg]
    rw [← sumZi_swap_adj c hc (fun j => -(signZi (k + j.val) * M ⟨k, Nat.lt_succ_self k⟩ j *
        detZi k (fun a b => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ (skipIdx j b))))]
    apply sumZi_congr; intro j; dsimp only
    cases Decidable.em (j.val = c) with
    | inl hjc =>
      have hsw : swapAdjIdx c hc j = ⟨c + 1, hc⟩ := by apply Fin.ext; rw [val_swapAdjIdx]; simp [hjc]
      have hminor : (fun (a b : Fin k) => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ (swapAdjIdx c hc (skipIdx j b))) =
          (fun (a b : Fin k) => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ (skipIdx (swapAdjIdx c hc j) b)) := by
        funext a b; rw [hsw, skip_swap_eq_c hc j hjc b]
      rw [hminor, hsw, hjc]
      have hs : signZi (k + (c + 1)) = -signZi (k + c) := by
        rw [show k + (c + 1) = (k + c) + 1 by omega, signZi_succ]
      rw [hs, Zi.neg_mul, Zi.neg_mul, Zi.neg_neg]
    | inr hjc =>
      cases Decidable.em (j.val = c + 1) with
      | inl hjc1 =>
        have hsw : swapAdjIdx c hc j = ⟨c, Nat.lt_of_succ_lt hc⟩ := by
          apply Fin.ext; rw [val_swapAdjIdx]; simp only [hjc, ↓reduceIte]; simp only [hjc1, ↓reduceIte]
        have hminor : (fun (a b : Fin k) => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ (swapAdjIdx c hc (skipIdx j b))) =
            (fun (a b : Fin k) => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ (skipIdx (swapAdjIdx c hc j) b)) := by
          funext a b; rw [hsw, skip_swap_eq_c1 hc j hjc1 b]
        rw [hminor, hsw, hjc1]
        have hs : signZi (k + (c + 1)) = -signZi (k + c) := by
          rw [show k + (c + 1) = (k + c) + 1 by omega, signZi_succ]
        rw [hs, Zi.neg_mul, Zi.neg_mul]
      | inr hjc1 =>
        have hsw : swapAdjIdx c hc j = j := by
          apply Fin.ext; rw [val_swapAdjIdx]; simp [hjc, hjc1]
        rw [hsw]
        cases Decidable.em (j.val < c) with
        | inl hlt =>
          have hc' : (c - 1) + 1 < k := by omega
          have hminor : (fun (a b : Fin k) => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ (swapAdjIdx c hc (skipIdx j b))) =
              (fun (a b : Fin k) => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ (skipIdx j (swapAdjIdx (c - 1) hc' b))) := by
            funext a b; rw [skip_swap_lt hc j hlt hc' b]
          rw [hminor, ih (fun a b => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ (skipIdx j b)) (c - 1) hc',
              Zi.mul_neg]
        | inr hge =>
          have hjgt : c + 1 < j.val := by omega
          have hc' : c + 1 < k := by have := j.isLt; omega
          have hminor : (fun (a b : Fin k) => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ (swapAdjIdx c hc (skipIdx j b))) =
              (fun (a b : Fin k) => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ (skipIdx j (swapAdjIdx c hc' b))) := by
            funext a b; rw [skip_swap_gt hc j hjgt hc' b]
          rw [hminor, ih (fun a b => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ (skipIdx j b)) c hc',
              Zi.mul_neg]

private theorem zi_eq_zero_of_eq_neg {z : Zi} (h : z = -z) : z = 0 := by
  cases z with | mk a b =>
  have h1 : a = -a := congrArg Zi.re h
  have h2 : b = -b := congrArg Zi.im h
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  subst ha; subst hb; rfl

theorem detZi_eq_cols_adj {n : Nat} (M : Fin n → Fin n → Zi) (c : Nat) (hc : c + 1 < n)
    (heq : ∀ i, M i ⟨c, Nat.lt_of_succ_lt hc⟩ = M i ⟨c + 1, hc⟩) : detZi n M = 0 := by
  apply zi_eq_zero_of_eq_neg
  have hsame : (fun i j => M i (swapAdjIdx c hc j)) = M := by
    funext i j; unfold swapAdjIdx
    cases Decidable.em (j.val = c) with
    | inl h1 =>
      simp only [h1, ↓reduceIte]
      have hj : j = ⟨c, Nat.lt_of_succ_lt hc⟩ := Fin.ext h1
      rw [hj]; exact (heq i).symm
    | inr h1 =>
      cases Decidable.em (j.val = c + 1) with
      | inl h2 =>
        have hsw : (if j.val = c then (⟨c + 1, hc⟩ : Fin n) else if j.val = c + 1 then ⟨c, Nat.lt_of_succ_lt hc⟩ else j) = ⟨c, Nat.lt_of_succ_lt hc⟩ := by
          simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
        rw [hsw]
        have hj : j = ⟨c + 1, hc⟩ := Fin.ext h2
        rw [hj]; exact heq i
      | inr h2 => simp only [h1, h2, ↓reduceIte]
  have hswap := detZi_swap_adj M c hc
  rw [hsame] at hswap
  exact hswap

theorem detZi_eq_cols_lt {n : Nat} (M : Fin n → Fin n → Zi) (c1 c2 : Fin n)
    (hlt : c1.val < c2.val) (heq : ∀ i, M i c1 = M i c2) : detZi n M = 0 := by
  suffices ∀ d (M : Fin n → Fin n → Zi) (c1 c2 : Fin n),
      c1.val < c2.val → c2.val - c1.val = d → (∀ i, M i c1 = M i c2) → detZi n M = 0 by
    exact this (c2.val - c1.val) M c1 c2 hlt rfl heq
  intro d
  induction d with
  | zero => intro M c1 c2 hlt hd _; omega
  | succ m ih =>
    intro M c1 c2 hlt hd heq
    cases m with
    | zero =>
      have hc : c1.val + 1 < n := by have := c2.isLt; omega
      apply detZi_eq_cols_adj M c1.val hc
      intro i
      have h1 : (⟨c1.val, Nat.lt_of_succ_lt hc⟩ : Fin n) = c1 := Fin.ext rfl
      have h2 : (⟨c1.val + 1, hc⟩ : Fin n) = c2 := Fin.ext (by dsimp; omega)
      rw [h1, h2]; exact heq i
    | succ m' =>
      have hc : (c2.val - 1) + 1 < n := by have := c2.isLt; omega
      let M' : Fin n → Fin n → Zi := fun i j => M i (swapAdjIdx (c2.val - 1) hc j)
      have h0 : detZi n M' = 0 := by
        apply ih M' c1 ⟨c2.val - 1, Nat.lt_of_succ_lt hc⟩ (by dsimp; omega) (by dsimp; omega)
        intro i; dsimp only [M']; unfold swapAdjIdx
        have hne1 : c1.val ≠ c2.val - 1 := by omega
        have hne2 : c1.val ≠ (c2.val - 1) + 1 := by omega
        have h2 : (⟨(c2.val - 1) + 1, hc⟩ : Fin n) = c2 := Fin.ext (by dsimp; omega)
        simp only [hne1, hne2, ↓reduceIte, h2]
        exact heq i
      have hswap := detZi_swap_adj M (c2.val - 1) hc
      change detZi n M' = -detZi n M at hswap
      rw [h0] at hswap
      have hneg := congrArg Neg.neg hswap
      rw [Zi.neg_neg, Zi.neg_zero] at hneg
      exact hneg.symm

theorem detZi_eq_cols {n : Nat} (M : Fin n → Fin n → Zi) (c1 c2 : Fin n)
    (hne : c1 ≠ c2) (heq : ∀ i, M i c1 = M i c2) : detZi n M = 0 := by
  cases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with
  | inl hlt => exact detZi_eq_cols_lt M c1 c2 hlt heq
  | inr hgt => exact detZi_eq_cols_lt M c2 c1 hgt (fun i => (heq i).symm)

/-! ### Linearity of `detZi` in its last column & bordered cofactor functional -/

def borderMat {N r : Nat} (S : Fin r → Fin N → Zi) (rows : Fin r → Fin N)
    (x : Fin N) (v : Fin N → Zi) : Fin (r + 1) → Fin (r + 1) → Zi :=
  fun a b =>
    let rowIdx : Fin N := if h : a.val < r then rows ⟨a.val, h⟩ else x
    if h : b.val < r then S ⟨b.val, h⟩ rowIdx else v rowIdx

def borderDetZi {N r : Nat} (S : Fin r → Fin N → Zi) (rows : Fin r → Fin N)
    (x : Fin N) (v : Fin N → Zi) : Zi :=
  detZi (r + 1) (borderMat S rows x v)

private theorem skipIdx_lt_succ {k : Nat} (j : Fin (k + 2)) (_hj : j.val < k + 1)
    (b : Fin (k + 1)) (hb : b.val < k) : (skipIdx j b).val < k + 1 := by
  rw [val_skipIdx]; split <;> omega

private theorem skipIdx_not_lt_succ {k : Nat} (j : Fin (k + 2)) (hj : j.val < k + 1)
    (b : Fin (k + 1)) (hb : ¬(b.val < k)) : ¬((skipIdx j b).val < k + 1) := by
  rw [val_skipIdx]; have := b.isLt; split <;> omega

private theorem detZi_add_last_col {n : Nat} (M : Fin (n + 1) → Fin n → Zi) (v1 v2 : Fin (n + 1) → Zi) :
    detZi (n + 1) (fun i j => if h : j.val < n then M i ⟨j.val, h⟩ else v1 i + v2 i) =
    detZi (n + 1) (fun i j => if h : j.val < n then M i ⟨j.val, h⟩ else v1 i) +
    detZi (n + 1) (fun i j => if h : j.val < n then M i ⟨j.val, h⟩ else v2 i) := by
  induction n with
  | zero =>
    change 0 + signZi 0 * (v1 ⟨0, _⟩ + v2 ⟨0, _⟩) * 1 =
           (0 + signZi 0 * v1 ⟨0, _⟩ * 1) + (0 + signZi 0 * v2 ⟨0, _⟩ * 1)
    have hs : signZi 0 = 1 := rfl
    rw [hs, Zi.zero_add, Zi.zero_add, Zi.zero_add, Zi.one_mul, Zi.one_mul, Zi.one_mul,
        Zi.mul_one, Zi.mul_one, Zi.mul_one]
  | succ k ih =>
    change sumZi (k + 2) _ = sumZi (k + 2) _ + sumZi (k + 2) _
    rw [← sumZi_add]
    apply sumZi_congr; intro j
    cases Decidable.em (j.val < k + 1) with
    | inl hlt =>
      simp only [hlt, ↓reduceDIte]
      have hminor : ∀ (v : Fin (k + 2) → Zi),
          detZi (k + 1) (fun a b =>
            if h : (skipIdx j b).val < k + 1
            then M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨(skipIdx j b).val, h⟩
            else v ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩) =
          detZi (k + 1) (fun a b =>
            if hb : b.val < k
            then M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨(skipIdx j b).val, skipIdx_lt_succ j hlt b hb⟩
            else v ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩) := by
        intro v; congr 1; funext a b
        cases Decidable.em (b.val < k) with
        | inl hbk => simp only [hbk, skipIdx_lt_succ j hlt b hbk, ↓reduceDIte]
        | inr hbk => simp only [hbk, skipIdx_not_lt_succ j hlt b hbk, ↓reduceDIte]
      rw [hminor (fun i => v1 i + v2 i), hminor v1, hminor v2]
      have hih := ih (fun a b => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
          ⟨(skipIdx j ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩).val,
            skipIdx_lt_succ j hlt ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ b.isLt⟩)
          (fun a => v1 ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)
          (fun a => v2 ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)
      have heq1 : ∀ (v : Fin (k + 2) → Zi),
          (fun (a b : Fin (k + 1)) =>
            if hb : b.val < k
            then M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨(skipIdx j b).val, skipIdx_lt_succ j hlt b hb⟩
            else v ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩) =
          (fun (a b : Fin (k + 1)) =>
            if hb : b.val < k
            then M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
              ⟨(skipIdx j ⟨b.val, Nat.lt_succ_of_lt hb⟩).val,
                skipIdx_lt_succ j hlt ⟨b.val, Nat.lt_succ_of_lt hb⟩ hb⟩
            else v ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩) := by
        intro v; funext a b; rfl
      rw [heq1 (fun i => v1 i + v2 i), heq1 v1, heq1 v2, hih, Zi.left_distrib]
    | inr hge =>
      simp only [hge, ↓reduceDIte]
      have hminor : ∀ (v : Fin (k + 2) → Zi),
          (fun (a b : Fin (k + 1)) => if h : (skipIdx j b).val < k + 1
            then M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨(skipIdx j b).val, h⟩
            else v ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩) =
          (fun (a b : Fin (k + 1)) => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨b.val, b.isLt⟩) := by
        intro v; funext a b
        have hj : j.val = k + 1 := by have := j.isLt; omega
        have hs : skipIdx j b = ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ := by
          apply Fin.ext; unfold skipIdx; have := b.isLt; simp [show b.val < j.val by omega]
        rw [hs]; simp [b.isLt]
      rw [hminor (fun i => v1 i + v2 i), hminor v1, hminor v2, Zi.left_distrib, Zi.right_distrib]

private theorem detZi_mul_last_col {n : Nat} (M : Fin (n + 1) → Fin n → Zi) (c : Zi) (v : Fin (n + 1) → Zi) :
    detZi (n + 1) (fun i j => if h : j.val < n then M i ⟨j.val, h⟩ else c * v i) =
    c * detZi (n + 1) (fun i j => if h : j.val < n then M i ⟨j.val, h⟩ else v i) := by
  induction n with
  | zero =>
    change 0 + signZi 0 * (c * v ⟨0, _⟩) * 1 = c * (0 + signZi 0 * v ⟨0, _⟩ * 1)
    have hs : signZi 0 = 1 := rfl
    rw [hs, Zi.zero_add, Zi.zero_add, Zi.one_mul, Zi.one_mul, Zi.mul_one, Zi.mul_one]
  | succ k ih =>
    change sumZi (k + 2) _ = c * sumZi (k + 2) _
    rw [← sumZi_mul_left]
    apply sumZi_congr; intro j
    cases Decidable.em (j.val < k + 1) with
    | inl hlt =>
      simp only [hlt, ↓reduceDIte]
      have hminor : ∀ (u : Fin (k + 2) → Zi),
          detZi (k + 1) (fun a b =>
            if h : (skipIdx j b).val < k + 1
            then M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨(skipIdx j b).val, h⟩
            else u ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩) =
          detZi (k + 1) (fun a b =>
            if hb : b.val < k
            then M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
              ⟨(skipIdx j ⟨b.val, Nat.lt_succ_of_lt hb⟩).val,
                skipIdx_lt_succ j hlt ⟨b.val, Nat.lt_succ_of_lt hb⟩ hb⟩
            else u ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩) := by
        intro u; congr 1; funext a b
        cases Decidable.em (b.val < k) with
        | inl hbk => simp only [hbk, skipIdx_lt_succ j hlt b hbk, ↓reduceDIte]
        | inr hbk => simp only [hbk, skipIdx_not_lt_succ j hlt b hbk, ↓reduceDIte]
      rw [hminor (fun i => c * v i), hminor v]
      rw [ih (fun a b => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
          ⟨(skipIdx j ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩).val,
            skipIdx_lt_succ j hlt ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ b.isLt⟩)
          (fun a => v ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)]
      rw [← Zi.mul_assoc, Zi.mul_comm (signZi _ * M _ _) c, Zi.mul_assoc]
    | inr hge =>
      simp only [hge, ↓reduceDIte]
      have hminor : ∀ (u : Fin (k + 2) → Zi),
          (fun (a b : Fin (k + 1)) => if h : (skipIdx j b).val < k + 1
            then M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨(skipIdx j b).val, h⟩
            else u ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩) =
          (fun (a b : Fin (k + 1)) => M ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨b.val, b.isLt⟩) := by
        intro u; funext a b
        have hj : j.val = k + 1 := by have := j.isLt; omega
        have hs : skipIdx j b = ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ := by
          apply Fin.ext; unfold skipIdx; have := b.isLt; simp [show b.val < j.val by omega]
        rw [hs]; simp [b.isLt]
      rw [hminor (fun i => c * v i), hminor v]
      rw [← Zi.mul_assoc (signZi _), Zi.mul_comm (signZi _) c, Zi.mul_assoc c, Zi.mul_assoc c]

def lastColCofact {n : Nat} (M : Fin (n + 1) → Fin n → Zi) (i : Fin (n + 1)) : Zi :=
  detZi (n + 1) (fun a j =>
    if h : j.val < n then M a ⟨j.val, h⟩
    else if a = i then 1 else 0)

theorem detZi_expand_last_col {n : Nat} (M : Fin (n + 1) → Fin n → Zi) (v : Fin (n + 1) → Zi) :
    detZi (n + 1) (fun a j => if h : j.val < n then M a ⟨j.val, h⟩ else v a) =
    sumZi (n + 1) (fun i => v i * lastColCofact M i) := by
  suffices ∀ m (hm : m ≤ n + 1),
      detZi (n + 1) (fun a j =>
        if h : j.val < n then M a ⟨j.val, h⟩
        else if a.val < m then v a else 0) =
      sumZi m (fun i => v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ *
        lastColCofact M ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) by
    have hfull := this (n + 1) (Nat.le_refl _)
    have h1 : (fun (a j : Fin (n + 1)) => if h : j.val < n then M a ⟨j.val, h⟩ else if a.val < n + 1 then v a else 0) =
        (fun (a j : Fin (n + 1)) => if h : j.val < n then M a ⟨j.val, h⟩ else v a) := by
      funext a j; simp [a.isLt]
    rw [h1] at hfull; exact hfull
  intro m
  induction m with
  | zero =>
    intro _
    have h0 := detZi_mul_last_col M 0 (fun _ => 0)
    have h1 : (fun (i j : Fin (n + 1)) => if h : j.val < n then M i ⟨j.val, h⟩ else (0 : Zi) * 0) =
        (fun (a j : Fin (n + 1)) => if h : j.val < n then M a ⟨j.val, h⟩ else if a.val < 0 then v a else 0) := by
      funext a j; simp [Zi.zero_mul]
    rw [← h1, h0, Zi.zero_mul]; rfl
  | succ k ih =>
    intro hkm
    have hsplit : (fun a : Fin (n + 1) => if a.val < k + 1 then v a else 0) =
        (fun a => (if a.val < k then v a else 0) +
                  (v ⟨k, hkm⟩ * (if a = ⟨k, hkm⟩ then 1 else 0))) := by
      funext a
      cases Decidable.em (a.val < k) with
      | inl hlt =>
        have h1 : a.val < k + 1 := by omega
        have hne : a ≠ ⟨k, hkm⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp only [hlt, h1, hne, ↓reduceIte, Zi.mul_zero, Zi.add_zero]
      | inr hge =>
        cases Decidable.em (a.val = k) with
        | inl heq =>
          have ha : a = ⟨k, hkm⟩ := Fin.ext heq
          rw [ha]
          have h1 : ¬(k < k) := Nat.lt_irrefl k
          have h2 : k < k + 1 := Nat.lt_succ_self k
          simp only [h1, h2, ↓reduceIte, Zi.mul_one, Zi.zero_add]
        | inr hne =>
          have h1 : ¬(a.val < k + 1) := by omega
          have ha : a ≠ ⟨k, hkm⟩ := fun h => hne (congrArg Fin.val h)
          simp only [hge, h1, ha, ↓reduceIte, Zi.mul_zero, Zi.add_zero]
    have heqM : (fun (a j : Fin (n + 1)) => if h : j.val < n then M a ⟨j.val, h⟩ else if a.val < k + 1 then v a else 0) =
        (fun (a j : Fin (n + 1)) => if h : j.val < n then M a ⟨j.val, h⟩ else
          (if a.val < k then v a else 0) + (v ⟨k, hkm⟩ * (if a = ⟨k, hkm⟩ then 1 else 0))) := by
      funext a j; cases Decidable.em (j.val < n) with
      | inl h => simp only [h, ↓reduceDIte]
      | inr h => simp only [h, ↓reduceDIte]; exact congrFun hsplit a
    rw [heqM, detZi_add_last_col, ih (Nat.le_of_succ_le hkm), detZi_mul_last_col]; rfl

theorem borderDetZi_eq_zero_of_decomp {R : Type} [Cyclo8Ring R]
    {N k r : Nat} (S : Fin r → Fin N → Zi) (rows : Fin r → Fin N) (x : Fin N)
    (s : Fin k → Fin N → Zi) (c : Fin k → R) (E O : Fin N → Zi)
    (hdecomp : ∀ y : Fin N,
      sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (s j y))) =
      Cyclo8Ring.add (Cyclo8Ring.ofZi (E y)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (O y))))
    (hkill : ∀ j : Fin k, borderDetZi S rows x (s j) = 0) :
    borderDetZi S rows x E = 0 ∧ borderDetZi S rows x O = 0 := by
  let rowAt : Fin (r + 1) → Fin N := fun a => if h : a.val < r then rows ⟨a.val, h⟩ else x
  let M : Fin (r + 1) → Fin r → Zi := fun a b => S b (rowAt a)
  let cf : Fin (r + 1) → Zi := lastColCofact M
  have hexp : ∀ (v : Fin N → Zi), borderDetZi S rows x v = sumZi (r + 1) (fun a => v (rowAt a) * cf a) :=
    fun v => detZi_expand_last_col M (fun a => v (rowAt a))
  have hlhs : sumR (r + 1) (fun a =>
      Cyclo8Ring.mul (Cyclo8Ring.ofZi (R := R) (cf a))
        (sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (s j (rowAt a)))))) =
      Cyclo8Ring.zero := by
    have h1 : sumR (r + 1) (fun a =>
        Cyclo8Ring.mul (Cyclo8Ring.ofZi (R := R) (cf a))
          (sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (s j (rowAt a)))))) =
        sumR k (fun j => Cyclo8Ring.mul (c j)
          (Cyclo8Ring.ofZi (R := R) (borderDetZi S rows x (s j)))) := by
      rw [sumR_congr (fun a => (sumR_mul_left k _ _).symm), sumR_comm]
      apply sumR_congr; intro j
      rw [hexp (s j), ← sumR_ofZi, ← sumR_mul_left]
      apply sumR_congr; intro a
      rw [Cyclo8Ring.ofZi_mul, Cyclo8Ring.mul_comm (Cyclo8Ring.ofZi (s j (rowAt a))) (Cyclo8Ring.ofZi (cf a)),
          ← Cyclo8Ring.mul_assoc, Cyclo8Ring.mul_comm (Cyclo8Ring.ofZi (cf a)) (c j),
          Cyclo8Ring.mul_assoc]
    rw [h1, sumR_congr (g := fun _ => Cyclo8Ring.zero) (fun j => by
      rw [hkill j, Cyclo8Ring.ofZi_zero, Cyclo8Ring.mul_zero])]
    exact sumR_zero k
  have hrhs : sumR (r + 1) (fun a =>
      Cyclo8Ring.mul (Cyclo8Ring.ofZi (R := R) (cf a))
        (Cyclo8Ring.add (Cyclo8Ring.ofZi (E (rowAt a)))
          (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (O (rowAt a)))))) =
      Cyclo8Ring.add (Cyclo8Ring.ofZi (borderDetZi S rows x E))
        (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (borderDetZi S rows x O))) := by
    rw [sumR_congr (fun a => Cyclo8Ring.left_distrib _ _ _), sumR_add]
    congr 1
    · rw [hexp E, ← sumR_ofZi]; apply sumR_congr; intro a
      rw [Cyclo8Ring.ofZi_mul, Cyclo8Ring.mul_comm]
    · rw [hexp O, ← sumR_ofZi, ← sumR_mul_left]; apply sumR_congr; intro a
      rw [Cyclo8Ring.ofZi_mul, ← Cyclo8Ring.mul_assoc,
          Cyclo8Ring.mul_comm (Cyclo8Ring.ofZi (cf a)) Cyclo8Ring.ζ8,
          Cyclo8Ring.mul_assoc, Cyclo8Ring.mul_comm (Cyclo8Ring.ofZi (cf a)) (Cyclo8Ring.ofZi (O (rowAt a)))]
  have hcomb : Cyclo8Ring.add (Cyclo8Ring.ofZi (R := R) (borderDetZi S rows x E))
      (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (borderDetZi S rows x O))) =
      Cyclo8Ring.zero := by
    rw [← hrhs, sumR_congr (fun a => by rw [← hdecomp (rowAt a)])]; exact hlhs
  exact Cyclo8Ring.indep _ _ hcomb

/-! ### Prime field cancellation mod 65537 & last-row multilinearity of `detF` -/

private def checkNoDivPow (start : Nat) : Nat → Bool
  | 0 => if start < 2 then true else P % start != 0
  | k + 1 => checkNoDivPow start k && checkNoDivPow (start + 2 ^ k) k

private theorem checkNoDivPow_sound (k : Nat) :
    ∀ start, checkNoDivPow start k = true →
      ∀ d, start ≤ d → d < start + 2 ^ k → 2 ≤ d → P % d ≠ 0 := by
  induction k with
  | zero =>
    intro start h d hlo hhi hd2
    have hds : d = start := by omega
    subst hds
    unfold checkNoDivPow at h
    have hlt : ¬(d < 2) := by omega
    simp only [hlt, ↓reduceIte] at h
    intro h0; rw [h0] at h; exact Bool.false_ne_true h
  | succ m ih =>
    intro start h d hlo hhi hd2
    unfold checkNoDivPow at h
    have hpair : checkNoDivPow start m = true ∧ checkNoDivPow (start + 2 ^ m) m = true := by
      cases h1 : checkNoDivPow start m <;> cases h2 : checkNoDivPow (start + 2 ^ m) m <;> simp_all
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
      rw [Nat.pow_succ, Nat.mul_two]
    cases Decidable.em (d < start + 2 ^ m) with
    | inl hleft => exact ih start hpair.1 d hlo hleft hd2
    | inr hright => exact ih (start + 2 ^ m) hpair.2 d (by omega) (by omega) hd2

private theorem no_small_divisor_65537_val : checkNoDivPow 2 8 = true := by decide

private theorem dvd_65537_of_lt {a : Nat} (ha1 : 0 < a) (ha2 : a < P) : Nat.gcd a P = 1 := by
  have hg : Nat.gcd a P ∣ P := Nat.gcd_dvd_right a P
  have hga : Nat.gcd a P ∣ a := Nat.gcd_dvd_left a P
  have hpos : 0 < Nat.gcd a P := Nat.gcd_pos_of_pos_left P ha1
  have hlt : Nat.gcd a P < P := Nat.lt_of_le_of_lt (Nat.le_of_dvd ha1 hga) ha2
  have hno : ∀ d : Nat, 2 ≤ d → d ≤ 256 → P % d ≠ 0 := fun d hd2 hd256 =>
    checkNoDivPow_sound 8 2 no_small_divisor_65537_val d hd2 (by omega) hd2
  rcases hg with ⟨q, hq⟩
  cases Decidable.em (Nat.gcd a P = 1) with
  | inl h1 => exact h1
  | inr hne =>
    have h2 : 2 ≤ Nat.gcd a P := by omega
    have hq2 : 2 ≤ q := by
      cases Decidable.em (q = 0) with
      | inl h0 => rw [h0, Nat.mul_zero] at hq; omega
      | inr h0 =>
        cases Decidable.em (q = 1) with
        | inl h1 => rw [h1, Nat.mul_one] at hq; omega
        | inr h1 => omega
    cases Decidable.em (Nat.gcd a P ≤ 256) with
    | inl hle =>
      have hmod : P % Nat.gcd a P = 0 := Nat.mod_eq_zero_of_dvd ⟨q, hq⟩
      exact False.elim (hno (Nat.gcd a P) h2 hle hmod)
    | inr hgt =>
      have hqle : q ≤ 256 := by
        cases Decidable.em (q ≤ 256) with
        | inl h => exact h
        | inr h =>
          have h3 := Nat.mul_le_mul (show 257 ≤ Nat.gcd a P by omega) (show 257 ≤ q by omega)
          have h4 : 257 * 257 > P := by decide
          omega
      have hmod : P % q = 0 := Nat.mod_eq_zero_of_dvd ⟨Nat.gcd a P, by rw [Nat.mul_comm]; exact hq⟩
      exact False.elim (hno q hq2 hqle hmod)

theorem eq_zero_of_mul_mod_65537 {a b : Nat} (ha0 : a % P ≠ 0) (hab : (a * b) % P = 0) :
    b % P = 0 := by
  have ha' : 0 < a % P := by omega
  have ha2 : a % P < P := Nat.mod_lt a (by decide)
  have hcop : Nat.Coprime (a % P) P := dvd_65537_of_lt ha' ha2
  have hdvd : P ∣ (a % P) * b := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; exact hab
  exact Nat.mod_eq_zero_of_dvd (hcop.symm.dvd_of_dvd_mul_left hdvd)

private theorem mod_mul4 (w sg e m : Nat) :
    (w * (((sg * (e % P)) % P * m) % P)) % P = (((w * e) % P) * ((sg * m) % P)) % P := by
  have ha : (sg * (e % P)) % P = (sg * e) % P := by
    rw [Nat.mul_mod sg (e % P), Nat.mod_mod, ← Nat.mul_mod]
  have hb : ((sg * (e % P)) % P * m) % P = (sg * e * m) % P := by
    rw [ha, Nat.mul_mod ((sg * e) % P), Nat.mod_mod, ← Nat.mul_mod]
  have h1 : (w * (((sg * (e % P)) % P * m) % P)) % P = (w * (sg * e * m)) % P := by
    rw [hb, Nat.mul_mod w, Nat.mod_mod, ← Nat.mul_mod]
  have h2 : (((w * e) % P) * ((sg * m) % P)) % P = (w * (sg * e * m)) % P := by
    rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
    congr 1
    calc w * e * (sg * m) = w * (e * (sg * m)) := Nat.mul_assoc _ _ _
      _ = w * (sg * (e * m)) := by rw [Nat.mul_left_comm e sg m]
      _ = w * (sg * e * m) := by rw [Nat.mul_assoc sg e m]
  rw [h1, h2]

theorem sum_borderDetF_eq {N r : Nat}
    (S : Fin r → Fin N → Nat) (rows : Fin r → Fin N) (v w : Fin N → Nat)
    (horth : ∀ b : Fin r, dotF N w (S b) = 0) :
    sumF N (fun x => (w x * detF (r + 1) (fun a j =>
      let rowIdx : Fin N := if h : a.val < r then rows ⟨a.val, h⟩ else x
      if h : j.val < r then S ⟨j.val, h⟩ rowIdx else v rowIdx)) % P) =
    (detF r (fun a b => S b (rows a)) * dotF N w v) % P := by
  have hstep : ∀ x : Fin N,
      (w x * detF (r + 1) (fun a j =>
        let rowIdx : Fin N := if h : a.val < r then rows ⟨a.val, h⟩ else x
        if h : j.val < r then S ⟨j.val, h⟩ rowIdx else v rowIdx)) % P =
      sumF (r + 1) (fun j =>
        let entry := if h : j.val < r then S ⟨j.val, h⟩ x else v x
        let minor := detF r (fun a b =>
          if h : (skipIdx j b).val < r then S ⟨(skipIdx j b).val, h⟩ (rows a) else v (rows a))
        (((w x * entry) % P) * ((signF (r + j.val) * minor) % P)) % P) := by
    intro x
    change (w x * sumF (r + 1) _) % P = sumF (r + 1) _
    rw [← sumF_mul_left]
    apply sumF_congr; intro j
    have hminor : detF r (fun a b =>
        let rowIdx : Fin N := if h : a.val < r then rows ⟨a.val, h⟩ else x
        if h : (skipIdx j b).val < r then S ⟨(skipIdx j b).val, h⟩ rowIdx else v rowIdx) =
        detF r (fun a b =>
          if h : (skipIdx j b).val < r then S ⟨(skipIdx j b).val, h⟩ (rows a) else v (rows a)) := by
      congr 1; funext a b; simp [a.isLt]
    have hlast : (if h : r < r then rows ⟨r, h⟩ else x) = x := by simp
    dsimp only
    rw [hlast, hminor, Nat.mod_mod, Nat.mod_mod]
    exact mod_mul4 (w x) (signF (r + j.val)) _ _
  have hrew : sumF N (fun x => (w x * detF (r + 1) (fun a j =>
      let rowIdx : Fin N := if h : a.val < r then rows ⟨a.val, h⟩ else x
      if h : j.val < r then S ⟨j.val, h⟩ rowIdx else v rowIdx)) % P) =
      sumF N (fun x => sumF (r + 1) (fun j =>
        let entry := if h : j.val < r then S ⟨j.val, h⟩ x else v x
        let minor := detF r (fun a b =>
          if h : (skipIdx j b).val < r then S ⟨(skipIdx j b).val, h⟩ (rows a) else v (rows a))
        (((w x * entry) % P) * ((signF (r + j.val) * minor) % P)) % P)) := by
    apply sumF_congr; intro x; rw [hstep x, Nat.mod_eq_of_lt (sumF_lt _ _)]
  rw [hrew, sumF_comm]
  have hsingle := sumF_single (r + 1) ⟨r, Nat.lt_succ_self r⟩
    (fun j => sumF N (fun x =>
      let entry := if h : j.val < r then S ⟨j.val, h⟩ x else v x
      let minor := detF r (fun a b =>
        if h : (skipIdx j b).val < r then S ⟨(skipIdx j b).val, h⟩ (rows a) else v (rows a))
      (((w x * entry) % P) * ((signF (r + j.val) * minor) % P)) % P))
    (by
      intro j hne
      have hjr : j.val < r := by
        have := j.isLt; have : j.val ≠ r := fun h => hne (Fin.ext h); omega
      dsimp only; simp only [hjr, ↓reduceDIte]
      rw [sumF_mul_right]
      have hdot : sumF N (fun x => (w x * S ⟨j.val, hjr⟩ x) % P) = 0 := horth ⟨j.val, hjr⟩
      rw [hdot, Nat.zero_mul]; rfl)
  rw [hsingle]
  dsimp only
  have hnr : ¬(r < r) := Nat.lt_irrefl r
  simp only [hnr, ↓reduceDIte]
  rw [sumF_mul_right]
  have hsgn : signF (r + r) = 1 := by
    unfold signF; have h0 : (r + r) % 2 = 0 := by omega
    rw [show ((r + r) % 2 == 0) = true by rw [h0]; rfl]; rfl
  have hmin : detF r (fun a b =>
      if h : (skipIdx ⟨r, Nat.lt_succ_self r⟩ b).val < r
      then S ⟨(skipIdx ⟨r, Nat.lt_succ_self r⟩ b).val, h⟩ (rows a)
      else v (rows a)) = detF r (fun a b => S b (rows a)) := by
    congr 1; funext a b; unfold skipIdx; simp [b.isLt]
  rw [hsgn, hmin, Nat.one_mul, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]
  rfl

/-! ### Constructive maximal minor search & universal `dual_orthogonal_of_decomp` -/

def tryExtend {k N r : Nat} (S : Fin k → Fin N → Nat)
    (rs : Fin r → Fin N) (cs : Fin r → Fin k) : Option (Fin N × Fin k) :=
  (List.finRange N).findSome? fun x =>
    (List.finRange k).findSome? fun j =>
      let rs' : Fin (r + 1) → Fin N := fun a => if h : a.val < r then rs ⟨a.val, h⟩ else x
      let cs' : Fin (r + 1) → Fin k := fun b => if h : b.val < r then cs ⟨b.val, h⟩ else j
      if detF (r + 1) (fun a b => S (cs' b) (rs' a)) ≠ 0 then some (x, j) else none

private theorem findSome_eq_none_iff {α β : Type} (l : List α) (f : α → Option β) :
    l.findSome? f = none → ∀ a ∈ l, f a = none := by
  induction l with
  | nil => intro _ _ h; cases h
  | cons x xs ih =>
    intro h a ha; dsimp only [List.findSome?] at h
    cases hfx : f x with
    | some _ => rw [hfx] at h; cases h
    | none =>
      rw [hfx] at h
      cases ha with
      | head => exact hfx
      | tail _ hmem => exact ih h a hmem

private theorem findSome_eq_some_exists {α β : Type} (l : List α) (f : α → Option β) (b : β) :
    l.findSome? f = some b → ∃ a ∈ l, f a = some b := by
  induction l with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h; dsimp only [List.findSome?] at h
    cases hfx : f x with
    | some b' =>
      rw [hfx] at h; injection h with heq; subst heq
      exact ⟨x, List.Mem.head _, hfx⟩
    | none =>
      rw [hfx] at h
      rcases ih h with ⟨a, hmem, hfa⟩
      exact ⟨a, List.Mem.tail _ hmem, hfa⟩

private theorem fin_inj_surj {k : Nat} (f : Fin k → Fin k)
    (hinj : ∀ a b, f a = f b → a = b) (j : Fin k) : ∃ b : Fin k, f b = j := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let y : Fin (m + 1) := f last
    cases Decidable.em (j = y) with
    | inl hj => exact ⟨last, hj.symm⟩
    | inr hj =>
      let swap : Fin (m + 1) → Fin (m + 1) := fun z =>
        if z = y then last else if z = last then y else z
      have hswap_last : swap last = y := by
        dsimp only [swap]
        cases Decidable.em (last = y) with
        | inl h => simp [h]
        | inr h => simp [h]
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
      have hswap_inj : ∀ a b, swap a = swap b → a = b := by
        intro a b h; have := congrArg swap h; rw [hswap_inv, hswap_inv] at this; exact this
      have hg_lt : ∀ a : Fin m, (swap (f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)).val < m := by
        intro a
        have hne_last : swap (f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩) ≠ last := by
          intro heq
          have h1 : f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ = y := by
            have := congrArg swap heq; rw [hswap_inv, hswap_last] at this; exact this
          have h2 := hinj ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ last h1
          have h3 : a.val = m := congrArg Fin.val h2; omega
        have hlt := (swap (f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)).isLt
        have hne : (swap (f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)).val ≠ m := fun h => hne_last (Fin.ext h)
        omega
      let g : Fin m → Fin m := fun a => ⟨(swap (f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)).val, hg_lt a⟩
      have hgj : (swap j).val < m := by
        have hne_last : swap j ≠ last := by
          intro heq
          have h1 := congrArg swap heq; rw [hswap_inv, hswap_last] at h1; exact hj h1
        have hlt := (swap j).isLt
        have hne : (swap j).val ≠ m := fun h => hne_last (Fin.ext h)
        omega
      have hg_inj : ∀ a b, g a = g b → a = b := by
        intro a b h
        have hv : (g a).val = (g b).val := congrArg Fin.val h
        have h2 : (⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ : Fin (m + 1)) =
                  ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ := hinj _ _ (hswap_inj _ _ (Fin.ext hv))
        have hab : a.val = b.val := congrArg (fun (x : Fin (m + 1)) => x.val) h2
        exact Fin.ext hab
      rcases ih g hg_inj ⟨(swap j).val, hgj⟩ with ⟨b, hb⟩
      refine ⟨⟨b.val, Nat.lt_succ_of_lt b.isLt⟩, ?_⟩
      apply hswap_inj
      have hbv : (g b).val = (swap j).val := congrArg Fin.val hb
      exact Fin.ext hbv

theorem exists_maximal_minor {k N : Nat} (S : Fin k → Fin N → Nat) :
    ∃ (r : Nat) (_ : r ≤ k) (rs : Fin r → Fin N) (cs : Fin r → Fin k),
      detF r (fun a b => S (cs b) (rs a)) ≠ 0 ∧
      (r < k → ∀ x : Fin N, ∀ j : Fin k,
        detF (r + 1) (fun a b =>
          let rowIdx := if h : a.val < r then rs ⟨a.val, h⟩ else x
          let colIdx := if h : b.val < r then cs ⟨b.val, h⟩ else j
          S colIdx rowIdx) = 0) := by
  suffices ∀ (fuel r : Nat) (hr : r + fuel = k)
      (rs : Fin r → Fin N) (cs : Fin r → Fin k)
      (hdet : detF r (fun a b => S (cs b) (rs a)) ≠ 0),
      ∃ (r' : Nat) (_ : r' ≤ k) (rs' : Fin r' → Fin N) (cs' : Fin r' → Fin k),
        detF r' (fun a b => S (cs' b) (rs' a)) ≠ 0 ∧
        (r' < k → ∀ x : Fin N, ∀ j : Fin k,
          detF (r' + 1) (fun a b =>
            let rowIdx := if h : a.val < r' then rs' ⟨a.val, h⟩ else x
            let colIdx := if h : b.val < r' then cs' ⟨b.val, h⟩ else j
            S colIdx rowIdx) = 0) by
    exact this k 0 (Nat.zero_add k) Fin.elim0 Fin.elim0 (by intro h; cases h)
  intro fuel
  induction fuel with
  | zero =>
    intro r hr rs cs hdet
    exact ⟨r, by omega, rs, cs, hdet, fun hlt => by omega⟩
  | succ f ih =>
    intro r hr rs cs hdet
    cases hext : tryExtend S rs cs with
    | none =>
      refine ⟨r, by omega, rs, cs, hdet, ?_⟩
      intro _ x j
      have h1 := findSome_eq_none_iff (List.finRange N) _ hext x (List.mem_finRange x)
      have h2 := findSome_eq_none_iff (List.finRange k) _ h1 j (List.mem_finRange j)
      dsimp only at h2
      cases Decidable.em (detF (r + 1) (fun a b =>
        S (if h : b.val < r then cs ⟨b.val, h⟩ else j)
          (if h : a.val < r then rs ⟨a.val, h⟩ else x)) = 0) with
      | inl hz => exact hz
      | inr hnz => simp [hnz] at h2
    | some p =>
      rcases p with ⟨x, j⟩
      rcases findSome_eq_some_exists (List.finRange N) _ (x, j) hext with ⟨x', _, hx'⟩
      rcases findSome_eq_some_exists (List.finRange k) _ (x, j) hx' with ⟨j', _, hj'⟩
      dsimp only at hj'
      cases Decidable.em (detF (r + 1) (fun a b =>
        S (if h : b.val < r then cs ⟨b.val, h⟩ else j')
          (if h : a.val < r then rs ⟨a.val, h⟩ else x')) = 0) with
      | inl hz => simp [hz] at hj'
      | inr hnz =>
        exact ih (r + 1) (by omega)
          (fun a => if h : a.val < r then rs ⟨a.val, h⟩ else x')
          (fun b => if h : b.val < r then cs ⟨b.val, h⟩ else j')
          hnz

/-- **Universal Galois-F_65537 Dual-Orthogonality Theorem (Zero Bad Reduction for `k ≤ 5`):**
    Over ANY `Cyclo8Ring R`, if `E + ζ_8 O = ∑_{j=0}^{k-1} c_j * ofZi (s j)` with `k ≤ 5`
    and every `s j x` in `{0, ±1, ±i}` (`l1 ≤ 1`), then EVERY dual vector `w : Fin N → Nat`
    orthogonal to all `φ(s j)` modulo `65537` is ALSO orthogonal to `φ(E)` and `φ(O)`. -/
theorem dual_orthogonal_of_decomp {R : Type} [Cyclo8Ring R]
    {N k : Nat} (hk : k ≤ 5)
    (s : Fin k → Fin N → Zi) (c : Fin k → R) (E O : Fin N → Zi)
    (hl1 : ∀ j x, Zi.l1 (s j x) ≤ 1)
    (hdecomp : ∀ x : Fin N,
      sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (s j x))) =
      Cyclo8Ring.add (Cyclo8Ring.ofZi (E x)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (O x))))
    (w : Fin N → Nat)
    (horth : ∀ j : Fin k, dotF N w (fun x => Zi.phi (s j x)) = 0) :
    dotF N w (fun x => Zi.phi (E x)) = 0 ∧ dotF N w (fun x => Zi.phi (O x)) = 0 := by
  let SF : Fin k → Fin N → Nat := fun j x => Zi.phi (s j x)
  rcases exists_maximal_minor SF with ⟨r, hrk, rs, cs, hdet, hmax⟩
  let S : Fin r → Fin N → Zi := fun b => s (cs b)
  have hkill : ∀ x : Fin N, ∀ j : Fin k, borderDetZi S rs x (s j) = 0 := by
    intro x j
    cases Decidable.em (r < k) with
    | inl hlt =>
      apply no_bad_reduction (r + 1) (by omega)
      · intro a b; unfold borderMat; dsimp only; split <;> exact hl1 _ _
      · have h0 := hmax hlt x j
        have heq : (fun a b => Zi.phi (borderMat S rs x (s j) a b)) =
            (fun a b => SF (if h : b.val < r then cs ⟨b.val, h⟩ else j)
                           (if h : a.val < r then rs ⟨a.val, h⟩ else x)) := by
          funext a b; unfold borderMat; dsimp only
          cases Decidable.em (b.val < r) with
          | inl hb => simp only [hb, ↓reduceDIte, S, SF]
          | inr hb => simp only [hb, ↓reduceDIte, SF]
        rw [heq]; exact h0
    | inr hge =>
      have heqrk : r = k := by omega
      subst heqrk
      have hcs_inj : ∀ b1 b2 : Fin r, cs b1 = cs b2 → b1 = b2 := by
        intro b1 b2 hcs
        cases Decidable.em (b1 = b2) with
        | inl h => exact h
        | inr hne =>
          have hz : detZi r (fun a b => S b (rs a)) = 0 :=
            detZi_eq_cols _ b1 b2 hne (fun a => by dsimp only [S]; rw [hcs])
          have hf : detF r (fun a b => SF (cs b) (rs a)) = 0 := by
            have := congrArg Zi.phi hz; rw [phi_detZi] at this; exact this
          exact False.elim (hdet hf)
      rcases fin_inj_surj cs hcs_inj j with ⟨b0, hb0⟩
      apply detZi_eq_cols (borderMat S rs x (s j)) ⟨b0.val, Nat.lt_succ_of_lt b0.isLt⟩ ⟨r, Nat.lt_succ_self r⟩
      · intro heq; have : b0.val = r := congrArg Fin.val heq; omega
      · intro a; unfold borderMat; dsimp only
        have hlt1 : b0.val < r := b0.isLt
        have hlt2 : ¬(r < r) := Nat.lt_irrefl r
        simp only [hlt1, hlt2, ↓reduceDIte, S, hb0]
  have hEO : ∀ x : Fin N, borderDetZi S rs x E = 0 ∧ borderDetZi S rs x O = 0 :=
    fun x => borderDetZi_eq_zero_of_decomp S rs x s c E O hdecomp (hkill x)
  have horthS : ∀ b : Fin r, dotF N w (fun x => Zi.phi (S b x)) = 0 := fun b => horth (cs b)
  have hdetMod : detF r (fun a b => SF (cs b) (rs a)) % P ≠ 0 := by
    rw [Nat.mod_eq_of_lt (detF_lt _ _)]; exact hdet
  have finish : ∀ (V : Fin N → Zi), (∀ x, borderDetZi S rs x V = 0) →
      dotF N w (fun x => Zi.phi (V x)) = 0 := by
    intro V hV
    have hsum := sum_borderDetF_eq (fun b x => Zi.phi (S b x)) rs (fun x => Zi.phi (V x)) w horthS
    have hzero : sumF N (fun x => (w x * detF (r + 1) (fun a j =>
        let rowIdx : Fin N := if h : a.val < r then rs ⟨a.val, h⟩ else x
        if h : j.val < r then Zi.phi (S ⟨j.val, h⟩ rowIdx) else Zi.phi (V rowIdx))) % P) = 0 := by
      rw [sumF_congr (g := fun _ => 0)]
      · exact sumF_zero N
      · intro x
        have h1 : detF (r + 1) (fun a j =>
            let rowIdx : Fin N := if h : a.val < r then rs ⟨a.val, h⟩ else x
            if h : j.val < r then Zi.phi (S ⟨j.val, h⟩ rowIdx) else Zi.phi (V rowIdx)) = 0 := by
          have heq : (fun a j => Zi.phi (borderMat S rs x V a j)) =
              (fun a j =>
                let rowIdx : Fin N := if h : a.val < r then rs ⟨a.val, h⟩ else x
                if h : j.val < r then Zi.phi (S ⟨j.val, h⟩ rowIdx) else Zi.phi (V rowIdx)) := by
            funext a j; unfold borderMat; dsimp only; split <;> rfl
          rw [← heq, ← phi_detZi]
          change Zi.phi (borderDetZi S rs x V) = 0
          rw [hV x]; rfl
        rw [h1, Nat.mul_zero]; rfl
    rw [hzero] at hsum
    have hdotMod := eq_zero_of_mul_mod_65537 hdetMod hsum.symm
    unfold dotF at hdotMod ⊢
    rw [Nat.mod_eq_of_lt (sumF_lt _ _)] at hdotMod
    exact hdotMod
  exact ⟨finish E (fun x => (hEO x).1), finish O (fun x => (hEO x).2)⟩

end Wirkung.ExactStabilizerRankT5T6.Galois65537
