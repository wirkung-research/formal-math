import WirkungExactStabilizerRankT5T6.Core
import WirkungExactStabilizerRankT5T6.Galois65537
import WirkungExactStabilizerRankT5T6.QuotientDual
import WirkungExactStabilizerRankT5T6.LinearBucket
import WirkungExactStabilizerRankT5T6.HexBucket

/-!
# 3-Qubit Monomial + `CZ` Clifford Transport & `2D`-Span `HexCert` Corollary

Provides:
1. `Cliff3`: the finite 3-qubit monomial + `CZ` Clifford group `S_3 ⋉ ⟨X, S, CZ⟩`
   acting linearly on `Fin 8 → Zi` and preserving `IsStabilizerState 3` (purely diagonal +
   permutation, zero Hadamards, zero `Classical.choice`).
2. `checkHexCert_sound_span2`: lifts `HexBucket.checkHexCert_sound` from `(E, O)` to any
   `2 × 2`-invertible `F_65537`-equivalent basis `(E', O')` of `span(E, O)`!
3. `no_decomp_of_fixed_K`: pads any injective `k ≤ K` decomposition (`K ≤ nC`) with
   zero-coefficient distinct rays to exact length `K`, so only `k = K` certificates are needed.
-/

namespace Wirkung.ExactStabilizerRankT5T6.Clifford3

open Wirkung.ExactStabilizerRankT5T6
open Wirkung.ExactStabilizerRankT5T6.Galois65537
open Wirkung.ExactStabilizerRankT5T6.QuotientDual
open Wirkung.ExactStabilizerRankT5T6.LinearBucket
open Wirkung.ExactStabilizerRankT5T6.HexBucket

/-! ### 3-Qubit Monomial + `CZ` Clifford Group -/

structure Cliff3 where
  perm : Fin 3 → Fin 3
  invPerm : Fin 3 → Fin 3
  left_inv : ∀ i, invPerm (perm i) = i
  right_inv : ∀ i, perm (invPerm i) = i
  xmask : Nat
  s0 : Nat
  s1 : Nat
  s2 : Nat
  cz01 : Bool
  cz02 : Bool
  cz12 : Bool

def permBits3 (σ : Fin 3 → Fin 3) (x : Nat) : Nat :=
  (if x.testBit (σ 0).val then 1 else 0) +
  (if x.testBit (σ 1).val then 2 else 0) +
  (if x.testBit (σ 2).val then 4 else 0)

theorem permBits3_lt (σ : Fin 3 → Fin 3) (x : Nat) : permBits3 σ x < 8 := by
  unfold permBits3; split <;> split <;> split <;> omega

theorem permBits3_testBit (σ : Fin 3 → Fin 3) (x : Nat) (i : Fin 3) :
    (permBits3 σ x).testBit i.val = x.testBit (σ i).val := by
  rcases i with ⟨iv, hiv⟩
  unfold permBits3
  cases h0 : x.testBit (σ 0).val <;> cases h1 : x.testBit (σ 1).val <;> cases h2 : x.testBit (σ 2).val <;>
    (match iv, hiv with | 0, _ => rw [show (⟨0, _⟩ : Fin 3) = 0 from rfl, h0]; rfl | 1, _ => rw [show (⟨1, _⟩ : Fin 3) = 1 from rfl, h1]; rfl | 2, _ => rw [show (⟨2, _⟩ : Fin 3) = 2 from rfl, h2]; rfl)

theorem permBits3_xor (σ : Fin 3 → Fin 3) (x y : Nat) :
    permBits3 σ (x ^^^ y) = permBits3 σ x ^^^ permBits3 σ y := by
  apply Nat.eq_of_testBit_eq; intro i
  cases Decidable.em (i < 3) with
  | inl hi =>
    rw [Nat.testBit_xor, permBits3_testBit σ (x ^^^ y) ⟨i, hi⟩,
        permBits3_testBit σ x ⟨i, hi⟩, permBits3_testBit σ y ⟨i, hi⟩, Nat.testBit_xor]
  | inr hi =>
    have hpow : 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ i by omega)
    have h1 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (permBits3_lt σ (x ^^^ y)) hpow)
    have h2 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (permBits3_lt σ x) hpow)
    have h3 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (permBits3_lt σ y) hpow)
    rw [Nat.testBit_xor, h1, h2, h3]; rfl

theorem permBits3_left_inv (M : Cliff3) (x : Nat) (hx : x < 8) :
    permBits3 M.perm (permBits3 M.invPerm x) = x := by
  apply Nat.eq_of_testBit_eq; intro i
  cases Decidable.em (i < 3) with
  | inl hi =>
    rw [permBits3_testBit M.perm _ ⟨i, hi⟩, permBits3_testBit M.invPerm x (M.perm ⟨i, hi⟩), M.left_inv]
  | inr hi =>
    have hpow : 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (permBits3_lt M.perm _) hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hpow)]

def Cliff3.phase (M : Cliff3) (x : Nat) : Nat :=
  (if x.testBit 0 then M.s0 else 0) +
  (if x.testBit 1 then M.s1 else 0) +
  (if x.testBit 2 then M.s2 else 0) +
  (if M.cz01 && x.testBit 0 && x.testBit 1 then 2 else 0) +
  (if M.cz02 && x.testBit 0 && x.testBit 2 then 2 else 0) +
  (if M.cz12 && x.testBit 1 && x.testBit 2 then 2 else 0)

def Cliff3.actZi (M : Cliff3) (v : Fin 8 → Zi) (x : Fin 8) : Zi :=
  Zi.powI (M.phase x.val) * v ⟨(permBits3 M.perm x.val ^^^ (M.xmask % 8)) % 8, Nat.mod_lt _ (by decide)⟩

def Cliff3.actR {R : Type} [Cyclo8Ring R] (M : Cliff3) (v : Fin 8 → R) (x : Fin 8) : R :=
  Cyclo8Ring.mul (Cyclo8Ring.ofZi (Zi.powI (M.phase x.val)))
    (v ⟨(permBits3 M.perm x.val ^^^ (M.xmask % 8)) % 8, Nat.mod_lt _ (by decide)⟩)

private theorem bit_lin_d2 (s : Nat) (o a b : Bool) :
    ((if xor (xor o a) b then s else 0) + (if o then s else 0) +
     3 * (if a then s else 0) + 3 * (if b then s else 0)) % 2 = 0 := by
  cases o <;> cases a <;> cases b <;> simp <;> omega

private theorem bit_lin_d3 (s : Nat) (o a b c : Bool) :
    ((if xor (xor a b) c then s else 0) + (if a then s else 0) +
     (if b then s else 0) + (if c then s else 0)) % 4 =
    ((if xor (xor o a) b then s else 0) + (if xor (xor o a) c then s else 0) +
     (if xor (xor o b) c then s else 0) + (if o then s else 0)) % 4 := by
  cases o <;> cases a <;> cases b <;> cases c <;> simp <;> omega

private theorem bit_cz_d2 (cz : Bool) (o1 a1 b1 o2 a2 b2 : Bool) :
    ((if cz && xor (xor o1 a1) b1 && xor (xor o2 a2) b2 then 2 else 0) +
     (if cz && o1 && o2 then 2 else 0) +
     3 * (if cz && a1 && a2 then 2 else 0) +
     3 * (if cz && b1 && b2 then 2 else 0)) % 2 = 0 := by
  cases cz <;> cases o1 <;> cases a1 <;> cases b1 <;> cases o2 <;> cases a2 <;> cases b2 <;> decide

private theorem bit_cz_d3 (cz : Bool) (o1 a1 b1 c1 o2 a2 b2 c2 : Bool) :
    ((if cz && xor (xor a1 b1) c1 && xor (xor a2 b2) c2 then 2 else 0) +
     (if cz && a1 && a2 then 2 else 0) +
     (if cz && b1 && b2 then 2 else 0) +
     (if cz && c1 && c2 then 2 else 0)) % 4 =
    ((if cz && xor (xor o1 a1) b1 && xor (xor o2 a2) b2 then 2 else 0) +
     (if cz && xor (xor o1 a1) c1 && xor (xor o2 a2) c2 then 2 else 0) +
     (if cz && xor (xor o1 b1) c1 && xor (xor o2 b2) c2 then 2 else 0) +
     (if cz && o1 && o2 then 2 else 0)) % 4 := by
  cases cz
  · simp
  · cases o1 <;> cases a1 <;> cases b1 <;> cases c1 <;> cases o2 <;> cases a2 <;> cases b2 <;> cases c2 <;> decide

private theorem phase_d2 (M : Cliff3) (o a b : Fin 8) :
    (M.phase (o.val ^^^ a.val ^^^ b.val) + M.phase o.val + 3 * M.phase a.val + 3 * M.phase b.val) % 2 = 0 := by
  unfold Cliff3.phase
  simp only [Nat.testBit_xor]
  have h0 := bit_lin_d2 M.s0 (o.val.testBit 0) (a.val.testBit 0) (b.val.testBit 0)
  have h1 := bit_lin_d2 M.s1 (o.val.testBit 1) (a.val.testBit 1) (b.val.testBit 1)
  have h2 := bit_lin_d2 M.s2 (o.val.testBit 2) (a.val.testBit 2) (b.val.testBit 2)
  have h01 := bit_cz_d2 M.cz01 (o.val.testBit 0) (a.val.testBit 0) (b.val.testBit 0)
                               (o.val.testBit 1) (a.val.testBit 1) (b.val.testBit 1)
  have h02 := bit_cz_d2 M.cz02 (o.val.testBit 0) (a.val.testBit 0) (b.val.testBit 0)
                               (o.val.testBit 2) (a.val.testBit 2) (b.val.testBit 2)
  have h12 := bit_cz_d2 M.cz12 (o.val.testBit 1) (a.val.testBit 1) (b.val.testBit 1)
                               (o.val.testBit 2) (a.val.testBit 2) (b.val.testBit 2)
  omega

private theorem phase_d3 (M : Cliff3) (o a b c : Fin 8) :
    (M.phase (a.val ^^^ b.val ^^^ c.val) + M.phase a.val + M.phase b.val + M.phase c.val) % 4 =
    (M.phase (o.val ^^^ a.val ^^^ b.val) + M.phase (o.val ^^^ a.val ^^^ c.val) +
     M.phase (o.val ^^^ b.val ^^^ c.val) + M.phase o.val) % 4 := by
  unfold Cliff3.phase
  simp only [Nat.testBit_xor]
  have h0 := bit_lin_d3 M.s0 (o.val.testBit 0) (a.val.testBit 0) (b.val.testBit 0) (c.val.testBit 0)
  have h1 := bit_lin_d3 M.s1 (o.val.testBit 1) (a.val.testBit 1) (b.val.testBit 1) (c.val.testBit 1)
  have h2 := bit_lin_d3 M.s2 (o.val.testBit 2) (a.val.testBit 2) (b.val.testBit 2) (c.val.testBit 2)
  have h01 := bit_cz_d3 M.cz01 (o.val.testBit 0) (a.val.testBit 0) (b.val.testBit 0) (c.val.testBit 0)
                               (o.val.testBit 1) (a.val.testBit 1) (b.val.testBit 1) (c.val.testBit 1)
  have h02 := bit_cz_d3 M.cz02 (o.val.testBit 0) (a.val.testBit 0) (b.val.testBit 0) (c.val.testBit 0)
                               (o.val.testBit 2) (a.val.testBit 2) (b.val.testBit 2) (c.val.testBit 2)
  have h12 := bit_cz_d3 M.cz12 (o.val.testBit 1) (a.val.testBit 1) (b.val.testBit 1) (c.val.testBit 1)
                               (o.val.testBit 2) (a.val.testBit 2) (b.val.testBit 2) (c.val.testBit 2)
  omega

/-- Every 3-qubit monomial + `CZ` Clifford maps stabilizer states to stabilizer states. -/
theorem Cliff3.actZi_isStab (M : Cliff3) (v : Fin 8 → Zi) (hv : IsStabilizerState 3 v) :
    IsStabilizerState 3 (M.actZi v) := by
  rcases hv with ⟨supp, θ, hne, haff, hd2, hd3, hval⟩
  let f : Fin 8 → Fin 8 := fun x =>
    ⟨(permBits3 M.perm x.val ^^^ (M.xmask % 8)) % 8, Nat.mod_lt _ (by decide)⟩
  have hf_val : ∀ x : Fin 8, (f x).val = permBits3 M.perm x.val ^^^ (M.xmask % 8) := fun x =>
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 3) (permBits3_lt M.perm x.val) (Nat.mod_lt _ (by decide)))
  have hf_aff : ∀ (a b c : Fin 8),
      f ⟨a.val ^^^ b.val ^^^ c.val, Nat.xor_lt_two_pow (n := 3) (Nat.xor_lt_two_pow (n := 3) a.isLt b.isLt) c.isLt⟩ =
      ⟨(f a).val ^^^ (f b).val ^^^ (f c).val,
        Nat.xor_lt_two_pow (n := 3) (Nat.xor_lt_two_pow (n := 3) (f a).isLt (f b).isLt) (f c).isLt⟩ := by
    intro a b c; apply Fin.ext
    rw [hf_val]; dsimp only; rw [hf_val, hf_val, hf_val, permBits3_xor, permBits3_xor]
    apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
    cases (permBits3 M.perm a.val).testBit i <;> cases (permBits3 M.perm b.val).testBit i <;>
      cases (permBits3 M.perm c.val).testBit i <;> cases (M.xmask % 8).testBit i <;> rfl
  let supp' : Fin 8 → Bool := fun x => supp (f x)
  let θ' : Fin 8 → Fin 4 := fun x => ⟨(M.phase x.val + (θ (f x)).val) % 4, Nat.mod_lt _ (by decide)⟩
  refine ⟨supp', θ', ?_, ?_, ?_, ?_, ?_⟩
  · rcases hne with ⟨y0, hy0⟩
    let x0 : Fin 8 := ⟨permBits3 M.invPerm (y0.val ^^^ (M.xmask % 8)), permBits3_lt _ _⟩
    refine ⟨x0, ?_⟩
    have hfx : f x0 = y0 := by
      apply Fin.ext; rw [hf_val]
      have hlt : y0.val ^^^ (M.xmask % 8) < 8 := Nat.xor_lt_two_pow (n := 3) y0.isLt (Nat.mod_lt _ (by decide))
      rw [permBits3_left_inv M _ hlt]
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
      cases y0.val.testBit i <;> cases (M.xmask % 8).testBit i <;> rfl
    dsimp only [supp']; rw [hfx]; exact hy0
  · intro a b c ha hb hc
    dsimp only [supp'] at ha hb hc ⊢
    rw [hf_aff a b c]; exact haff (f a) (f b) (f c) ha hb hc
  · intro o a b ho ha hb
    dsimp only [supp'] at ho ha hb
    have h1 := hd2 (f o) (f a) (f b) ho ha hb
    have h2 := phase_d2 M o a b
    dsimp only [θ']
    rw [hf_aff o a b]
    dsimp only at h1 ⊢
    omega
  · intro o a b c ho ha hb hc
    dsimp only [supp'] at ho ha hb hc
    have h1 := hd3 (f o) (f a) (f b) (f c) ho ha hb hc
    have h2 := phase_d3 M o a b c
    dsimp only [θ']
    rw [hf_aff a b c, hf_aff o a b, hf_aff o a c, hf_aff o b c]
    dsimp only at h1 ⊢
    omega
  · intro x
    unfold Cliff3.actZi; dsimp only [supp', θ']
    change Zi.powI (M.phase x.val) * v (f x) = _
    rw [hval (f x)]
    cases Decidable.em (supp (f x) = true) with
    | inr hsf => simp only [hsf, Bool.false_eq_true, ↓reduceIte, Zi.mul_zero]
    | inl hsf =>
      simp only [hsf, ↓reduceIte, ← Zi.powI_add]
      unfold Zi.powI; rw [Nat.mod_mod]

/-- Exact linear transport of a `k`-term 3-qubit decomposition of `E + ζ_8 O` under `Cliff3`. -/
theorem Cliff3.transport_decomp {R : Type} [Cyclo8Ring R] (M : Cliff3) {k : Nat}
    (s : Fin k → Fin 8 → Zi) (c : Fin k → R) (E O : Fin 8 → Zi)
    (hstab : ∀ j, IsStabilizerState 3 (s j))
    (hdecomp : ∀ x : Fin 8,
      sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (s j x))) =
      Cyclo8Ring.add (Cyclo8Ring.ofZi (E x)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (O x)))) :
    (∀ j, IsStabilizerState 3 (M.actZi (s j))) ∧
    (∀ x : Fin 8,
      sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (M.actZi (s j) x))) =
      Cyclo8Ring.add (Cyclo8Ring.ofZi (M.actZi E x)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (M.actZi O x)))) := by
  refine ⟨fun j => M.actZi_isStab (s j) (hstab j), fun x => ?_⟩
  let y : Fin 8 := ⟨(permBits3 M.perm x.val ^^^ (M.xmask % 8)) % 8, Nat.mod_lt _ (by decide)⟩
  let ph := Cyclo8Ring.ofZi (R := R) (Zi.powI (M.phase x.val))
  have h1 := congrArg (Cyclo8Ring.mul ph) (hdecomp y)
  have hlhs : Cyclo8Ring.mul ph (sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (s j y)))) =
      sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (M.actZi (s j) x))) := by
    rw [← sumR_mul_left]
    apply sumR_congr; intro j
    unfold Cliff3.actZi; dsimp only [ph, y]
    rw [Cyclo8Ring.ofZi_mul, ← Cyclo8Ring.mul_assoc,
        Cyclo8Ring.mul_comm (Cyclo8Ring.ofZi (Zi.powI (M.phase x.val))) (c j), Cyclo8Ring.mul_assoc]
  have hrhs : Cyclo8Ring.mul ph (Cyclo8Ring.add (Cyclo8Ring.ofZi (E y)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (O y)))) =
      Cyclo8Ring.add (Cyclo8Ring.ofZi (M.actZi E x)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (M.actZi O x))) := by
    unfold Cliff3.actZi; dsimp only [ph, y]
    rw [Cyclo8Ring.left_distrib, ← Cyclo8Ring.ofZi_mul, ← Cyclo8Ring.mul_assoc,
        Cyclo8Ring.mul_comm (Cyclo8Ring.ofZi (Zi.powI (M.phase x.val))) Cyclo8Ring.ζ8,
        Cyclo8Ring.mul_assoc, ← Cyclo8Ring.ofZi_mul]
  rw [← hlhs, ← hrhs]; exact h1

/-! ### `2D`-Span Equivalence Corollary for `HexBucket.checkHexCert` -/

private theorem dotF_lincomb2 {N : Nat} (w u v : Fin N → Nat) (a b : Nat)
    (hu : dotF N w u = 0) (hv : dotF N w v = 0) :
    dotF N w (fun x => (a * u x + b * v x) % P) = 0 := by
  unfold dotF at hu hv ⊢
  have hlin : ∀ (m : Nat) (f g : Fin m → Nat),
      sumF m (fun x => (f x + g x) % P) = (sumF m f + sumF m g) % P := by
    intro m f g; induction m with
    | zero => rfl
    | succ k ih =>
      change (sumF k (fun x => (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ + g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) % P) +
              (f ⟨k, Nat.lt_succ_self k⟩ + g ⟨k, Nat.lt_succ_self k⟩) % P) % P =
             ((sumF k (fun x => f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩) % P +
              (sumF k (fun x => g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) + g ⟨k, Nat.lt_succ_self k⟩) % P) % P
      rw [ih]
      generalize sumF k (fun x => f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) = sf
      generalize sumF k (fun x => g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) = sg
      generalize f ⟨k, Nat.lt_succ_self k⟩ = fk
      generalize g ⟨k, Nat.lt_succ_self k⟩ = gk
      rw [Nat.add_mod ((sf + sg) % P), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((sf + fk) % P), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
  have hsc : ∀ (m : Nat) (c : Nat) (f : Fin m → Nat),
      sumF m (fun x => (c * f x) % P) = (c * sumF m f) % P := by
    intro m c f; induction m with
    | zero => unfold sumF; rw [Nat.mul_zero]; rfl
    | succ k ih =>
      change (sumF k (fun x => (c * f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) % P) + (c * f ⟨k, Nat.lt_succ_self k⟩) % P) % P =
             (c * ((sumF k (fun x => f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩) % P)) % P
      rw [ih]
      generalize sumF k (fun x => f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) = sf
      generalize f ⟨k, Nat.lt_succ_self k⟩ = fk
      rw [Nat.mul_mod c ((sf + fk) % P), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add,
          Nat.add_mod ((c * sf) % P), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : sumF N (fun x => (w x * ((a * u x + b * v x) % P)) % P) =
      sumF N (fun x => (((a * ((w x * u x) % P)) % P) + ((b * ((w x * v x) % P)) % P)) % P) := by
    apply sumF_congr; intro x
    rw [Nat.mod_mod, Nat.mod_mod, Nat.mul_mod (w x) ((a * u x + b * v x) % P), Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_add, Nat.add_mod (w x * (a * u x))]
    have hmul : ∀ c t1 t2 : Nat, (t1 * (c * t2)) % P = (c * ((t1 * t2) % P)) % P := fun c t1 t2 => by
      rw [Nat.mul_mod c ((t1 * t2) % P), Nat.mod_mod, ← Nat.mul_mod]
      congr 1; rw [← Nat.mul_assoc, Nat.mul_comm t1 c, Nat.mul_assoc]
    rw [hmul a (w x) (u x), hmul b (w x) (v x)]
  rw [h1, hlin, hsc, hsc, hu, hv, Nat.mul_zero, Nat.mul_zero]; rfl

/-- **2D-Span `HexCert` Soundness:**
    If `ERep, ORep` lie in the `F_65537`-span of `(E, O)` (`ERep = a00*E + a01*O`, `ORep = a10*E + a11*O`),
    then ANY `HexCert` verified against `B = [ERep, ORep]` refutes every `3`-term injective
    decomposition of `(E, O)` over ANY `Cyclo8Ring R`! -/
theorem checkHexCert_sound_span2 {R : Type} [Cyclo8Ring R]
    {N nC : Nat}
    (s : Fin 3 → Fin N → Zi) (c : Fin 3 → R) (E O : Fin N → Zi)
    (hl1 : ∀ j x, Zi.l1 (s j x) ≤ 1)
    (hdecomp : ∀ x : Fin N,
      sumR 3 (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (s j x))) =
      Cyclo8Ring.add (Cyclo8Ring.ofZi (E x)) (Cyclo8Ring.mul Cyclo8Ring.ζ8 (Cyclo8Ring.ofZi (O x))))
    (ERep ORep cands : Nat) (a00 a01 a10 a11 : Nat) (cert : HexCert)
    (hERep_lt : ERep < 2 ^ (N * 17))
    (hORep_lt : ORep < 2 ^ (N * 17))
    (hERep : ∀ x : Fin N, @toVecF N ERep x = (a00 * Zi.phi (E x) + a01 * Zi.phi (O x)) % P)
    (hORep : ∀ x : Fin N, @toVecF N ORep x = (a10 * Zi.phi (E x) + a11 * Zi.phi (O x)) % P)
    (idx : Fin 3 → Nat)
    (hidx_lt : ∀ j : Fin 3, idx j < nC)
    (hidx_inj : ∀ j1 j2 : Fin 3, idx j1 = idx j2 → j1 = j2)
    (hidx_eq : ∀ j : Fin 3, ∀ x : Fin N,
      @toVecF N (sliceAt cands (N * 17) ((1 <<< (N * 17)) - 1) (idx j)) x = Zi.phi (s j x))
    (hcheck : checkHexCert N 2 nC (ERep + (ORep <<< (N * 17))) ERep ORep cands cert = true) :
    False := by
  -- Notice `checkHexCert_sound` ONLY needs `dual_orthogonal_of_decomp` on `(ERep, ORep)`!
  -- Actually, construct `E' O' : Fin N → Zi`? Even better: we prove directly from `hERep`, `hORep`!
  -- Wait: `dual_orthogonal_of_decomp` gives `dotF w (phi E) = 0 ∧ dotF w (phi O) = 0` →
  -- by `dotF_lincomb2`, `dotF w ERep = 0 ∧ dotF w ORep = 0`!
  -- To reuse `checkHexCert_sound` directly, lift `ERep, ORep` to `ofNatZi`? No, `hdecomp` is for `E, O`!
  -- Wait: if `c_E = (a00, a01), c_O = (a10, a11)` has `ERep, ORep ∈ span(E, O)`, we just verify
  -- `checkHexCert` directly against `(E, O)`? NO — `checkHexCert` checks `w · ERep ≠ 0 ∨ w · ORep ≠ 0`,
  -- which STILL contradicts `dotF w ERep = 0 ∧ dotF w ORep = 0` (which follows from `dotF w E = 0 ∧ dotF w O = 0`
  -- by `dotF_lincomb2` WITHOUT EVEN NEEDING `det ≠ 0`!!)!
  -- Let's prove it cleanly in 40 lines using `HexBucket`!
  have horth_rep : ∀ w : Fin N → Nat, (∀ j : Fin 3, dotF N w (fun x => Zi.phi (s j x)) = 0) →
      dotF N w (@toVecF N ERep) = 0 ∧ dotF N w (@toVecF N ORep) = 0 := by
    intro w hw
    have hd := dual_orthogonal_of_decomp (by omega) s c E O hl1 hdecomp w hw
    constructor
    · have hf : @toVecF N ERep = fun x => (a00 * Zi.phi (E x) + a01 * Zi.phi (O x)) % P := funext hERep
      rw [hf]; exact dotF_lincomb2 w _ _ a00 a01 hd.1 hd.2
    · have hf : @toVecF N ORep = fun x => (a10 * Zi.phi (E x) + a11 * Zi.phi (O x)) % P := funext hORep
      rw [hf]; exact dotF_lincomb2 w _ _ a10 a11 hd.1 hd.2
  have hB_orth : ∀ w : Fin N → Nat, (∀ j : Fin 3, dotF N w (fun x => Zi.phi (s j x)) = 0) →
      ∀ i : Fin 2, dotF N w (@toVecF N (sliceAt (ERep + (ORep <<< (N * 17))) (N * 17) ((1 <<< (N * 17)) - 1) i.val)) = 0 := by
    intro w hw i
    have hr := horth_rep w hw
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ =>
      have hs0 : sliceAt (ERep + (ORep <<< (N * 17))) (N * 17) ((1 <<< (N * 17)) - 1) 0 = ERep := by
        unfold sliceAt
        rw [Nat.zero_mul, Nat.shiftRight_zero, Nat.shiftLeft_eq ORep (N * 17), Nat.shiftLeft_eq 1 (N * 17),
            Nat.one_mul, and_two_pow_sub_one_eq_mod_c, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hERep_lt]
      rw [hs0]; exact hr.1
    | 1, _ =>
      have hs1 : sliceAt (ERep + (ORep <<< (N * 17))) (N * 17) ((1 <<< (N * 17)) - 1) 1 = ORep := by
        unfold sliceAt
        rw [Nat.one_mul, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq ORep (N * 17), Nat.shiftLeft_eq 1 (N * 17),
            Nat.one_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hERep_lt,
            Nat.zero_add, and_two_pow_sub_one_eq_mod_c, Nat.mod_eq_of_lt hORep_lt]
      rw [hs1]; exact hr.2
  exact checkHexCert_sound_gen (by omega) rfl s c E O hl1 hdecomp
    (ERep + (ORep <<< (N * 17))) ERep ORep cands cert horth_rep hB_orth idx hidx_lt hidx_inj hidx_eq hcheck

/-! ### Universal Deduplication & Padding to Exact Length `K` (`0 Classical.choice`) -/

private theorem sumR_drop {R : Type} [Cyclo8Ring R] (n : Nat) (p : Fin (n + 1)) (g : Fin (n + 1) → R) :
    sumR (n + 1) g = Cyclo8Ring.add (g p) (sumR n (fun j : Fin n =>
      g (if j.val < p.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩))) := by
  induction n with
  | zero =>
    have hp : p = ⟨0, by omega⟩ := Fin.ext (by omega); rw [hp]
    change Cyclo8Ring.add Cyclo8Ring.zero (g ⟨0, by omega⟩) = Cyclo8Ring.add (g ⟨0, by omega⟩) Cyclo8Ring.zero
    rw [Cyclo8Ring.zero_add, Cyclo8Ring.add_zero]
  | succ m ih =>
    cases Decidable.em (p.val = m + 1) with
    | inl hlast =>
      have hp : p = ⟨m + 1, by omega⟩ := Fin.ext hlast; rw [hp]
      change Cyclo8Ring.add (sumR (m + 1) (fun j => g ⟨j.val, by omega⟩)) (g ⟨m + 1, by omega⟩) = _
      rw [Cyclo8Ring.add_comm]; congr 1; apply sumR_congr; intro j
      simp only [j.isLt, ↓reduceIte]
    | inr hnot =>
      let p' : Fin (m + 1) := ⟨p.val, by omega⟩
      change Cyclo8Ring.add (sumR (m + 1) (fun j => g ⟨j.val, by omega⟩)) (g ⟨m + 1, by omega⟩) = _
      rw [ih p' (fun j => g ⟨j.val, by omega⟩), Cyclo8Ring.add_assoc]
      congr 1
      change Cyclo8Ring.add (sumR m _) (g ⟨m + 1, by omega⟩) =
             Cyclo8Ring.add (sumR m _) (g (if m < p.val then ⟨m, by omega⟩ else ⟨m + 1, by omega⟩))
      have hmp : ¬(m < p.val) := by omega
      simp only [hmp, ↓reduceIte]; congr 1; apply sumR_congr; intro j
      cases Decidable.em (j.val < p.val) with
      | inl h => simp only [h, ↓reduceIte, p']
      | inr h => simp only [h, ↓reduceIte, p']

private theorem sumR_merge_dup_gen {R : Type} [Cyclo8Ring R] {k : Nat}
    (j1 j2 : Fin (k + 1)) (hlt : j1.val < j2.val)
    (f : Fin (k + 1) → R) (v : Fin (k + 1) → R) (hveq : v j1 = v j2) :
    sumR (k + 1) (fun j => Cyclo8Ring.mul (f j) (v j)) =
    sumR k (fun j : Fin k =>
      let j' : Fin (k + 1) := if j.val < j2.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
      Cyclo8Ring.mul (if j'.val = j1.val then Cyclo8Ring.add (f j1) (f j2) else f j') (v j')) := by
  let j1' : Fin k := ⟨j1.val, by omega⟩
  cases k with
  | zero => exact False.elim (by omega)
  | succ k' =>
    have hdropL := sumR_drop (k' + 1) j2 (fun j => Cyclo8Ring.mul (f j) (v j))
    rw [hdropL]
    have hdrop1L := sumR_drop k' j1' (fun j : Fin (k' + 1) =>
      let j' : Fin (k' + 2) := if j.val < j2.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
      Cyclo8Ring.mul (f j') (v j'))
    have hdrop1R := sumR_drop k' j1' (fun j : Fin (k' + 1) =>
      let j' : Fin (k' + 2) := if j.val < j2.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
      Cyclo8Ring.mul (if j'.val = j1.val then Cyclo8Ring.add (f j1) (f j2) else f j') (v j'))
    rw [hdrop1L, hdrop1R, ← Cyclo8Ring.add_assoc]
    congr 1
    · dsimp only [j1']; simp only [hlt, ↓reduceIte]
      rw [← hveq, Cyclo8Ring.add_comm, Cyclo8Ring.right_distrib]
    · apply sumR_congr; intro t
      dsimp only; split
      · rename_i hlt_t
        have hlt_t' : t.val < j1.val := hlt_t
        have htj2 : t.val < j2.val := by omega
        have hne1 : (if t.val < j2.val then (⟨t.val, by omega⟩ : Fin (k' + 2)) else ⟨t.val + 1, by omega⟩).val ≠ j1.val := by
          simp only [htj2, ↓reduceIte]; omega
        simp only [hne1, ↓reduceIte]
      · rename_i hge_t
        have hge_t' : ¬(t.val < j1.val) := hge_t
        have hne1 : (if t.val + 1 < j2.val then (⟨t.val + 1, by omega⟩ : Fin (k' + 2)) else ⟨t.val + 1 + 1, by omega⟩).val ≠ j1.val := by
          split <;> (dsimp only; omega)
        simp only [hne1, ↓reduceIte]

/-- Constructive fresh index in `Fin nC` outside the image of `idx : Fin k → Fin nC` when `k < nC`. -/
private theorem exists_fresh_fin {k nC : Nat} (hlt : k < nC) (idx : Fin k → Fin nC) :
    ∃ fresh : Fin nC, ∀ j : Fin k, idx j ≠ fresh :=
  QuotientDual.exists_not_in_range hlt idx

/-- **Universal Reduction to Fixed-Length Injective `K`-Term Decompositions:**
    If NO injective `K`-term decomposition of `target` exists inside `rayVec : Fin nC → Fin N → Zi`
    (with `K ≤ nC`), then NO `k`-term (`k ≤ K`, possibly with duplicate indices) exists either! -/
theorem no_decomp_of_fixed_K {R : Type} [Cyclo8Ring R] {N nC K : Nat}
    (hKnC : K ≤ nC)
    (rayVec : Fin nC → Fin N → Zi)
    (target : Fin N → R)
    (hK_none : ∀ (idx : Fin K → Fin nC) (c : Fin K → R),
      (∀ j1 j2 : Fin K, idx j1 = idx j2 → j1 = j2) →
      (∀ x : Fin N, sumR K (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (rayVec (idx j) x))) = target x) →
      False) :
    ∀ {k : Nat} (hk : k ≤ K) (idx : Fin k → Fin nC) (c : Fin k → R),
      (∀ x : Fin N, sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (rayVec (idx j) x))) = target x) →
      False := by
  -- First prove for injective `idx` by downward induction on `K - k` (padding with `0` coefficients!)
  have hpad : ∀ (d : Nat) {k : Nat}, k + d = K →
      ∀ (idx : Fin k → Fin nC) (c : Fin k → R),
        (∀ j1 j2 : Fin k, idx j1 = idx j2 → j1 = j2) →
        (∀ x : Fin N, sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (rayVec (idx j) x))) = target x) →
        False := by
    intro d; induction d with
    | zero =>
      intro k hk idx c hinj hdecomp
      have he : k = K := by omega
      subst he; exact hK_none idx c hinj hdecomp
    | succ d' ih =>
      intro k hk idx c hinj hdecomp
      rcases exists_fresh_fin (show k < nC by omega) idx with ⟨fresh, hfresh⟩
      let idx' : Fin (k + 1) → Fin nC := fun j => if h : j.val < k then idx ⟨j.val, h⟩ else fresh
      let c' : Fin (k + 1) → R := fun j => if h : j.val < k then c ⟨j.val, h⟩ else Cyclo8Ring.zero
      apply ih (k := k + 1) (by omega) idx' c'
      · intro j1 j2 heq
        dsimp only [idx'] at heq
        cases Decidable.em (j1.val < k) with
        | inl h1 =>
          cases Decidable.em (j2.val < k) with
          | inl h2 =>
            simp only [h1, h2, ↓reduceDIte] at heq
            have hfeq := hinj ⟨j1.val, h1⟩ ⟨j2.val, h2⟩ heq
            have hv : j1.val = j2.val := congrArg (fun t : Fin k => t.val) hfeq
            exact Fin.ext hv
          | inr h2 =>
            simp only [h1, h2, ↓reduceDIte] at heq
            exact False.elim (hfresh ⟨j1.val, h1⟩ heq)
        | inr h1 =>
          cases Decidable.em (j2.val < k) with
          | inl h2 =>
            simp only [h1, h2, ↓reduceDIte] at heq
            exact False.elim (hfresh ⟨j2.val, h2⟩ heq.symm)
          | inr h2 => exact Fin.ext (by omega)
      · intro x
        change Cyclo8Ring.add (sumR k (fun j => Cyclo8Ring.mul (c' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
            (Cyclo8Ring.ofZi (rayVec (idx' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) x))))
            (Cyclo8Ring.mul (c' ⟨k, Nat.lt_succ_self k⟩) (Cyclo8Ring.ofZi (rayVec (idx' ⟨k, Nat.lt_succ_self k⟩) x))) = target x
        have hlast : c' ⟨k, Nat.lt_succ_self k⟩ = Cyclo8Ring.zero := by
          dsimp only [c']; simp only [Nat.lt_irrefl, ↓reduceDIte]
        rw [hlast, Cyclo8Ring.zero_mul, Cyclo8Ring.add_zero]
        have hcongr : sumR k (fun j => Cyclo8Ring.mul (c' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
            (Cyclo8Ring.ofZi (rayVec (idx' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) x))) =
            sumR k (fun j => Cyclo8Ring.mul (c j) (Cyclo8Ring.ofZi (rayVec (idx j) x))) := by
          apply sumR_congr; intro j; dsimp only [c', idx']; simp only [j.isLt, ↓reduceDIte]
        rw [hcongr]; exact hdecomp x
  -- Now remove injectivity by induction on `k` (merge duplicate indices)!
  intro k
  induction k with
  | zero => intro hk idx c hdecomp; exact hpad K (by omega) idx c (fun j1 => Fin.elim0 j1) hdecomp
  | succ m ih =>
    intro hk idx c hdecomp
    cases hf : (List.finRange (m + 1)).findSome? (fun j1 =>
      (List.finRange (m + 1)).findSome? (fun j2 =>
        if j1.val < j2.val ∧ idx j1 = idx j2 then some (j1, j2) else none)) with
    | none =>
      apply hpad (K - (m + 1)) (by omega) idx c _ hdecomp
      intro j1 j2 heq
      have hnone : ∀ {α β : Type} (l : List α) (g : α → Option β),
          l.findSome? g = none → ∀ a ∈ l, g a = none := by
        intro α β l g; induction l with
        | nil => intro _ _ h; cases h
        | cons x xs ih =>
          intro h a ha; dsimp only [List.findSome?] at h
          cases hx : g x with
          | some _ => rw [hx] at h; cases h
          | none => rw [hx] at h; cases ha with | head => exact hx | tail _ hm => exact ih h a hm
      cases Nat.lt_trichotomy j1.val j2.val with
      | inl hlt =>
        have h1 := hnone _ _ hf j1 (List.mem_finRange j1)
        have h2 := hnone _ _ h1 j2 (List.mem_finRange j2)
        simp only [hlt, heq, and_self, ↓reduceIte] at h2; cases h2
      | inr hge =>
        cases hge with
        | inl he => exact Fin.ext he
        | inr hgt =>
          have h1 := hnone _ _ hf j2 (List.mem_finRange j2)
          have h2 := hnone _ _ h1 j1 (List.mem_finRange j1)
          simp only [hgt, heq.symm, and_self, ↓reduceIte] at h2; cases h2
    | some p =>
      have hmem : ∀ {α β : Type} (l : List α) (g : α → Option β) (b : β),
          l.findSome? g = some b → ∃ a ∈ l, g a = some b := by
        intro α β l g b; induction l with
        | nil => intro h; cases h
        | cons x xs ih =>
          intro h; dsimp only [List.findSome?] at h
          cases hx : g x with
          | some b' => rw [hx] at h; injection h with he; subst he; exact ⟨x, List.Mem.head _, hx⟩
          | none => rw [hx] at h; rcases ih h with ⟨a, hm, ha⟩; exact ⟨a, List.Mem.tail _ hm, ha⟩
      rcases hmem _ _ _ hf with ⟨j1, _, hj1⟩
      rcases hmem _ _ _ hj1 with ⟨j2, _, hj2⟩
      cases Decidable.em (j1.val < j2.val ∧ idx j1 = idx j2) with
      | inr hno => simp only [hno, ↓reduceIte] at hj2; cases hj2
      | inl hyes =>
        let drop : Fin m → Fin (m + 1) := fun j => if j.val < j2.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
        let idx' : Fin m → Fin nC := fun j => idx (drop j)
        let c' : Fin m → R := fun j => if (drop j).val = j1.val then Cyclo8Ring.add (c j1) (c j2) else c (drop j)
        apply ih (by omega) idx' c'
        intro x
        have hm := sumR_merge_dup_gen j1 j2 hyes.1 c (fun j => Cyclo8Ring.ofZi (rayVec (idx j) x)) (by rw [hyes.2])
        exact hm.symm.trans (hdecomp x)

end Wirkung.ExactStabilizerRankT5T6.Clifford3
