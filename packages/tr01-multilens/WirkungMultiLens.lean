/-
  Wirkung — Technical Report #01: Formal Verification Artifact
  Author: David Tom Foss (david@wirku.ng)
  Copyright (c) 2026 Wirkung. All rights reserved.

  General parametric proofs in pure Lean 4 Core (no external libraries).
  Establishes:
    1. Finite state-space pigeonhole obstruction for injective packing
    2. Disjoint bit-field XOR homomorphism on fixed-width machine words
    3. Exact projection recovery under disjoint index partitions over Fin (p + 1)
    4. Commutativity of pointwise modular operators with channel projection
    5. Sibling-preserving destructive erasure of an isolated channel
-/

namespace Wirkung

/-- General finite pigeonhole principle: no injective map exists from a larger
    finite domain into a strictly smaller finite codomain. -/
theorem fin_not_injective_of_lt {m n : Nat} (h : n < m)
    (f : Fin m → Fin n) : ¬ Function.Injective f := by
  induction n generalizing m with
  | zero =>
    intro _
    exact Fin.elim0 (f ⟨0, h⟩)
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      intro hf
      let pivot := f 0
      have neq (i : Fin m) : f i.succ ≠ pivot := by
        intro he
        exact Fin.succ_ne_zero i (hf he)
      let g (i : Fin m) : Fin n :=
        ⟨if (f i.succ).val < pivot.val then (f i.succ).val
         else (f i.succ).val - 1, by
          have hv := (f i.succ).isLt
          have hp := pivot.isLt
          have hn : (f i.succ).val ≠ pivot.val := fun he => neq i (Fin.ext he)
          split <;> omega⟩
      have hg : Function.Injective g := by
        intro i j hij
        have hv : (g i).val = (g j).val := congrArg Fin.val hij
        have hi := (f i.succ).isLt
        have hj := (f j.succ).isLt
        have hni : (f i.succ).val ≠ pivot.val := fun he => neq i (Fin.ext he)
        have hnj : (f j.succ).val ≠ pivot.val := fun he => neq j (Fin.ext he)
        dsimp [g] at hv
        split at hv <;> split at hv <;>
          have he : f i.succ = f j.succ := Fin.ext (by omega) <;>
          exact Fin.ext (by simpa using congrArg Fin.val (hf he))
      exact ih (by omega) g hg

/-- Instantiation: any product state space of size 4096^7 = 2^84 admits no
    injective encoding into a 63-bit payload. -/
theorem state_count_obstruction :
    4096 ^ 7 = 2 ^ 84 ∧
    ∀ f : Fin (4096 ^ 7) → Fin (2 ^ 63), ¬ Function.Injective f := by
  have hlt : 2 ^ 63 < 4096 ^ 7 := by decide
  exact ⟨by decide, fin_not_injective_of_lt hlt⟩

/-- Masked bit-field extraction on arbitrary fixed-width words: bitwise XOR on
    packed words distributes identically over any mask-selected lane without
    inter-lane carry or crosstalk. -/
theorem masked_xor_homomorphism {w : Nat} (mask a b : BitVec w) :
    (a ^^^ b) &&& mask = (a &&& mask) ^^^ (b &&& mask) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases mask.getLsbD i <;> simp

/-- Disjoint bit-field isolation: if two masks have empty intersection, updating
    a word inside `maskA` leaves the projection under `maskB` bit-for-bit
    invariant. -/
theorem disjoint_mask_isolation {w : Nat} (maskA maskB x delta : BitVec w)
    (hdisj : maskA &&& maskB = 0#w) :
    (x ^^^ (delta &&& maskA)) &&& maskB = x &&& maskB := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hd : (maskA &&& maskB).getLsbD i = false := by
    rw [hdisj]
    simp
  simp [BitVec.getLsbD_and] at hd
  cases hmB : maskB.getLsbD i
  · simp [BitVec.getLsbD_and, hmB]
  · have hmA : maskA.getLsbD i = false := by
      cases hmA : maskA.getLsbD i
      · rfl
      · simp [hmA, hmB] at hd
    simp [BitVec.getLsbD_and, BitVec.getLsbD_xor, hmA, hmB]

section ModularPartition

variable {p : Nat}

/-- Carrier over an arbitrary non-trivial modular ring `Z / (p + 1) Z`. -/
abbrev ModCarrier (p : Nat) := Nat → Fin (p + 1)

/-- Channel projection induced by an arbitrary partition map `part : Nat → Nat`. -/
def project (part : Nat → Nat) (ch : Nat) (x : ModCarrier p) : ModCarrier p :=
  fun idx => if part idx = ch then x idx else 0

/-- Pointwise modular operator on the superposed carrier. -/
def applyOp (op : ModCarrier p) (x : ModCarrier p) : ModCarrier p :=
  fun idx => op idx * x idx

/-- Finite additive superposition of `n` channel components. -/
def superpose (xs : Nat → ModCarrier p) : Nat → ModCarrier p
  | 0 => fun _ => 0
  | n + 1 => fun idx => superpose xs n idx + xs n idx

private theorem superpose_eval (part : Nat → Nat) (xs : Nat → ModCarrier p)
    (hsupp : ∀ ch idx, part idx ≠ ch → xs ch idx = 0)
    (n idx : Nat) :
    superpose xs n idx = if part idx < n then xs (part idx) idx else 0 := by
  induction n with
  | zero => simp [superpose]
  | succ n ih =>
    by_cases h : part idx = n
    · subst h
      simp [superpose, ih, Fin.zero_add]
    · have hx : xs n idx = 0 := hsupp n idx h
      by_cases hl : part idx < n
      · have hs : part idx < n + 1 := Nat.lt_succ_of_lt hl
        simp [superpose, ih, hx, hl, hs, Fin.add_zero]
      · have hs : ¬ part idx < n + 1 := by omega
        simp [superpose, ih, hx, hl, hs]

/-- Exact channel recovery: for any modulus `p + 1`, any number of channels `C`,
    and any partition `part`, projecting the additive superposition onto channel
    `ch < C` recovers `xs ch` identically. -/
theorem superposition_projection (part : Nat → Nat) (C : Nat)
    (xs : Nat → ModCarrier p)
    (hsupp : ∀ ch idx, part idx ≠ ch → xs ch idx = 0)
    (ch : Nat) (hch : ch < C) :
    project part ch (superpose xs C) = xs ch := by
  funext idx
  by_cases h : part idx = ch
  · simp [project, h, superpose_eval part xs hsupp, hch]
  · simp [project, h, hsupp ch idx h]

/-- Orthogonal operator homomorphism: pointwise modular operators commute
    identically with every channel projection. -/
theorem orthogonal_operator_homomorphism (part : Nat → Nat) (ch : Nat)
    (op x : ModCarrier p) :
    project part ch (applyOp op x) = applyOp op (project part ch x) := by
  funext idx
  by_cases h : part idx = ch <;> simp [project, applyOp, h, Fin.mul_zero]

/-- In-place destructive erasure of channel `k`. -/
def eraseChannel (part : Nat → Nat) (k : Nat) (x : ModCarrier p) : ModCarrier p :=
  fun idx => x idx - project part k x idx

/-- Sibling-preserving destructive erasure: subtracting a failing channel `k`
    annihilates channel `k` identically while leaving every distinct sibling
    channel `j ≠ k` invariant. -/
theorem destructive_erasure_preserves_siblings (part : Nat → Nat) (k j : Nat)
    (x : ModCarrier p) (hne : j ≠ k) :
    project part k (eraseChannel part k x) = (fun _ => 0) ∧
    project part j (eraseChannel part k x) = project part j x := by
  constructor
  · funext idx
    by_cases hk : part idx = k <;> simp [project, eraseChannel, hk, Fin.sub_self]
  · funext idx
    by_cases hj : part idx = j
    · have hsub (v : Fin (p + 1)) : v - 0 = v := by
        apply Fin.ext
        simp [Fin.sub_def, Nat.mod_eq_of_lt v.isLt]
      simp [project, eraseChannel, hj, hne, hsub]
    · simp [project, hj]

end ModularPartition

end Wirkung
