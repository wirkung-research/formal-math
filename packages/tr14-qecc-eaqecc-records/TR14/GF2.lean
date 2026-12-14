/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import TR14.Cover
namespace TR14.GF2
set_option autoImplicit false
set_option maxHeartbeats 0

local instance (priority := 2000) : LawfulBEq Nat where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl
local instance (priority := 2500) : EquivBEq Nat := instEquivBEqOfLawfulBEq
local instance (priority := 2500) : ReflBEq Nat where rfl := decide_eq_true rfl

abbrev Pair := Bool × Bool
abbrev Row := Nat → Pair
abbrev Matrix := Nat → Row

def pzero : Pair := (false, false)
def padd (a b : Pair) : Pair := (xor a.1 b.1, xor a.2 b.2)
def pscale (s : Bool) (a : Pair) : Pair := if s then a else pzero
def bracket (a b : Pair) : Bool := xor (a.1 && b.2) (a.2 && b.1)

theorem bracket_add (a b v : Pair) :
    bracket (padd a b) v = xor (bracket a v) (bracket b v) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨v1, v2⟩ := v
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases v1 <;> cases v2 <;> rfl

theorem bracket_scale (s : Bool) (a v : Pair) :
    bracket (pscale s a) v = (s && bracket a v) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨v1, v2⟩ := v
  cases s <;> cases a1 <;> cases a2 <;> cases v1 <;> cases v2 <;> rfl

structure Atom where
  site : Nat
  value : Pair
deriving Inhabited, DecidableEq

def syndrome (h : Row) : List Atom → Bool
  | [] => false
  | a :: t => xor (bracket (h a.site) a.value) (syndrome h t)

theorem syn_zero (e : List Atom) : syndrome (fun _ => pzero) e = false := by
  induction e with
  | nil => rfl
  | cons a t ih => simp only [syndrome, ih]; cases a.value.1 <;> cases a.value.2 <;> rfl

theorem syn_add (a b : Row) (e : List Atom) :
    syndrome (fun j => padd (a j) (b j)) e = xor (syndrome a e) (syndrome b e) := by
  induction e with
  | nil => rfl
  | cons h t ih =>
    simp only [syndrome, bracket_add, ih]
    cases bracket (a h.site) h.value <;> cases bracket (b h.site) h.value <;>
      cases syndrome a t <;> cases syndrome b t <;> rfl

theorem syn_scale (s : Bool) (a : Row) (e : List Atom) :
    syndrome (fun j => pscale s (a j)) e = (s && syndrome a e) := by
  induction e with
  | nil => cases s <;> rfl
  | cons h t ih =>
    simp only [syndrome, bracket_scale, ih]
    cases s <;> cases bracket (a h.site) h.value <;> cases syndrome a t <;> rfl

theorem syn_agree (a b : Row) (e : List Atom) (h : ∀ t ∈ e, a t.site = b t.site) :
    syndrome a e = syndrome b e := by
  induction e with
  | nil => rfl
  | cons t ts ih =>
    rw [syndrome, syndrome, h t List.mem_cons_self,
      ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

def encode (h : Matrix) (c : Nat → Bool) : Nat → Row
  | 0 => fun _ => pzero
  | i + 1 => fun j => padd (pscale (c i) (h i j)) (encode h c i j)

def normal (h : Matrix) (r : Nat) (e : List Atom) : Prop :=
  ∀ i, i < r → syndrome (h i) e = false

theorem syn_span (h : Matrix) (c : Nat → Bool) (r : Nat) (e : List Atom) (ok : normal h r e) :
    syndrome (encode h c r) e = false := by
  induction r with
  | zero => exact syn_zero e
  | succ r ih =>
    change syndrome (fun j => padd (pscale (c r) (h r j)) (encode h c r j)) e = false
    rw [syn_add, syn_scale, ok r (by omega), ih (fun i hi => ok i (by omega))]
    cases c r <;> rfl

/-- Bit-packed binary linear combinations across many detectors simultaneously. -/
abbrev Packed := Nat × Nat
def unpack (p : Packed) (b : Nat) : Pair := (p.1.testBit b, p.2.testBit b)

def sums (h : Matrix) (c : Nat → Nat) (j : Nat) : Nat → Packed
  | 0 => (0, 0)
  | r + 1 =>
    let prev := sums h c j r
    let cr := c r
    let x := if (h r j).1 then prev.1 ^^^ cr else prev.1
    let z := if (h r j).2 then prev.2 ^^^ cr else prev.2
    (x, z)

theorem unpack_sums (h : Matrix) (c : Nat → Nat) (j r b : Nat) :
    unpack (sums h c j r) b = encode h (fun u => (c u).testBit b) r j := by
  induction r with
  | zero => simp [sums, encode, pzero, unpack]
  | succ r ih =>
    have hx : (sums h c j r).1.testBit b = (encode h (fun u => (c u).testBit b) r j).1 :=
      congrArg Prod.fst ih
    have hz : (sums h c j r).2.testBit b = (encode h (fun u => (c u).testBit b) r j).2 :=
      congrArg Prod.snd ih
    apply Prod.ext
    · simp only [sums, unpack, encode, padd, pscale, pzero]
      by_cases hc : (c r).testBit b = true
      · cases hr : (h r j).1 <;> simp [hc, hr, hx, Nat.testBit_xor, Bool.xor_comm]
      · have hcf : (c r).testBit b = false := by cases h' : (c r).testBit b <;> simp_all
        cases (h r j).1 <;> simp [hcf, hx, Nat.testBit_xor]
    · simp only [sums, unpack, encode, padd, pscale, pzero]
      by_cases hc : (c r).testBit b = true
      · cases hr : (h r j).2 <;> simp [hc, hr, hz, Nat.testBit_xor, Bool.xor_comm]
      · have hcf : (c r).testBit b = false := by cases h' : (c r).testBit b <;> simp_all
        cases (h r j).2 <;> simp [hcf, hz, Nat.testBit_xor]

def rowBracket (a b : Row) : Nat → Bool
  | 0 => false
  | n + 1 => xor (bracket (a n) (b n)) (rowBracket a b n)

def canonGram (dimIso i j : Nat) : Bool :=
  if i < dimIso || j < dimIso then false
  else
    let a := i - dimIso
    let b := j - dimIso
    (a / 2 == b / 2) && (a != b)

def matMulH (P : Nat → Nat → Bool) (H : Matrix) (r : Nat) (i : Nat) : Row :=
  encode H (P i) r

def matMulBool (A B : Nat → Nat → Bool) (r i j : Nat) : Bool :=
  (List.range r).foldl (fun acc t => xor acc (A i t && B t j)) false

def isIdent (A : Nat → Nat → Bool) (r : Nat) : Bool :=
  (List.range r).all fun i => (List.range r).all fun j => A i j == (i == j)

def checkFullRank (H : Matrix) (Rinv : Nat → Nat → Pair) (r n : Nat) : Bool :=
  (List.range r).all fun i => (List.range r).all fun j =>
    rowBracket (H i) (Rinv j) n == (i == j)

def checkSelfOrth (H : Matrix) (r n : Nat) : Bool :=
  (List.range r).all fun i => (List.range i).all fun j =>
    rowBracket (H i) (H j) n == false

def checkGramCanon (H PH : Matrix) (P Pinv : Nat → Nat → Bool) (r n c : Nat) : Bool :=
  isIdent (matMulBool P Pinv r) r &&
  ((List.range r).all fun i => (List.range n).all fun j => PH i j == matMulH P H r i j) &&
  let dimIso := r - 2 * c
  (List.range r).all fun i => (List.range r).all fun j =>
    rowBracket (PH i) (PH j) n == canonGram dimIso i j

def validSites (n : Nat) (e : List Atom) : Prop :=
  ∀ a ∈ e, a.site < n ∧ a.value ≠ pzero

def siteNodup (e : List Atom) : Prop := (e.map Atom.site).Nodup

def rowOfAtoms (e : List Atom) (j : Nat) : Pair :=
  match e.find? (fun a => a.site == j) with
  | none => pzero
  | some a => a.value

theorem witness_not_in_span (H : Matrix) (r : Nat) (w dualW : List Atom)
    (hDualNorm : normal H r dualW)
    (hAnti : syndrome (rowOfAtoms w) dualW = true) :
    ¬ ∃ c, ∀ j, encode H c r j = rowOfAtoms w j := by
  rintro ⟨c, hc⟩
  have h1 : syndrome (encode H c r) dualW = false := syn_span H c r dualW hDualNorm
  have h2 : syndrome (encode H c r) dualW = syndrome (rowOfAtoms w) dualW :=
    syn_agree _ _ dualW (fun t _ => hc t.site)
  rw [h2, hAnti] at h1
  exact Bool.noConfusion h1

def mapError (perm : Nat → Nat) (e : List Atom) : List Atom :=
  e.map fun a => ⟨perm a.site, a.value⟩

theorem syn_perm (h h' : Row) (perm : Nat → Nat) (e : List Atom)
    (hEq : ∀ a ∈ e, h (perm a.site) = h' a.site) :
    syndrome h (mapError perm e) = syndrome h' e := by
  induction e with
  | nil => rfl
  | cons a t ih =>
    change xor (bracket (h (perm a.site)) a.value) (syndrome h (mapError perm t)) =
      xor (bracket (h' a.site) a.value) (syndrome h' t)
    rw [hEq a List.mem_cons_self, ih (fun u hu => hEq u (List.mem_cons_of_mem _ hu))]

theorem normal_perm (H : Matrix) (r n : Nat) (perm : Nat → Nat) (A : Nat → Nat → Bool)
    (hAut : ∀ i < r, ∀ j < n, H i (perm j) = encode H (A i) r j)
    (e : List Atom) (hv : validSites n e) (hn : normal H r e) :
    normal H r (mapError perm e) := by
  intro i hi
  rw [syn_perm (H i) (encode H (A i) r) perm e (fun a ha => hAut i hi a.site (hv a ha).1)]
  exact syn_span H (A i) r e hn

theorem mapError_length (perm : Nat → Nat) (e : List Atom) :
    (mapError perm e).length = e.length := by
  simp [mapError]

theorem mapError_valid (perm : Nat → Nat) (n : Nat) (hRange : ∀ j < n, perm j < n)
    (e : List Atom) (hv : validSites n e) : validSites n (mapError perm e) := by
  intro a ha
  rcases List.mem_map.mp ha with ⟨u, hu, rfl⟩
  exact ⟨hRange u.site (hv u hu).1, (hv u hu).2⟩

theorem mapError_nodup (perm : Nat → Nat) (n : Nat)
    (hInj : ∀ a < n, ∀ b < n, perm a = perm b → a = b)
    (e : List Atom) (hv : validSites n e) (hnd : siteNodup e) : siteNodup (mapError perm e) := by
  unfold siteNodup mapError at *
  rw [List.map_map]
  induction e with
  | nil => simp
  | cons u t ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hvu := hv u List.mem_cons_self
    have hvt : validSites n t := fun a ha => hv a (List.mem_cons_of_mem _ ha)
    refine List.nodup_cons.mpr ⟨?_, ih hvt hnd'.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hx, heq⟩
    have hux : x.site = u.site := hInj x.site (hvt x hx).1 u.site hvu.1 heq
    exact hnd'.1 (List.mem_map.mpr ⟨x, hx, hux⟩)

def usedBits (p : Packed) : Nat := p.1 ||| p.2

private theorem filter_site_lt (p : Nat) (v : Pair) (e : List Atom) (hvp : ⟨p, v⟩ ∈ e) :
    (e.filter (fun a => a.site != p)).length < e.length := by
  induction e with
  | nil => cases hvp
  | cons a t ih =>
    rcases List.mem_cons.mp hvp with rfl | ht
    · simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := List.length_filter_le (fun a : Atom => a.site != p) t
      omega
    · by_cases eq : a.site = p
      · simp only [List.filter_cons, eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have := List.length_filter_le (fun a : Atom => a.site != p) t
        omega
      · simp only [List.filter_cons, bne_iff_ne, ne_eq, eq, not_false_eq_true, ↓reduceIte, List.length_cons]
        have := ih ht
        omega

private theorem syn_single_hit (det : Row) (p : Nat) (v : Pair) (e : List Atom)
    (hnd : siteNodup e) (hvp : ⟨p, v⟩ ∈ e)
    (hOther : ∀ a ∈ e, a.site ≠ p → det a.site = pzero) :
    syndrome det e = bracket (det p) v := by
  induction e with
  | nil => cases hvp
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hvp with rfl | ht
    · simp only [syndrome]
      have ht0 : syndrome det t = false := by
        have hzt : ∀ u ∈ t, det u.site = pzero := fun u hu =>
          hOther u (List.mem_cons_of_mem _ hu) (fun eq => hnd'.1 (List.mem_map.mpr ⟨u, hu, eq⟩))
        exact (syn_agree det (fun _ => pzero) t hzt).trans (syn_zero t)
      rw [ht0]; cases bracket (det p) v <;> rfl
    · have hne : a.site ≠ p := fun eq => hnd'.1 (List.mem_map.mpr ⟨⟨p, v⟩, ht, eq.symm⟩)
      have ha0 : det a.site = pzero := hOther a List.mem_cons_self hne
      have hbr0 : bracket pzero a.value = false := by cases a.value.1 <;> cases a.value.2 <;> rfl
      simp only [syndrome, ha0, hbr0, Bool.false_xor]
      exact ih hnd'.2 ht (fun u hu hune => hOther u (List.mem_cons_of_mem _ hu) hune)

theorem pure_anchor_refute
    (H : Matrix) (r n d p : Nat)
    (coef : Nat → Nat) (checks : Array Packed)
    (axis0 axis1 : Nat) (siteOf : Nat → Nat) (idxOf : Nat → Nat)
    (zeroMasks : Array Nat)
    (hRep : ∀ j < n, sums H coef j r = checks[j]!)
    (hIdx : ∀ j < n, j ≠ p → idxOf j < n - 1 ∧ siteOf (idxOf j) = j)
    (hZero : ∀ u < n - 1, (zeroMasks[u]! &&& usedBits checks[siteOf u]!) = 0)
    (hAx0 : checks[p]!.1 = axis0 ∧ (axis0 &&& checks[p]!.2) = 0)
    (hAx1 : checks[p]!.2 = axis1 ∧ (axis1 &&& checks[p]!.1) = 0)
    (hCov0 : cover zeroMasks (n - 1) (d - 2) axis0 = true)
    (hCov1 : cover zeroMasks (n - 1) (d - 2) axis1 = true)
    (e : List Atom) (hv : validSites n e) (hnd : siteNodup e) (hn : normal H r e)
    (hLen : e.length < d) (hMem : ∃ v, ⟨p, v⟩ ∈ e) : False := by
  rcases hMem with ⟨v, hvp⟩
  have hv_ne : v ≠ pzero := (hv ⟨p, v⟩ hvp).2
  let tail := e.filter (fun a => a.site != p)
  have hTailLen : tail.length ≤ d - 2 := by
    have := filter_site_lt p v e hvp
    change (e.filter (fun a => a.site != p)).length ≤ d - 2
    omega
  let tailIdx := tail.map (fun a => idxOf a.site)
  have hTailBound : ∀ u ∈ tailIdx, u < n - 1 := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨a, ha, rfl⟩
    obtain ⟨hae, hne⟩ := List.mem_filter.mp ha
    exact (hIdx a.site (hv a hae).1 (by simpa using hne)).1
  have hTailIdxLen : tailIdx.length ≤ d - 2 := by simpa [tailIdx] using hTailLen
  have pick : ∃ b, (unpack checks[p]! b = (true, false) ∧ v.2 = true ∨
                    unpack checks[p]! b = (false, true) ∧ v.1 = true) ∧
                   (∀ a ∈ tail, unpack checks[a.site]! b = pzero) := by
    by_cases hv2 : v.2 = true
    · obtain ⟨b, hbAx, hbMask⟩ := cover_sound zeroMasks (n - 1) (d - 2) axis0 hCov0 tailIdx hTailBound hTailIdxLen
      refine ⟨b, Or.inl ⟨?_, hv2⟩, ?_⟩
      · have h1 : checks[p]!.1.testBit b = true := hAx0.1 ▸ hbAx
        have h0 := congrArg (fun x : Nat => x.testBit b) hAx0.2
        simp only [Nat.testBit_and, Nat.zero_testBit, hbAx, Bool.true_and] at h0
        exact Prod.ext h1 h0
      · intro a ha
        obtain ⟨hae, hne⟩ := List.mem_filter.mp ha
        have hne' : a.site ≠ p := by simpa using hne
        obtain ⟨hidxLt, hsiteEq⟩ := hIdx a.site (hv a hae).1 hne'
        have hm : zeroMasks[idxOf a.site]!.testBit b = true :=
          hbMask (idxOf a.site) (List.mem_map.mpr ⟨a, ha, rfl⟩)
        have hz := congrArg (fun x : Nat => x.testBit b) (hZero (idxOf a.site) hidxLt)
        rw [hsiteEq] at hz
        simp only [usedBits, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, hm, Bool.true_and,
          Bool.or_eq_false_iff] at hz
        exact Prod.ext hz.1 hz.2
    · have hv1 : v.1 = true := by
        cases h1 : v.1 <;> cases h2 : v.2
        · exfalso; exact hv_ne (Prod.ext h1 h2)
        · simp [h2] at hv2
        · rfl
        · rfl
      obtain ⟨b, hbAx, hbMask⟩ := cover_sound zeroMasks (n - 1) (d - 2) axis1 hCov1 tailIdx hTailBound hTailIdxLen
      refine ⟨b, Or.inr ⟨?_, hv1⟩, ?_⟩
      · have h2 : checks[p]!.2.testBit b = true := hAx1.1 ▸ hbAx
        have h0 := congrArg (fun x : Nat => x.testBit b) hAx1.2
        simp only [Nat.testBit_and, Nat.zero_testBit, hbAx, Bool.true_and] at h0
        exact Prod.ext h0 h2
      · intro a ha
        obtain ⟨hae, hne⟩ := List.mem_filter.mp ha
        have hne' : a.site ≠ p := by simpa using hne
        obtain ⟨hidxLt, hsiteEq⟩ := hIdx a.site (hv a hae).1 hne'
        have hm : zeroMasks[idxOf a.site]!.testBit b = true :=
          hbMask (idxOf a.site) (List.mem_map.mpr ⟨a, ha, rfl⟩)
        have hz := congrArg (fun x : Nat => x.testBit b) (hZero (idxOf a.site) hidxLt)
        rw [hsiteEq] at hz
        simp only [usedBits, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, hm, Bool.true_and,
          Bool.or_eq_false_iff] at hz
        exact Prod.ext hz.1 hz.2
  rcases pick with ⟨b, hAtP, hAtTail⟩
  let det : Row := encode H (fun u => (coef u).testBit b) r
  have hDetEq : ∀ j < n, det j = unpack checks[j]! b := by
    intro j hj
    have h1 := unpack_sums H coef j r b
    rw [hRep j hj] at h1
    exact h1.symm
  have hSyn0 : syndrome det e = false := syn_span H (fun u => (coef u).testBit b) r e hn
  have hBrP : bracket (det p) v = true := by
    rw [hDetEq p (hv ⟨p, v⟩ hvp).1]
    rcases hAtP with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]; simp [bracket, h2]
    · rw [h1]; simp [bracket, h2]
  have hOtherZero : ∀ a ∈ e, a.site ≠ p → det a.site = pzero := fun a ha hne => by
    rw [hDetEq a.site (hv a ha).1]
    exact hAtTail a (List.mem_filter.mpr ⟨ha, by simpa using hne⟩)
  have hSynTrue : syndrome det e = true := by
    rw [syn_single_hit det p v e hnd hvp hOtherZero, hBrP]
  rw [hSynTrue] at hSyn0
  exact Bool.noConfusion hSyn0

def entry2 (axis : Nat) (v : Pair) : Bool := if axis = 0 then v.1 else v.2
def unit2 (j a : Nat) : Row := fun i =>
  if i = j then (if a = 0 then (false, true) else (true, false)) else pzero

theorem read_bracket2 (a : Nat) (v : Pair) :
    bracket (if a = 0 then (false, true) else (true, false)) v = entry2 a v := by
  obtain ⟨x, y⟩ := v
  by_cases ha : a = 0 <;> cases x <;> cases y <;> simp [ha, entry2, bracket]

theorem unit2_empty (j a : Nat) (e : List Atom) (h : j ∉ e.map Atom.site) :
    syndrome (unit2 j a) e = false := by
  induction e with
  | nil => rfl
  | cons u t ih =>
    have ne : u.site ≠ j := fun eq => h (List.mem_map.mpr ⟨u, List.mem_cons_self, eq⟩)
    have ht : j ∉ t.map Atom.site := fun hm => h (List.mem_cons_of_mem _ hm)
    simp only [syndrome, unit2, ne, ↓reduceIte, ih ht]
    cases u.value.1 <;> cases u.value.2 <;> rfl

theorem read_unit2 (j a : Nat) (e : List Atom) (h : siteNodup e) :
    syndrome (unit2 j a) e = entry2 a (rowOfAtoms e j) := by
  induction e with
  | nil => by_cases ha : a = 0 <;> simp [syndrome, rowOfAtoms, entry2, pzero, ha]
  | cons u t ih =>
    have ht := List.nodup_cons.mp h
    by_cases ne : u.site = j
    · subst ne
      simp only [syndrome, unit2, ↓reduceIte, unit2_empty _ _ _ ht.1, read_bracket2, rowOfAtoms,
        List.find?_cons, beq_self_eq_true]
      cases entry2 a u.value <;> rfl
    · have hbeq : (u.site == j) = false := beq_false_of_ne ne
      have hb0 : bracket pzero u.value = false := by cases u.value.1 <;> cases u.value.2 <;> rfl
      simp only [syndrome, unit2, ne, ↓reduceIte, rowOfAtoms, List.find?_cons, hbeq, hb0,
        Bool.false_xor, ih ht.2]

private theorem find_none_of_all_ne (j : Nat) (e : List Atom) (h : ∀ u ∈ e, u.site ≠ j) :
    e.find? (fun a => a.site == j) = none := by
  induction e with
  | nil => rfl
  | cons u t ih =>
    have hbeq : (u.site == j) = false := beq_false_of_ne (h u List.mem_cons_self)
    simp only [List.find?_cons, hbeq]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem encode_zero_site (M : Matrix) (coeff : Nat → Bool) (m j : Nat)
    (h : ∀ i < m, M i j = pzero) : encode M coeff m j = pzero := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [encode, h m (by omega), ih (fun i hi => h i (by omega))]
    cases coeff m <;> rfl

theorem reconstruct_on_chart
    (H Hiso : Matrix) (r dimIso n : Nat) (inT : Nat → Bool)
    (pvSite pvAxis : Nat → Nat) (gCoeff : Nat → Nat → Nat → Bool)
    (hEq : ∀ j < n, ∀ a < 2, ∀ z < n, inT z = true →
      unit2 j a z = padd (encode (fun i => unit2 (pvSite i) (pvAxis i))
                                 (fun i => entry2 a (Hiso i j)) dimIso z)
                         (encode H (gCoeff j a) r z))
    (hZeroOut : ∀ j < n, inT j = false → ∀ i < dimIso, Hiso i j = pzero)
    (e : List Atom) (hv : validSites n e) (hnd : siteNodup e) (hn : normal H r e)
    (hInT : ∀ u ∈ e, inT u.site = true) :
    ∃ coeff, ∀ j < n, encode Hiso coeff dimIso j = rowOfAtoms e j := by
  let coeff : Nat → Bool := fun i => syndrome (unit2 (pvSite i) (pvAxis i)) e
  refine ⟨coeff, ?_⟩
  have projSum : ∀ (a j m : Nat),
      syndrome (encode (fun i => unit2 (pvSite i) (pvAxis i)) (fun i => entry2 a (Hiso i j)) m) e =
      entry2 a (encode Hiso coeff m j) := by
    intro a j m
    induction m with
    | zero =>
      rw [encode, syn_zero]; by_cases ha : a = 0 <;> simp [entry2, encode, ha, pzero]
    | succ m ih =>
      change syndrome (fun z => padd (pscale _ _) _) e = _
      rw [syn_add, syn_scale, ih]
      change xor ((entry2 a (Hiso m j)) && coeff m) (entry2 a (encode Hiso coeff m j)) =
             entry2 a (encode Hiso coeff (m + 1) j)
      have hpair : ∀ (x y : Pair) (c : Bool),
          xor ((entry2 a x) && c) (entry2 a y) = entry2 a (padd (pscale c x) y) := by
        intro ⟨x1, x2⟩ ⟨y1, y2⟩ c
        by_cases ha : a = 0 <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases c <;>
          simp [entry2, padd, pscale, pzero, ha]
      exact hpair (Hiso m j) (encode Hiso coeff m j) (coeff m)
  intro j hj
  cases hjT : inT j with
  | true =>
    have eqAxis : ∀ a < 2, entry2 a (encode Hiso coeff dimIso j) = entry2 a (rowOfAtoms e j) := by
      intro a ha
      rw [← read_unit2 j a e hnd]
      have h1 : syndrome (unit2 j a) e =
          syndrome (fun z => padd (encode (fun i => unit2 (pvSite i) (pvAxis i))
                                          (fun i => entry2 a (Hiso i j)) dimIso z)
                                  (encode H (gCoeff j a) r z)) e :=
        syn_agree _ _ e (fun u hu => hEq j hj a ha u.site (hv u hu).1 (hInT u hu))
      rw [h1, syn_add, syn_span H (gCoeff j a) r e hn, projSum a j dimIso]
      cases entry2 a (encode Hiso coeff dimIso j) <;> rfl
    exact Prod.ext (eqAxis 0 (by omega)) (eqAxis 1 (by omega))
  | false =>
    have hNe : ∀ u ∈ e, u.site ≠ j := fun u hu eq => by
      have := hInT u hu; rw [eq, hjT] at this; exact Bool.noConfusion this
    have hRow0 : rowOfAtoms e j = pzero := by
      unfold rowOfAtoms; rw [find_none_of_all_ne j e hNe]
    rw [hRow0]
    exact encode_zero_site Hiso coeff dimIso j (hZeroOut j hj hjT)

def extH (H : Matrix) (r n : Nat) : Matrix :=
  fun i j =>
    if i < r then (if j < n then H i j else pzero)
    else (if j = n then (false, true) else pzero)

private theorem ext_syn_filter (H : Matrix) (r n i : Nat) (hi : i < r) (xs : List Atom)
    (hxs : ∀ a ∈ xs, a.site < n + 1) :
    syndrome (extH H r n i) xs = syndrome (H i) (xs.filter (fun a => a.site != n)) := by
  induction xs with
  | nil => rfl
  | cons u t ih =>
    have hut : ∀ a ∈ t, a.site < n + 1 := fun a ha => hxs a (List.mem_cons_of_mem _ ha)
    have hu := hxs u List.mem_cons_self
    by_cases eq : u.site = n
    · have h0 : extH H r n i n = pzero := by simp [extH, hi]
      have hbr0 : bracket pzero u.value = false := by cases u.value.1 <;> cases u.value.2 <;> rfl
      simp only [syndrome, eq, h0, hbr0, Bool.false_xor, List.filter_cons, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte]
      exact ih hut
    · have hlt : u.site < n := by omega
      have hEqU : extH H r n i u.site = H i u.site := by simp [extH, hi, hlt]
      simp only [syndrome, hEqU, List.filter_cons, bne_iff_ne, ne_eq, eq, not_false_eq_true,
        ↓reduceIte]
      rw [ih hut]

theorem ext_preserves_lower
    (H : Matrix) (r n d : Nat)
    (hParent : ∀ e, validSites n e → siteNodup e → normal H r e → e ≠ [] → e.length < d → False)
    (e : List Atom) (hv : validSites (n + 1) e) (hnd : siteNodup e)
    (hn : normal (extH H r n) (r + 1) e) (hne : e ≠ []) (hLen : e.length < d) :
    (∀ a ∈ e, a.site = n ∧ a.value = (false, true)) := by
  have hZn : syndrome (extH H r n r) e = false := hn r (by omega)
  let eOld := e.filter (fun a => a.site != n)
  have hOldValid : validSites n eOld := by
    intro a ha
    obtain ⟨hae, hneN⟩ := List.mem_filter.mp ha
    have hlt := (hv a hae).1
    have hne' : a.site ≠ n := by simpa using hneN
    exact ⟨by omega, (hv a hae).2⟩
  have hOldNodup : siteNodup eOld := by
    unfold siteNodup eOld at *
    clear hParent hv hn hne hLen hZn hOldValid
    induction e with
    | nil => simp
    | cons u t ih =>
      have hnd' := List.nodup_cons.mp hnd
      by_cases eq : u.site = n
      · simp [eq, ih hnd'.2]
      · simp only [List.filter_cons, bne_iff_ne, ne_eq, eq, not_false_eq_true,
          ↓reduceIte, List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd'.2⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨x, hx, hxe⟩
        exact hnd'.1 (List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, hxe⟩)
  have hOldNorm : normal H r eOld := by
    intro i hi
    have hFull := hn i (by omega)
    rw [← ext_syn_filter H r n i hi e (fun a ha => (hv a ha).1)]
    exact hFull
  have hOldLen : eOld.length < d := by
    have hle := List.length_filter_le (fun a : Atom => a.site != n) e
    change (e.filter (fun a => a.site != n)).length < d
    omega
  have hOldEmpty : eOld = [] := by
    cases h : eOld with
    | nil => rfl
    | cons u t =>
      exfalso
      exact hParent eOld hOldValid hOldNodup hOldNorm (by rw [h]; exact List.cons_ne_nil u t) hOldLen
  have hAllN : ∀ a ∈ e, a.site = n := by
    intro a ha
    by_cases heq : a.site = n
    · exact heq
    · exfalso
      have hmem : a ∈ eOld := List.mem_filter.mpr ⟨ha, by simpa using heq⟩
      rw [hOldEmpty] at hmem
      cases hmem
  cases e with
  | nil => exact absurd rfl hne
  | cons a t =>
    have haN : a.site = n := hAllN a List.mem_cons_self
    have htEmpty : t = [] := by
      cases t with
      | nil => rfl
      | cons b t' =>
        exfalso
        have hnd' := List.nodup_cons.mp hnd
        have hbN : b.site = n := hAllN b (List.mem_cons_of_mem _ List.mem_cons_self)
        exact hnd'.1 (List.mem_map.mpr ⟨b, List.mem_cons_self, by rw [hbN, haN]⟩)
    subst htEmpty
    have hZn' : bracket (false, true) a.value = false := by
      simpa [syndrome, extH, haN] using hZn
    have hv1 : a.value.1 = false := by
      cases h1 : a.value.1 <;> cases h2 : a.value.2 <;> simp [bracket, h1, h2] at hZn' ⊢
    have hv2 : a.value.2 = true := by
      have hne0 := (hv a List.mem_cons_self).2
      cases h2 : a.value.2
      · exfalso; exact hne0 (Prod.ext hv1 h2)
      · rfl
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨haN, Prod.ext hv1 hv2⟩
    · cases hx'

def redH (H : Matrix) (n : Nat) : Matrix :=
  fun i j => if j < n then H i j else pzero

theorem ea_red_preserves_lower
    (H : Matrix) (r n d : Nat)
    (hParent : ∀ e, validSites (n + 1) e → siteNodup e → normal H r e → e ≠ [] → e.length < d → False)
    (e : List Atom) (hv : validSites n e) (hnd : siteNodup e)
    (hn : normal (redH H n) r e) (hne : e ≠ []) (hLen : e.length < d) : False := by
  have hv' : validSites (n + 1) e := fun a ha => ⟨by have := (hv a ha).1; omega, (hv a ha).2⟩
  have hn' : normal H r e := by
    intro i hi
    have h1 := hn i hi
    rw [syn_agree (redH H n i) (H i) e (fun a ha => by simp [redH, (hv a ha).1])] at h1
    exact h1
  exact hParent e hv' hnd hn' hne hLen

/-- Iterated automorphism orbit helper: shifts any site in `e` into an anchor set! -/
def iterPerm (perm : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | t + 1, x => perm (iterPerm perm t x)

def iterError (perm : Nat → Nat) : Nat → List Atom → List Atom
  | 0, e => e
  | t + 1, e => mapError perm (iterError perm t e)

theorem iterError_props (H : Matrix) (r n : Nat) (perm : Nat → Nat) (A : Nat → Nat → Bool)
    (hRange : ∀ j < n, perm j < n)
    (hInj : ∀ a < n, ∀ b < n, perm a = perm b → a = b)
    (hAut : ∀ i < r, ∀ j < n, H i (perm j) = encode H (A i) r j)
    (t : Nat) (e : List Atom) (hv : validSites n e) (hnd : siteNodup e) (hn : normal H r e) :
    validSites n (iterError perm t e) ∧
    siteNodup (iterError perm t e) ∧
    normal H r (iterError perm t e) ∧
    (iterError perm t e).length = e.length ∧
    (∀ a ∈ e, ⟨iterPerm perm t a.site, a.value⟩ ∈ iterError perm t e) := by
  induction t with
  | zero => exact ⟨hv, hnd, hn, rfl, fun a ha => ha⟩
  | succ t ih =>
    rcases ih with ⟨hv', hnd', hn', hlen', hmem'⟩
    refine ⟨mapError_valid perm n hRange _ hv',
            mapError_nodup perm n hInj _ hv' hnd',
            normal_perm H r n perm A hAut _ hv' hn',
            by simp only [iterError, mapError_length, hlen'], ?_⟩
    intro a ha
    exact List.mem_map.mpr ⟨⟨iterPerm perm t a.site, a.value⟩, hmem' a ha, rfl⟩

/-- Exact normalizer-enumeration theorem for small degenerate Binary EAQECCs (n <= 16):
    Proves EVERY e ∈ C^perp with e.length < d lies in S_iso = span(B_perp[0..dimIso-1])! -/
def rowMaskX (row : Row) : Nat → Nat
  | 0 => 0
  | n + 1 => (if (row n).1 then (1 <<< n) else 0) ||| rowMaskX row n

def rowMaskZ (row : Row) : Nat → Nat
  | 0 => 0
  | n + 1 => (if (row n).2 then (1 <<< n) else 0) ||| rowMaskZ row n

def popcountNat : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => (if m.testBit n then 1 else 0) + popcountNat n m

def combXor (masks : Array Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, idx =>
    let rest := combXor masks m idx
    if idx.testBit m then rest ^^^ masks[m]! else rest

theorem combXor_testBit (B : Matrix) (n : Nat) (mx : Array Nat) (hMx : ∀ i < mx.size, ∀ j < n, mx[i]!.testBit j = (B i j).1)
    (m idx j : Nat) (hm : m ≤ mx.size) (hj : j < n) :
    (combXor mx m idx).testBit j = (encode B (fun i => idx.testBit i) m j).1 := by
  induction m with
  | zero => simp [combXor, encode, pzero]
  | succ m ih =>
    have hPrev := ih (by omega)
    have hBit := hMx m (by omega) j hj
    simp only [combXor, encode, padd, pscale, pzero]
    by_cases hc : idx.testBit m = true
    · simp only [hc, ↓reduceIte, Nat.testBit_xor, hPrev, hBit, Bool.xor_comm]
    · have hcf : idx.testBit m = false := by cases h' : idx.testBit m <;> simp_all
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, hPrev, Bool.false_xor]

theorem combXor_testBit_z (B : Matrix) (n : Nat) (mz : Array Nat) (hMz : ∀ i < mz.size, ∀ j < n, mz[i]!.testBit j = (B i j).2)
    (m idx j : Nat) (hm : m ≤ mz.size) (hj : j < n) :
    (combXor mz m idx).testBit j = (encode B (fun i => idx.testBit i) m j).2 := by
  induction m with
  | zero => simp [combXor, encode, pzero]
  | succ m ih =>
    have hPrev := ih (by omega)
    have hBit := hMz m (by omega) j hj
    simp only [combXor, encode, padd, pscale, pzero]
    by_cases hc : idx.testBit m = true
    · simp only [hc, ↓reduceIte, Nat.testBit_xor, hPrev, hBit, Bool.xor_comm]
    · have hcf : idx.testBit m = false := by cases h' : idx.testBit m <;> simp_all
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, hPrev, Bool.false_xor]

def coeffToNat (c : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => 2 * coeffToNat (fun i => c (i + 1)) m + (if c 0 then 1 else 0)

theorem coeffToNat_lt (c : Nat → Bool) (m : Nat) : coeffToNat c m < 1 <<< m := by
  induction m generalizing c with
  | zero => simp [coeffToNat]
  | succ m ih =>
    have h := ih (fun i => c (i + 1))
    simp only [coeffToNat, Nat.one_shiftLeft] at h ⊢
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    cases c 0 <;> simp <;> omega

theorem coeffToNat_testBit (c : Nat → Bool) (m i : Nat) (hi : i < m) :
    (coeffToNat c m).testBit i = c i := by
  induction m generalizing c i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero =>
      simp only [coeffToNat, Nat.testBit_zero]
      cases c 0 <;> simp <;> omega
    | succ i =>
      have hdiv : (2 * coeffToNat (fun k => c (k + 1)) m + (if c 0 then 1 else 0)) / 2 =
                  coeffToNat (fun k => c (k + 1)) m := by
        cases c 0 <;> simp <;> omega
      simp only [coeffToNat, Nat.testBit_succ, hdiv]
      exact ih (fun k => c (k + 1)) i (by omega)

private theorem filter_mem_lt (a : Nat) (ys : List Nat) (ha : a ∈ ys) :
    (ys.filter (fun x => x != a)).length < ys.length := by
  induction ys with
  | nil => cases ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with rfl | hb
    · simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := List.length_filter_le (fun x : Nat => x != a) bs
      omega
    · by_cases eq : b = a
      · simp only [List.filter_cons, eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have := List.length_filter_le (fun x : Nat => x != a) bs
        omega
      · simp only [List.filter_cons, bne_iff_ne, ne_eq, eq, not_false_eq_true, ↓reduceIte, List.length_cons]
        have := ih hb
        omega

private theorem popcount_le_list (n : Nat) (mask : Nat) (ys : List Nat)
    (hCover : ∀ j < n, mask.testBit j = true → j ∈ ys) :
    popcountNat n mask ≤ ys.length := by
  induction n generalizing ys with
  | zero => simp [popcountNat]
  | succ n ih =>
    simp only [popcountNat]
    by_cases hb : mask.testBit n = true
    · simp only [hb, ↓reduceIte]
      have hnMem : n ∈ ys := hCover n (by omega) hb
      let ys' := ys.filter (fun x => x != n)
      have hLt : ys'.length < ys.length := filter_mem_lt n ys hnMem
      have hSub : ∀ j < n, mask.testBit j = true → j ∈ ys' := fun j hj hbj =>
        List.mem_filter.mpr ⟨hCover j (by omega) hbj, by simp [show j ≠ n by omega]⟩
      have hRec := ih ys' hSub
      omega
    · simp [hb]
      exact ih ys (fun j hj hbj => hCover j (by omega) hbj)

theorem popcount_le_atoms (n : Nat) (mask : Nat) (e : List Atom)
    (hCover : ∀ j < n, mask.testBit j = true → j ∈ e.map Atom.site) :
    popcountNat n mask ≤ e.length := by
  have h := popcount_le_list n mask (e.map Atom.site) hCover
  simpa [List.length_map] using h

/-- Binary-tree range checker (depth k covers 2^k indices with recursion depth k only!). -/
def checkNormTree (mx mz : Array Nat) (n dimP dimIso d lo : Nat) : Nat → Bool
  | 0 =>
    if (lo >>> dimIso) == 0 then true
    else popcountNat n (combXor mx dimP lo ||| combXor mz dimP lo) >= d
  | k + 1 =>
    checkNormTree mx mz n dimP dimIso d lo k &&
    checkNormTree mx mz n dimP dimIso d (lo + (1 <<< k)) k

theorem checkNormTree_sound (mx mz : Array Nat) (n dimP dimIso d lo k : Nat)
    (hOk : checkNormTree mx mz n dimP dimIso d lo k = true)
    (idx : Nat) (hLo : lo ≤ idx) (hHi : idx < lo + (1 <<< k))
    (hLog : (idx >>> dimIso) ≠ 0) :
    popcountNat n (combXor mx dimP idx ||| combXor mz dimP idx) ≥ d := by
  induction k generalizing lo with
  | zero =>
    have heq : idx = lo := by simp at hHi; omega
    subst heq
    have hne : (idx >>> dimIso == 0) = false := beq_false_of_ne hLog
    simpa [checkNormTree, hne] using hOk
  | succ k ih =>
    simp only [checkNormTree, Bool.and_eq_true] at hOk
    have hpow : (1 <<< (k + 1)) = (1 <<< k) + (1 <<< k) := by
      simp only [Nat.one_shiftLeft, Nat.pow_succ]; omega
    by_cases hLeft : idx < lo + (1 <<< k)
    · exact ih lo hOk.1 hLo hLeft
    · exact ih (lo + (1 <<< k)) hOk.2 (by omega) (by omega)

/-- Full Degenerate EAQECC Lower-Bound Theorem:
    Combines 1-chart normalizer span (`reconstruct_on_chart` with `inT = true`) +
    exact range verification of all `2^dimP` normalizer elements -> proves every `e ∈ C^perp`
    of weight `< d` lies in `S_iso = span(B[0..dimIso-1])`! -/
theorem deg_normalizer_lower
    (H B : Matrix) (r dimP dimIso n d : Nat)
    (mx mz : Array Nat)
    (hDimLe : dimIso ≤ dimP)
    (hMxSz : dimP ≤ mx.size) (hMzSz : dimP ≤ mz.size)
    (hMx : ∀ i < mx.size, ∀ j < n, mx[i]!.testBit j = (B i j).1)
    (hMz : ∀ i < mz.size, ∀ j < n, mz[i]!.testBit j = (B i j).2)
    (hSpan : ∀ e, validSites n e → siteNodup e → normal H r e →
      ∃ coeff, ∀ j < n, encode B coeff dimP j = rowOfAtoms e j)
    (hAll : ∀ idx < (1 <<< dimP), (idx >>> dimIso) ≠ 0 →
      popcountNat n (combXor mx dimP idx ||| combXor mz dimP idx) ≥ d)
    (e : List Atom) (hv : validSites n e) (hnd : siteNodup e) (hn : normal H r e)
    (hLen : e.length < d) :
    ∃ coeffIso, ∀ j < n, encode B coeffIso dimIso j = rowOfAtoms e j := by
  obtain ⟨coeff, hCoeff⟩ := hSpan e hv hnd hn
  let idx := coeffToNat coeff dimP
  have hIdxLt : idx < 1 <<< dimP := coeffToNat_lt coeff dimP
  have hEncEq : ∀ j < n, encode B (fun i => idx.testBit i) dimP j = rowOfAtoms e j := by
    intro j hj
    have hSame : ∀ m ≤ dimP, encode B (fun i => idx.testBit i) m j = encode B coeff m j := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        have hbit : idx.testBit m = coeff m := coeffToNat_testBit coeff dimP m (by omega)
        simp only [encode, hbit, ih (by omega)]
    rw [hSame dimP (Nat.le_refl _), hCoeff j hj]
  -- Prove (idx >>> dimIso) = 0; otherwise popcount >= d contradicts e.length < d!
  have hShift0 : idx >>> dimIso = 0 := by
    by_cases hs : idx >>> dimIso = 0
    · exact hs
    · exfalso
      have hGe := hAll idx hIdxLt hs
      have hCov : ∀ j < n, (combXor mx dimP idx ||| combXor mz dimP idx).testBit j = true →
          j ∈ e.map Atom.site := by
        intro j hj hb
        rw [Nat.testBit_or, combXor_testBit B n mx hMx dimP idx j hMxSz hj,
            combXor_testBit_z B n mz hMz dimP idx j hMzSz hj] at hb
        have hRow := hEncEq j hj
        have hNz : rowOfAtoms e j ≠ pzero := by
          rw [← hRow]
          intro heq
          rw [heq] at hb
          simp [pzero] at hb
        -- If j ∉ e.map Atom.site then rowOfAtoms e j = pzero, contradiction
        by_cases hm : j ∈ e.map Atom.site
        · exact hm
        · exfalso
          have hNe : ∀ u ∈ e, u.site ≠ j := fun u hu eq => hm (List.mem_map.mpr ⟨u, hu, eq⟩)
          have h0 : rowOfAtoms e j = pzero := by unfold rowOfAtoms; rw [find_none_of_all_ne j e hNe]
          exact hNz h0
      have hLe := popcount_le_atoms n (combXor mx dimP idx ||| combXor mz dimP idx) e hCov
      omega
  -- Since idx >>> dimIso = 0, every bit i >= dimIso of idx is false, so encode B .. dimP = encode B .. dimIso!
  refine ⟨fun i => idx.testBit i, ?_⟩
  intro j hj
  rw [← hEncEq j hj]
  have hHigh0 : ∀ m, dimIso ≤ m → m ≤ dimP →
      encode B (fun i => idx.testBit i) m j = encode B (fun i => idx.testBit i) dimIso j := by
    intro m hLo hHi
    induction m with
    | zero =>
      have : dimIso = 0 := by omega
      subst this; rfl
    | succ m ih =>
      by_cases eq : m + 1 = dimIso
      · rw [eq]
      · have hGe : dimIso ≤ m := by omega
        have hBitF : idx.testBit m = false := by
          have hShift := congrArg (fun x : Nat => x.testBit (m - dimIso)) hShift0
          simp only [Nat.testBit_shiftRight, Nat.zero_testBit] at hShift
          have hAdd : dimIso + (m - dimIso) = m := by omega
          rw [hAdd] at hShift
          exact hShift
        simp only [encode, hBitF, pscale, Bool.false_eq_true, ↓reduceIte, padd, pzero, Bool.false_xor]
        exact ih hGe (by omega)
  exact (hHigh0 dimP hDimLe (Nat.le_refl _)).symm

end TR14.GF2
