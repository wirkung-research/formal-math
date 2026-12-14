/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import TR14.Cover
namespace TR14.GF3
set_option autoImplicit false
set_option maxHeartbeats 0

local instance (priority := 2000) : LawfulBEq Nat where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

inductive F | z | p | m deriving DecidableEq, Inhabited
open F

def add : F → F → F
  | z, x => x | x, z => x
  | p, p => m | m, m => p
  | p, m => z | m, p => z

def neg : F → F | z => z | p => m | m => p

def mul : F → F → F
  | z, _ => z | _, z => z
  | p, x => x | x, p => x
  | m, m => p

abbrev Pair := F × F
abbrev Row := Nat → Pair
abbrev Matrix := Nat → Row

def pzero : Pair := (z, z)
def padd (a b : Pair) : Pair := (add a.1 b.1, add a.2 b.2)
def pscale (s : F) (a : Pair) : Pair := (mul s a.1, mul s a.2)
def bracket (a b : Pair) : F := add (mul a.1 b.2) (neg (mul a.2 b.1))

theorem mul_comm (a b : F) : mul a b = mul b a := by cases a <;> cases b <;> rfl
theorem muladd (s a b : F) : mul s (add a b) = add (mul s a) (mul s b) := by
  cases s <;> cases a <;> cases b <;> rfl
theorem shuffle (a b c d : F) : add (add a b) (add c d) = add (add a c) (add b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
theorem bracket_add (a b v : Pair) : bracket (padd a b) v = add (bracket a v) (bracket b v) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨v1, v2⟩ := v
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases v1 <;> cases v2 <;> rfl
theorem bracket_scale (s : F) (a v : Pair) : bracket (pscale s a) v = mul s (bracket a v) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨v1, v2⟩ := v
  cases s <;> cases a1 <;> cases a2 <;> cases v1 <;> cases v2 <;> rfl
theorem bracket_scale_r (s : F) (a v : Pair) : bracket a (pscale s v) = mul s (bracket a v) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨v1, v2⟩ := v
  cases s <;> cases a1 <;> cases a2 <;> cases v1 <;> cases v2 <;> rfl

structure Atom where
  site : Nat
  value : Pair
deriving Inhabited, DecidableEq

def syndrome (h : Row) : List Atom → F
  | [] => z
  | a :: t => add (bracket (h a.site) a.value) (syndrome h t)

theorem syn_zero (e : List Atom) : syndrome (fun _ => pzero) e = z := by
  induction e with
  | nil => rfl
  | cons a t ih => simp only [syndrome, ih]; cases a.value.1 <;> cases a.value.2 <;> rfl

theorem syn_add (a b : Row) (e : List Atom) :
    syndrome (fun j => padd (a j) (b j)) e = add (syndrome a e) (syndrome b e) := by
  induction e with
  | nil => rfl
  | cons h t ih => simp only [syndrome, bracket_add, ih, shuffle]

theorem syn_scale (s : F) (a : Row) (e : List Atom) :
    syndrome (fun j => pscale s (a j)) e = mul s (syndrome a e) := by
  induction e with
  | nil => cases s <;> rfl
  | cons h t ih => simp only [syndrome, bracket_scale, ih, muladd]

theorem syn_agree (a b : Row) (e : List Atom) (h : ∀ t ∈ e, a t.site = b t.site) :
    syndrome a e = syndrome b e := by
  induction e with
  | nil => rfl
  | cons t ts ih =>
    rw [syndrome, syndrome, h t List.mem_cons_self,
      ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

def encode (h : Matrix) (c : Nat → F) : Nat → Row
  | 0 => fun _ => pzero
  | i + 1 => fun j => padd (pscale (c i) (h i j)) (encode h c i j)

def normal (h : Matrix) (r : Nat) (e : List Atom) : Prop :=
  ∀ i, i < r → syndrome (h i) e = z

theorem syn_span (h : Matrix) (c : Nat → F) (r : Nat) (e : List Atom) (ok : normal h r e) :
    syndrome (encode h c r) e = z := by
  induction r with
  | zero => exact syn_zero e
  | succ r ih =>
    change syndrome (fun j => padd (pscale (c r) (h r j)) (encode h c r j)) e = z
    rw [syn_add, syn_scale, ok r (by omega), ih (fun i hi => ok i (by omega))]
    cases c r <;> rfl

structure Planes where
  pos : Nat
  minus : Nat
deriving Inhabited, DecidableEq

def readF (s : Planes) (i : Nat) : F :=
  if s.pos.testBit i then p else if s.minus.testBit i then m else z
def diff (x y : Nat) : Nat := x ^^^ (x &&& y)
def tadd (a b : Planes) : Planes :=
  let an := diff a.minus a.pos
  let bn := diff b.minus b.pos
  let au := a.pos ||| an
  let bu := b.pos ||| bn
  ⟨diff b.pos au ||| diff a.pos bu ||| (an &&& bn),
   diff bn au ||| diff an bu ||| (a.pos &&& b.pos)⟩
def tscale (s : F) (a : Planes) : Planes :=
  match s with | z => ⟨0, 0⟩ | p => a | m => ⟨diff a.minus a.pos, a.pos⟩

theorem read_add (a b : Planes) (i : Nat) : readF (tadd a b) i = add (readF a i) (readF b i) := by
  simp only [readF, tadd, diff, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases a.pos.testBit i <;> cases b.pos.testBit i <;>
    cases a.minus.testBit i <;> cases b.minus.testBit i <;> rfl

theorem read_scale (s : F) (a : Planes) (i : Nat) : readF (tscale s a) i = mul s (readF a i) := by
  by_cases a1 : a.pos.testBit i = true <;> by_cases a2 : a.minus.testBit i = true <;>
    cases s <;> simp [tscale, readF, diff, Nat.testBit_and, Nat.testBit_xor, a1, a2, mul]

abbrev Packed := Planes × Planes
def unpack (pk : Packed) (b : Nat) : Pair := (readF pk.1 b, readF pk.2 b)
def usedBits (pk : Packed) : Nat := pk.1.pos ||| pk.1.minus ||| pk.2.pos ||| pk.2.minus

def sums (h : Matrix) (c : Nat → Planes) (j : Nat) : Nat → Packed
  | 0 => (⟨0, 0⟩, ⟨0, 0⟩)
  | r + 1 =>
    let prev := sums h c j r
    (tadd (tscale (h r j).1 (c r)) prev.1, tadd (tscale (h r j).2 (c r)) prev.2)

theorem unpack_sums (h : Matrix) (c : Nat → Planes) (j r b : Nat) :
    unpack (sums h c j r) b = encode h (fun u => readF (c u) b) r j := by
  induction r with
  | zero => simp [sums, encode, pzero, unpack, readF]
  | succ r ih =>
    have h1 := congrArg Prod.fst ih
    have h2 := congrArg Prod.snd ih
    apply Prod.ext
    · simp only [sums, unpack, encode, padd, pscale, read_add, read_scale] at h1 ⊢
      rw [h1, mul_comm]
    · simp only [sums, unpack, encode, padd, pscale, read_add, read_scale] at h2 ⊢
      rw [h2, mul_comm]

def rowBracket (a b : Row) : Nat → F
  | 0 => z
  | n + 1 => add (bracket (a n) (b n)) (rowBracket a b n)

def canonGram (dimIso i j : Nat) : F :=
  if i < dimIso || j < dimIso then z
  else
    let a := i - dimIso
    let b := j - dimIso
    if a / 2 == b / 2 then
      if a + 1 == b then p else if b + 1 == a then m else z
    else z

def matMulH (P : Nat → Nat → F) (H : Matrix) (r : Nat) (i : Nat) : Row :=
  encode H (P i) r

def matMulF (A B : Nat → Nat → F) (r i j : Nat) : F :=
  (List.range r).foldl (fun acc t => add acc (mul (A i t) (B t j))) z

def isIdent (A : Nat → Nat → F) (r : Nat) : Bool :=
  (List.range r).all fun i => (List.range r).all fun j =>
    A i j == (if i == j then p else z)

def checkFullRank (H : Matrix) (Rinv : Nat → Nat → Pair) (r n : Nat) : Bool :=
  (List.range r).all fun i => (List.range r).all fun j =>
    rowBracket (H i) (Rinv j) n == (if i == j then p else z)

def checkSelfOrth (H : Matrix) (r n : Nat) : Bool :=
  (List.range r).all fun i => (List.range i).all fun j =>
    rowBracket (H i) (H j) n == F.z

def checkGramCanon (H PH : Matrix) (P Pinv : Nat → Nat → F) (r n c : Nat) : Bool :=
  isIdent (matMulF P Pinv r) r &&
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
    (hAnti : syndrome (rowOfAtoms w) dualW ≠ z) :
    ¬ ∃ c, ∀ j, encode H c r j = rowOfAtoms w j := by
  rintro ⟨c, hc⟩
  have h1 : syndrome (encode H c r) dualW = z := syn_span H c r dualW hDualNorm
  have h2 : syndrome (encode H c r) dualW = syndrome (rowOfAtoms w) dualW :=
    syn_agree _ _ dualW (fun t _ => hc t.site)
  rw [h2] at h1
  exact hAnti h1

def mapErrorMon (perm : Nat → Nat) (sgn : Nat → F) (e : List Atom) : List Atom :=
  e.map fun a => ⟨perm a.site, pscale (sgn a.site) a.value⟩

theorem syn_perm_mon (h h' : Row) (perm : Nat → Nat) (sgn : Nat → F) (e : List Atom)
    (hEq : ∀ a ∈ e, pscale (sgn a.site) (h (perm a.site)) = h' a.site) :
    syndrome h (mapErrorMon perm sgn e) = syndrome h' e := by
  induction e with
  | nil => rfl
  | cons a t ih =>
    change add (bracket (h (perm a.site)) (pscale (sgn a.site) a.value))
               (syndrome h (mapErrorMon perm sgn t)) =
           add (bracket (h' a.site) a.value) (syndrome h' t)
    rw [bracket_scale_r, ← bracket_scale, hEq a List.mem_cons_self,
      ih (fun u hu => hEq u (List.mem_cons_of_mem _ hu))]

theorem normal_perm_mon (H : Matrix) (r n : Nat) (perm : Nat → Nat) (sgn : Nat → F)
    (A : Nat → Nat → F)
    (hAut : ∀ i < r, ∀ j < n, pscale (sgn j) (H i (perm j)) = encode H (A i) r j)
    (e : List Atom) (hv : validSites n e) (hn : normal H r e) :
    normal H r (mapErrorMon perm sgn e) := by
  intro i hi
  rw [syn_perm_mon (H i) (encode H (A i) r) perm sgn e (fun a ha => hAut i hi a.site (hv a ha).1)]
  exact syn_span H (A i) r e hn

theorem mapErrorMon_length (perm : Nat → Nat) (sgn : Nat → F) (e : List Atom) :
    (mapErrorMon perm sgn e).length = e.length := by
  simp [mapErrorMon]

theorem mapErrorMon_valid (perm : Nat → Nat) (sgn : Nat → F) (n : Nat)
    (hRange : ∀ j < n, perm j < n) (hNz : ∀ j < n, sgn j ≠ z)
    (e : List Atom) (hv : validSites n e) : validSites n (mapErrorMon perm sgn e) := by
  intro a ha
  rcases List.mem_map.mp ha with ⟨⟨s, ⟨v1, v2⟩⟩, hu, rfl⟩
  refine ⟨hRange s (hv ⟨s, ⟨v1, v2⟩⟩ hu).1, ?_⟩
  have hnz := hNz s (hv ⟨s, ⟨v1, v2⟩⟩ hu).1
  have huv := (hv ⟨s, ⟨v1, v2⟩⟩ hu).2
  cases hs : sgn s <;> cases v1 <;> cases v2 <;>
    simp [hs, pscale, pzero, mul] at hnz huv ⊢

theorem mapErrorMon_nodup (perm : Nat → Nat) (sgn : Nat → F) (n : Nat)
    (hInj : ∀ a < n, ∀ b < n, perm a = perm b → a = b)
    (e : List Atom) (hv : validSites n e) (hnd : siteNodup e) :
    siteNodup (mapErrorMon perm sgn e) := by
  unfold siteNodup mapErrorMon at *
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

private theorem filter_site_lt (anchor : Nat) (v : Pair) (e : List Atom) (hvp : ⟨anchor, v⟩ ∈ e) :
    (e.filter (fun a => a.site != anchor)).length < e.length := by
  induction e with
  | nil => cases hvp
  | cons a t ih =>
    rcases List.mem_cons.mp hvp with rfl | ht
    · simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := List.length_filter_le (fun a : Atom => a.site != anchor) t
      omega
    · by_cases eq : a.site = anchor
      · simp only [List.filter_cons, eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have := List.length_filter_le (fun a : Atom => a.site != anchor) t
        omega
      · simp only [List.filter_cons, bne_iff_ne, ne_eq, eq, not_false_eq_true, ↓reduceIte, List.length_cons]
        have := ih ht
        omega

private theorem syn_single_hit (det : Row) (anchor : Nat) (v : Pair) (e : List Atom)
    (hnd : siteNodup e) (hvp : ⟨anchor, v⟩ ∈ e)
    (hOther : ∀ a ∈ e, a.site ≠ anchor → det a.site = pzero) :
    syndrome det e = bracket (det anchor) v := by
  induction e with
  | nil => cases hvp
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hvp with rfl | ht
    · simp only [syndrome]
      have ht0 : syndrome det t = z := by
        have hzt : ∀ u ∈ t, det u.site = pzero := fun u hu =>
          hOther u (List.mem_cons_of_mem _ hu) (fun eq => hnd'.1 (List.mem_map.mpr ⟨u, hu, eq⟩))
        exact (syn_agree det (fun _ => pzero) t hzt).trans (syn_zero t)
      rw [ht0]; cases bracket (det anchor) v <;> rfl
    · have hne : a.site ≠ anchor := fun eq => hnd'.1 (List.mem_map.mpr ⟨⟨anchor, v⟩, ht, eq.symm⟩)
      have ha0 : det a.site = pzero := hOther a List.mem_cons_self hne
      have hbr0 : bracket pzero a.value = z := by cases a.value.1 <;> cases a.value.2 <;> rfl
      simp only [syndrome, ha0, hbr0, ih hnd'.2 ht (fun u hu hune => hOther u (List.mem_cons_of_mem _ hu) hune)]
      cases bracket (det anchor) v <;> rfl

theorem pure_anchor_refute
    (H : Matrix) (r n d anchor : Nat)
    (coef : Nat → Planes) (checks : Array Packed)
    (axis0 axis1 : Nat) (siteOf : Nat → Nat) (idxOf : Nat → Nat)
    (zeroMasks : Array Nat)
    (hRep : ∀ j < n, sums H coef j r = checks[j]!)
    (hIdx : ∀ j < n, j ≠ anchor → idxOf j < n - 1 ∧ siteOf (idxOf j) = j)
    (hZero : ∀ u < n - 1, (zeroMasks[u]! &&& usedBits checks[siteOf u]!) = 0)
    (hOrigin : checks[anchor]! = (⟨axis0, 0⟩, ⟨axis1, 0⟩) ∧ (axis0 &&& axis1) = 0)
    (hCov0 : cover zeroMasks (n - 1) (d - 2) axis0 = true)
    (hCov1 : cover zeroMasks (n - 1) (d - 2) axis1 = true)
    (e : List Atom) (hv : validSites n e) (hnd : siteNodup e) (hn : normal H r e)
    (hLen : e.length < d) (hMem : ∃ v, ⟨anchor, v⟩ ∈ e) : False := by
  rcases hMem with ⟨v, hvp⟩
  have hv_ne : v ≠ pzero := (hv ⟨anchor, v⟩ hvp).2
  let tail := e.filter (fun a => a.site != anchor)
  have hTailLen : tail.length ≤ d - 2 := by
    have := filter_site_lt anchor v e hvp
    change (e.filter (fun a => a.site != anchor)).length ≤ d - 2
    omega
  let tailIdx := tail.map (fun a => idxOf a.site)
  have hTailBound : ∀ u ∈ tailIdx, u < n - 1 := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨a, ha, rfl⟩
    obtain ⟨hae, hne⟩ := List.mem_filter.mp ha
    exact (hIdx a.site (hv a hae).1 (by simpa using hne)).1
  have hTailIdxLen : tailIdx.length ≤ d - 2 := by simpa [tailIdx] using hTailLen
  have pick : ∃ b, bracket (unpack checks[anchor]! b) v ≠ z ∧
                   (∀ a ∈ tail, unpack checks[a.site]! b = pzero) := by
    by_cases hv2 : v.2 = z
    · have hv1 : v.1 ≠ z := fun h1 => hv_ne (Prod.ext h1 hv2)
      obtain ⟨b, hbAx, hbMask⟩ := cover_sound zeroMasks (n - 1) (d - 2) axis1 hCov1 tailIdx hTailBound hTailIdxLen
      refine ⟨b, ?_, ?_⟩
      · have h0 := congrArg (fun x : Nat => x.testBit b) hOrigin.2
        simp only [Nat.testBit_and, Nat.zero_testBit, hbAx, Bool.and_true] at h0
        have hup : unpack checks[anchor]! b = (z, p) := by
          rw [hOrigin.1]; simp [unpack, readF, h0, hbAx]
        rw [hup]
        cases h1 : v.1 <;> simp [bracket, mul, add, neg, h1] at hv1 ⊢
      · intro a ha
        obtain ⟨hae, hne⟩ := List.mem_filter.mp ha
        have hne' : a.site ≠ anchor := by simpa using hne
        obtain ⟨hidxLt, hsiteEq⟩ := hIdx a.site (hv a hae).1 hne'
        have hm : zeroMasks[idxOf a.site]!.testBit b = true :=
          hbMask (idxOf a.site) (List.mem_map.mpr ⟨a, ha, rfl⟩)
        have hz := congrArg (fun x : Nat => x.testBit b) (hZero (idxOf a.site) hidxLt)
        rw [hsiteEq] at hz
        simp only [usedBits, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, hm, Bool.true_and,
          Bool.or_eq_false_iff] at hz
        simp [unpack, pzero, readF, hz.1.1.1, hz.1.1.2, hz.1.2, hz.2]
    · obtain ⟨b, hbAx, hbMask⟩ := cover_sound zeroMasks (n - 1) (d - 2) axis0 hCov0 tailIdx hTailBound hTailIdxLen
      refine ⟨b, ?_, ?_⟩
      · have h0 := congrArg (fun x : Nat => x.testBit b) hOrigin.2
        simp only [Nat.testBit_and, Nat.zero_testBit, hbAx, Bool.true_and] at h0
        have hup : unpack checks[anchor]! b = (p, z) := by
          rw [hOrigin.1]; simp [unpack, readF, h0, hbAx]
        rw [hup]
        cases h2 : v.2 <;> simp [bracket, mul, add, neg, h2] at hv2 ⊢
      · intro a ha
        obtain ⟨hae, hne⟩ := List.mem_filter.mp ha
        have hne' : a.site ≠ anchor := by simpa using hne
        obtain ⟨hidxLt, hsiteEq⟩ := hIdx a.site (hv a hae).1 hne'
        have hm : zeroMasks[idxOf a.site]!.testBit b = true :=
          hbMask (idxOf a.site) (List.mem_map.mpr ⟨a, ha, rfl⟩)
        have hz := congrArg (fun x : Nat => x.testBit b) (hZero (idxOf a.site) hidxLt)
        rw [hsiteEq] at hz
        simp only [usedBits, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, hm, Bool.true_and,
          Bool.or_eq_false_iff] at hz
        simp [unpack, pzero, readF, hz.1.1.1, hz.1.1.2, hz.1.2, hz.2]
  rcases pick with ⟨b, hBrP, hAtTail⟩
  let det : Row := encode H (fun u => readF (coef u) b) r
  have hDetEq : ∀ j < n, det j = unpack checks[j]! b := by
    intro j hj
    have h1 := unpack_sums H coef j r b
    rw [hRep j hj] at h1
    exact h1.symm
  have hSyn0 : syndrome det e = z := syn_span H (fun u => readF (coef u) b) r e hn
  have hBrDet : bracket (det anchor) v ≠ z := by
    rw [hDetEq anchor (hv ⟨anchor, v⟩ hvp).1]; exact hBrP
  have hOtherZero : ∀ a ∈ e, a.site ≠ anchor → det a.site = pzero := fun a ha hne => by
    rw [hDetEq a.site (hv a ha).1]
    exact hAtTail a (List.mem_filter.mpr ⟨ha, by simpa using hne⟩)
  rw [syn_single_hit det anchor v e hnd hvp hOtherZero] at hSyn0
  exact hBrDet hSyn0

def extH (H : Matrix) (r n : Nat) : Matrix :=
  fun i j =>
    if i < r then (if j < n then H i j else pzero)
    else (if j = n then (z, p) else pzero)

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
      have hbr0 : bracket pzero u.value = z := by cases u.value.1 <;> cases u.value.2 <;> rfl
      simp only [syndrome, eq, h0, hbr0, List.filter_cons, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte]
      rw [ih hut]; cases syndrome (H i) (t.filter (fun a => a.site != n)) <;> rfl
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
    (∀ a ∈ e, a.site = n ∧ a.value.1 = z) := by
  have hZn : syndrome (extH H r n r) e = z := hn r (by omega)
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
    have hZn' : bracket (z, p) a.value = z := by
      have h1 : add (bracket (z, p) a.value) z = z := by simpa [syndrome, extH, haN] using hZn
      cases hb : bracket (z, p) a.value <;> simp [hb, add] at h1 ⊢
    have hv1 : a.value.1 = z := by
      cases h1 : a.value.1 <;> simp [bracket, mul, add, neg, h1] at hZn' ⊢
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨haN, hv1⟩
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

/-- Iterated monomial automorphism orbit helper over GF(3) (cyclic, 2-QC, bcyc, negacyclic!). -/
def iterPerm (perm : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | t + 1, x => perm (iterPerm perm t x)

def iterErrorMon (perm : Nat → Nat) (sgn : Nat → F) : Nat → List Atom → List Atom
  | 0, e => e
  | t + 1, e => mapErrorMon perm sgn (iterErrorMon perm sgn t e)

theorem iterErrorMon_props (H : Matrix) (r n : Nat) (perm : Nat → Nat) (sgn : Nat → F)
    (A : Nat → Nat → F)
    (hRange : ∀ j < n, perm j < n)
    (hNz : ∀ j < n, sgn j ≠ z)
    (hInj : ∀ a < n, ∀ b < n, perm a = perm b → a = b)
    (hAut : ∀ i < r, ∀ j < n, pscale (sgn j) (H i (perm j)) = encode H (A i) r j)
    (t : Nat) (e : List Atom) (hv : validSites n e) (hnd : siteNodup e) (hn : normal H r e) :
    validSites n (iterErrorMon perm sgn t e) ∧
    siteNodup (iterErrorMon perm sgn t e) ∧
    normal H r (iterErrorMon perm sgn t e) ∧
    (iterErrorMon perm sgn t e).length = e.length ∧
    (∀ a ∈ e, ∃ v, ⟨iterPerm perm t a.site, v⟩ ∈ iterErrorMon perm sgn t e) := by
  induction t with
  | zero => exact ⟨hv, hnd, hn, rfl, fun a ha => ⟨a.value, ha⟩⟩
  | succ t ih =>
    rcases ih with ⟨hv', hnd', hn', hlen', hmem'⟩
    refine ⟨mapErrorMon_valid perm sgn n hRange hNz _ hv',
            mapErrorMon_nodup perm sgn n hInj _ hv' hnd',
            normal_perm_mon H r n perm sgn A hAut _ hv' hn',
            by simp only [iterErrorMon, mapErrorMon_length, hlen'], ?_⟩
    intro a ha
    rcases hmem' a ha with ⟨v, hvMem⟩
    exact ⟨pscale (sgn (iterPerm perm t a.site)) v,
           List.mem_map.mpr ⟨⟨iterPerm perm t a.site, v⟩, hvMem, rfl⟩⟩

end TR14.GF3
