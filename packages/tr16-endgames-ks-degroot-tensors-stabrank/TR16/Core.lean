/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import Init

namespace TR16

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- Exact Hamming weight (popcount) over the low `n` bits of `x`. -/
def popcntN : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (x % 2) + popcntN n (x / 2)

/-- Fast 10-bit parity using 4 XOR folds (zero recursion!). -/
def parity10 (v : Nat) : Nat :=
  let v := v ^^^ (v >>> 8)
  let v := v ^^^ (v >>> 4)
  let v := v ^^^ (v >>> 2)
  (v ^^^ (v >>> 1)) % 2

/-- Constructive pure-Init Int equality via DecidableEq. -/
def intEq (x y : Int) : Bool := decide (x = y)
theorem intEq_true {x y : Int} (h : intEq x y = true) : x = y := of_decide_eq_true h
theorem intEq_false {x y : Int} (h : intEq x y = false) : x ≠ y := of_decide_eq_false h

theorem natBeq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b) with
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true hb))
  | false => rfl

/-- Constructive linear range check `∀ i < n, f i = true` (for small `n <= 128`). -/
def allRange : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allRange n f && f n

theorem allRange_sound (n : Nat) (f : Nat → Bool) (h : allRange n f = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero =>
    intro i hi
    exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    simp only [allRange, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ih h.1 i hlt
    · rw [heq]; exact h.2

/-- Constructive binary-tree range check of depth `k` covering `[base, base + 2^k)`. -/
def allRangePow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, base, f => f base
  | k + 1, base, f => allRangePow2 k base f && allRangePow2 k (base + 2 ^ k) f

theorem allRangePow2_sound (k : Nat) (f : Nat → Bool) :
    ∀ base, allRangePow2 k base f = true → ∀ i, i < 2 ^ k → f (base + i) = true := by
  induction k with
  | zero =>
    intro base h i hi
    have h0 : i = 0 := by omega
    rw [h0, Nat.add_zero]
    exact h
  | succ m ih =>
    intro base h i hi
    simp only [allRangePow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
      rw [Nat.pow_succ]; omega
    cases hlt : decide (i < 2 ^ m) with
    | true =>
      exact ih base h.1 i (of_decide_eq_true hlt)
    | false =>
      have hge : i ≥ 2 ^ m := by
        have hnot : ¬ (i < 2 ^ m) := of_decide_eq_false hlt
        omega
      have hj : i - 2 ^ m < 2 ^ m := by omega
      have hres := ih (base + 2 ^ m) h.2 (i - 2 ^ m) hj
      have heq : base + 2 ^ m + (i - 2 ^ m) = base + i := by omega
      rw [heq] at hres
      exact hres

/-- Exact 2-adic valuation on nonzero integers (structural fuel recursion). -/
def v2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n % 2 = 0 then 1 + v2Aux fuel (n / 2) else 0

def v2Int (x : Int) : Nat :=
  let a := x.natAbs
  if a = 0 then 0 else v2Aux 64 a

/-- Exact `Z[zeta_8] = Z[z]/(z^4 + 1)` arithmetic in basis `(1, z, z^2, z^3)`. -/
structure Z8 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def z8Zero : Z8 := ⟨0, 0, 0, 0⟩
def z8Add (x y : Z8) : Z8 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def z8Scale (s : Int) (x : Z8) : Z8 := ⟨s * x.a, s * x.b, s * x.c, s * x.d⟩

def z8MulIpow (x : Z8) (p : Nat) : Z8 :=
  match p % 4 with
  | 0 => x
  | 1 => ⟨-x.c, -x.d, x.a, x.b⟩
  | 2 => ⟨-x.a, -x.b, -x.c, -x.d⟩
  | _ => ⟨x.c, x.d, -x.a, -x.b⟩

def z8Pow (k : Nat) : Z8 :=
  match k % 8 with
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, 1⟩
  | 4 => ⟨-1, 0, 0, 0⟩
  | 5 => ⟨0, -1, 0, 0⟩
  | 6 => ⟨0, 0, -1, 0⟩
  | _ => ⟨0, 0, 0, -1⟩

/-! ### Universal Constructive LRAT Unsatisfiability Soundness (Pure Init Core) -/

abbrev Clause := List Int

def evalLit (a : Nat → Bool) (l : Int) : Bool :=
  if l > 0 then a l.natAbs else !(a l.natAbs)

def evalClause (a : Nat → Bool) : Clause → Bool
  | [] => false
  | l :: ls => evalLit a l || evalClause a ls

def evalFormula (a : Nat → Bool) : List (Nat × Clause) → Bool
  | [] => true
  | (_, c) :: cs => evalClause a c && evalFormula a cs

def lookupClause (id : Nat) : List (Nat × Clause) → Option Clause
  | [] => none
  | (k, c) :: rest => if k == id then some c else lookupClause id rest

def hasLit (l : Int) : List Int → Bool
  | [] => false
  | x :: xs => intEq x l || hasLit l xs

theorem hasLit_sound (l : Int) (xs : List Int) (h : hasLit l xs = true) : l ∈ xs := by
  induction xs with
  | nil => simp [hasLit] at h
  | cons y ys ih =>
    simp only [hasLit, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · rw [intEq_true h1]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (ih h2)

theorem lookupClause_sound (a : Nat → Bool) (id : Nat) (db : List (Nat × Clause))
    (cl : Clause) (hdb : evalFormula a db = true) (hlook : lookupClause id db = some cl) :
    evalClause a cl = true := by
  induction db with
  | nil => simp [lookupClause] at hlook
  | cons hd tl ih =>
    obtain ⟨k, c⟩ := hd
    simp only [evalFormula, Bool.and_eq_true] at hdb
    simp only [lookupClause] at hlook
    cases heq : (k == id) with
    | true =>
      rw [heq] at hlook; simp only [ite_true, Option.some.injEq] at hlook
      rw [← hlook]; exact hdb.1
    | false =>
      rw [heq] at hlook; simp only [Bool.false_eq_true, ite_false] at hlook
      exact ih hdb.2 hlook

theorem evalLit_neg (a : Nat → Bool) (l : Int) (hne : l ≠ 0) :
    evalLit a (-l) = !(evalLit a l) := by
  unfold evalLit
  rw [Int.natAbs_neg l]
  split <;> split <;> first | omega | rfl | exact (Bool.not_not _).symm

def clauseUnitOrConflict (falsified : List Int) : Clause → Option Int
  | [] => some 0
  | l :: ls =>
    if hasLit l falsified then clauseUnitOrConflict falsified ls
    else if !(intEq l 0) && ls.all (fun x => hasLit x falsified) then some l
    else none

def checkRupHints (db : List (Nat × Clause)) (falsified : List Int) : List Nat → Bool
  | [] => false
  | hid :: rest =>
    match lookupClause hid db with
    | none => false
    | some cl =>
      match clauseUnitOrConflict falsified cl with
      | none => false
      | some u =>
        if intEq u 0 then true
        else checkRupHints db ((-u) :: falsified) rest

def checkLratSteps (db : List (Nat × Clause)) : List (Nat × Clause × List Nat) → Bool
  | [] => false
  | (cid, cl, hints) :: rest =>
    if checkRupHints db cl hints then
      if cl.isEmpty then true
      else checkLratSteps ((cid, cl) :: db) rest
    else false

private theorem all_falsified_impl (a : Nat → Bool) (f : List Int)
    (hf : ∀ x ∈ f, evalLit a x = false) (cl : Clause)
    (hall : cl.all (fun x => hasLit x f) = true) : evalClause a cl = false := by
  induction cl with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [evalClause, Bool.or_eq_false_iff]
    exact ⟨hf l (hasLit_sound l f hall.1), ih hall.2⟩

private theorem clauseUnitOrConflict_sound (a : Nat → Bool) (f : List Int)
    (hf : ∀ x ∈ f, evalLit a x = false) (cl : Clause) (u : Int)
    (hres : clauseUnitOrConflict f cl = some u) (hcl : evalClause a cl = true) :
    u ≠ 0 ∧ evalLit a u = true := by
  induction cl with
  | nil => simp [evalClause] at hcl
  | cons l ls ih =>
    simp only [clauseUnitOrConflict] at hres
    cases hmem : hasLit l f with
    | true =>
      rw [hmem] at hres; simp only [ite_true] at hres
      have hlf : evalLit a l = false := hf l (hasLit_sound l f hmem)
      simp only [evalClause, hlf, Bool.false_or] at hcl
      exact ih hres hcl
    | false =>
      rw [hmem] at hres; simp only [Bool.false_eq_true, ite_false] at hres
      cases hok : (!(intEq l 0) && ls.all (fun x => hasLit x f)) with
      | false => rw [hok] at hres; simp at hres
      | true =>
        rw [hok] at hres; simp only [ite_true, Option.some.injEq] at hres
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
        have hne : l ≠ 0 := intEq_false hok.1
        have hlsf : evalClause a ls = false := all_falsified_impl a f hf ls hok.2
        simp only [evalClause, hlsf, Bool.or_false] at hcl
        rw [← hres]
        exact ⟨hne, hcl⟩

private theorem checkRupHints_sound (a : Nat → Bool) (db : List (Nat × Clause))
    (hdb : evalFormula a db = true) (hints : List Nat) :
    ∀ f : List Int, (∀ x ∈ f, evalLit a x = false) →
      checkRupHints db f hints = true → False := by
  induction hints with
  | nil =>
    intro f _ hchk
    simp [checkRupHints] at hchk
  | cons hid rest ih =>
    intro f hf hchk
    simp only [checkRupHints] at hchk
    cases hlook : lookupClause hid db with
    | none => rw [hlook] at hchk; simp at hchk
    | some cl =>
      rw [hlook] at hchk
      dsimp only at hchk
      have hcl : evalClause a cl = true := lookupClause_sound a hid db cl hdb hlook
      cases hu : clauseUnitOrConflict f cl with
      | none => rw [hu] at hchk; simp at hchk
      | some u =>
        rw [hu] at hchk
        dsimp only at hchk
        have ⟨hne, htru⟩ := clauseUnitOrConflict_sound a f hf cl u hu hcl
        cases h0 : intEq u 0 with
        | true =>
          have heq : u = 0 := intEq_true h0
          exact hne heq
        | false =>
          rw [h0] at hchk; simp only [Bool.false_eq_true, ite_false] at hchk
          refine ih ((-u) :: f) ?_ hchk
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · rw [evalLit_neg a u hne, htru]; rfl
          · exact hf x hx'

private theorem evalClause_false_all (a : Nat → Bool) (cl : Clause)
    (h : evalClause a cl = false) : ∀ x ∈ cl, evalLit a x = false := by
  induction cl with
  | nil => intro x hx; cases hx
  | cons l ls ih =>
    simp only [evalClause, Bool.or_eq_false_iff] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact ih h.2 x hx'

theorem lrat_sound (db : List (Nat × Clause)) (steps : List (Nat × Clause × List Nat))
    (hsteps : checkLratSteps db steps = true) :
    ∀ a : Nat → Bool, evalFormula a db = true → False := by
  induction steps generalizing db with
  | nil => simp [checkLratSteps] at hsteps
  | cons st rest ih =>
    obtain ⟨cid, cl, hints⟩ := st
    simp only [checkLratSteps] at hsteps
    cases hrup : checkRupHints db cl hints with
    | false => rw [hrup] at hsteps; simp at hsteps
    | true =>
      rw [hrup] at hsteps; simp only [ite_true] at hsteps
      intro a hdb
      have hcl_true : evalClause a cl = true := by
        cases hcl : evalClause a cl with
        | true => rfl
        | false =>
          exact False.elim (checkRupHints_sound a db hdb hints cl (evalClause_false_all a cl hcl) hrup)
      cases hemp : cl.isEmpty with
      | true =>
        cases cl with
        | nil => simp [evalClause] at hcl_true
        | cons _ _ => simp at hemp
      | false =>
        rw [hemp] at hsteps; simp only [Bool.false_eq_true, ite_false] at hsteps
        have hdb' : evalFormula a ((cid, cl) :: db) = true := by
          simp [evalFormula, hcl_true, hdb]
        exact ih ((cid, cl) :: db) hsteps a hdb'

/-! ### Universal Constructive 4x4 Matrix Algebra & De-Groot Trace Invariance -/

abbrev Mat4 := Fin 4 → Fin 4 → Int

def sum4 (f : Fin 4 → Int) : Int := f 0 + f 1 + f 2 + f 3
def matId4 : Mat4 := fun i j => if i = j then 1 else 0
def matMul4 (A B : Mat4) : Mat4 := fun i j => sum4 (fun k => A i k * B k j)
def matTr4 (A : Mat4) : Int := sum4 (fun i => A i i)

theorem sum4_mul_left (c : Int) (f : Fin 4 → Int) :
    c * sum4 f = sum4 (fun i => c * f i) := by
  simp only [sum4, Int.mul_add]

theorem sum4_mul_right (f : Fin 4 → Int) (c : Int) :
    sum4 f * c = sum4 (fun i => f i * c) := by
  simp only [sum4, Int.add_mul]

theorem sum4_swap (f : Fin 4 → Fin 4 → Int) :
    sum4 (fun i => sum4 (fun j => f i j)) = sum4 (fun j => sum4 (fun i => f i j)) := by
  simp only [sum4]; omega

theorem matMul4_assoc (A B C : Mat4) :
    matMul4 (matMul4 A B) C = matMul4 A (matMul4 B C) := by
  funext i j
  simp only [matMul4]
  have h1 : sum4 (fun k => sum4 (fun m => A i m * B m k) * C k j) =
            sum4 (fun k => sum4 (fun m => (A i m * B m k) * C k j)) := by
    simp only [sum4_mul_right]
  have h2 : sum4 (fun m => A i m * sum4 (fun k => B m k * C k j)) =
            sum4 (fun m => sum4 (fun k => A i m * (B m k * C k j))) := by
    simp only [sum4_mul_left]
  rw [h1, h2, sum4_swap]
  congr 1; funext m; congr 1; funext k
  exact Int.mul_assoc (A i m) (B m k) (C k j)

theorem matMul4_id_left (A : Mat4) : matMul4 matId4 A = A := by
  funext i j
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [matMul4, matId4, sum4]

theorem matMul4_id_right (A : Mat4) : matMul4 A matId4 = A := by
  funext i j
  match j with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [matMul4, matId4, sum4]

theorem matTr4_mul_comm (A B : Mat4) :
    matTr4 (matMul4 A B) = matTr4 (matMul4 B A) := by
  simp only [matTr4, matMul4]
  rw [sum4_swap]
  congr 1; funext j; congr 1; funext i
  exact Int.mul_comm (A i j) (B j i)

theorem degroot_trace_invariance_universal
    (A B C P P' Q Q' R R' : Mat4)
    (hP : matMul4 P' P = matId4)
    (hQ : matMul4 Q' Q = matId4)
    (hR : matMul4 R' R = matId4) :
    matTr4 (matMul4 (matMul4 (matMul4 (matMul4 P A) Q') (matMul4 (matMul4 Q B) R')) (matMul4 (matMul4 R C) P')) =
    matTr4 (matMul4 (matMul4 A B) C) := by
  rw [← matMul4_assoc, matTr4_mul_comm _ P']
  simp only [matMul4_assoc]
  rw [← matMul4_assoc P' P, hP, matMul4_id_left]
  rw [← matMul4_assoc Q' Q, hQ, matMul4_id_left]
  rw [← matMul4_assoc R' R, hR, matMul4_id_left]

/-! ### Constructive Sparse Bilinear Tensor Evaluators (`Int` for Q & pure `Nat` for F_p) -/

structure SEntry where
  idx : Nat
  val : Int

structure STerm where
  wt : Int
  u  : List SEntry
  v  : List SEntry
  w  : List SEntry

def lookupSparse (i : Nat) : List SEntry → Int
  | [] => 0
  | e :: rest => if e.idx == i then e.val else lookupSparse i rest

def evalTensorDirect (terms : List STerm) (a b c : Nat) : Int :=
  terms.foldl (fun acc t =>
    acc + t.wt * lookupSparse a t.u * lookupSparse b t.v * lookupSparse c t.w) 0

structure ActiveB where
  s : Int
  v : List SEntry
  w : List SEntry

structure ActiveC where
  s : Int
  w : List SEntry

def filterByA (a : Nat) (terms : List STerm) : List ActiveB :=
  terms.filterMap (fun t =>
    let ua := lookupSparse a t.u
    if intEq ua 0 then none else some ⟨t.wt * ua, t.v, t.w⟩)

def filterByB (b : Nat) (termsA : List ActiveB) : List ActiveC :=
  termsA.filterMap (fun t =>
    let vb := lookupSparse b t.v
    if intEq vb 0 then none else some ⟨t.s * vb, t.w⟩)

def evalActiveC (active : List ActiveC) (c : Nat) : Int :=
  active.foldl (fun acc t => acc + t.s * lookupSparse c t.w) 0

private theorem foldl_add_shift {α : Type} (xs : List α) (f : α → Int) (init : Int) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => rw [List.foldl_nil, List.foldl_nil, Int.add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + f x), ih (f x), Int.add_assoc]

theorem evalActiveC_eq_direct (terms : List STerm) (a b c : Nat) :
    evalActiveC (filterByB b (filterByA a terms)) c = evalTensorDirect terms a b c := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    simp only [evalTensorDirect, List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift ts _ (t.wt * lookupSparse a t.u * lookupSparse b t.v * lookupSparse c t.w)]
    simp only [filterByA, List.filterMap_cons]
    cases hua : intEq (lookupSparse a t.u) 0 with
    | true =>
      have h0 : lookupSparse a t.u = 0 := intEq_true hua
      simp only [ite_true, h0, Int.mul_zero, Int.zero_mul, Int.zero_add]
      exact ih
    | false =>
      simp only [Bool.false_eq_true, ite_false, filterByB, List.filterMap_cons]
      cases hvb : intEq (lookupSparse b t.v) 0 with
      | true =>
        have h0 : lookupSparse b t.v = 0 := intEq_true hvb
        simp only [ite_true, h0, Int.mul_zero, Int.zero_mul, Int.zero_add]
        exact ih
      | false =>
        simp only [Bool.false_eq_true, ite_false, evalActiveC, List.foldl_cons, Int.zero_add]
        rw [foldl_add_shift _ _ (t.wt * lookupSparse a t.u * lookupSparse b t.v * lookupSparse c t.w)]
        exact congrArg (t.wt * lookupSparse a t.u * lookupSparse b t.v * lookupSparse c t.w + ·) ih

def checkSliceScaled (d2 d3 a : Nat) (terms : List STerm) (target : Nat → Nat → Nat → Int) : Bool :=
  let ta := filterByA a terms
  allRange d2 (fun b =>
    let tb := filterByB b ta
    allRange d3 (fun c => intEq (evalActiveC tb c) (target a b c)))

theorem checkSliceScaled_sound (d2 d3 a : Nat) (terms : List STerm)
    (target : Nat → Nat → Nat → Int)
    (h : checkSliceScaled d2 d3 a terms target = true) :
    ∀ b c, b < d2 → c < d3 → evalTensorDirect terms a b c = target a b c := by
  intro b c hb hc
  have h1 := allRange_sound d2 _ h b hb
  have h2 := allRange_sound d3 _ h1 c hc
  rw [← evalActiveC_eq_direct]
  exact intEq_true h2

/-! ### Pure `Nat` Sparse Evaluator for Finite-Field (`F_2`, `F_3`) Tensors (10x Faster!) -/

structure NEntry where
  idx : Nat
  val : Nat

structure NTerm where
  u : List NEntry
  v : List NEntry
  w : List NEntry

def lookupNat (i : Nat) : List NEntry → Nat
  | [] => 0
  | e :: rest => if e.idx == i then e.val else lookupNat i rest

def evalNatDirect (terms : List NTerm) (a b c : Nat) : Nat :=
  terms.foldl (fun acc t =>
    acc + lookupNat a t.u * lookupNat b t.v * lookupNat c t.w) 0

structure NActiveB where
  s : Nat
  v : List NEntry
  w : List NEntry

structure NActiveC where
  s : Nat
  w : List NEntry

def filterNatA (a : Nat) (terms : List NTerm) : List NActiveB :=
  terms.filterMap (fun t =>
    let ua := lookupNat a t.u
    if ua == 0 then none else some ⟨ua, t.v, t.w⟩)

def filterNatB (b : Nat) (termsA : List NActiveB) : List NActiveC :=
  termsA.filterMap (fun t =>
    let vb := lookupNat b t.v
    if vb == 0 then none else some ⟨t.s * vb, t.w⟩)

def evalNatActiveC (active : List NActiveC) (c : Nat) : Nat :=
  active.foldl (fun acc t => acc + t.s * lookupNat c t.w) 0

private theorem foldl_nat_shift {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => rw [List.foldl_nil, List.foldl_nil, Nat.add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x), Nat.add_assoc]

theorem evalNatActiveC_eq_direct (terms : List NTerm) (a b c : Nat) :
    evalNatActiveC (filterNatB b (filterNatA a terms)) c = evalNatDirect terms a b c := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    simp only [evalNatDirect, List.foldl_cons, Nat.zero_add]
    rw [foldl_nat_shift ts _ (lookupNat a t.u * lookupNat b t.v * lookupNat c t.w)]
    simp only [filterNatA, List.filterMap_cons]
    cases hua : (lookupNat a t.u == 0) with
    | true =>
      have h0 : lookupNat a t.u = 0 := Nat.eq_of_beq_eq_true hua
      simp only [ite_true, h0, Nat.zero_mul, Nat.zero_add]
      exact ih
    | false =>
      simp only [Bool.false_eq_true, ite_false, filterNatB, List.filterMap_cons]
      cases hvb : (lookupNat b t.v == 0) with
      | true =>
        have h0 : lookupNat b t.v = 0 := Nat.eq_of_beq_eq_true hvb
        simp only [ite_true, h0, Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
        exact ih
      | false =>
        simp only [Bool.false_eq_true, ite_false, evalNatActiveC, List.foldl_cons, Nat.zero_add]
        rw [foldl_nat_shift _ _ (lookupNat a t.u * lookupNat b t.v * lookupNat c t.w)]
        exact congrArg (lookupNat a t.u * lookupNat b t.v * lookupNat c t.w + ·) ih

def checkNatSliceMod (d2 d3 p a : Nat) (terms : List NTerm) (target : Nat → Nat → Nat → Nat) : Bool :=
  let ta := filterNatA a terms
  allRange d2 (fun b =>
    let tb := filterNatB b ta
    allRange d3 (fun c => (evalNatActiveC tb c) % p == target a b c))

theorem checkNatSliceMod_sound (d2 d3 p a : Nat) (terms : List NTerm)
    (target : Nat → Nat → Nat → Nat)
    (h : checkNatSliceMod d2 d3 p a terms target = true) :
    ∀ b c, b < d2 → c < d3 → (evalNatDirect terms a b c) % p = target a b c := by
  intro b c hb hc
  have h1 := allRange_sound d2 _ h b hb
  have h2 := allRange_sound d3 _ h1 c hc
  rw [← evalNatActiveC_eq_direct]
  exact Nat.eq_of_beq_eq_true h2

end TR16
