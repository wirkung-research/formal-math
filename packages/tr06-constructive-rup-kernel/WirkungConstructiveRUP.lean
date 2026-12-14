/-
  Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
  Constructive, zero-Classical.choice Reverse Unit Propagation (RUP)
  soundness kernel and machine-checked propositional refutations in
  pure Lean 4.36.0 Core (Init only, zero Mathlib).
-/
import Init

namespace Wirkung.RUP

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev Valuation := Nat → Bool

def eval (v : Valuation) (l : Lit) : Bool := v l.1 == l.2
def flip (l : Lit) : Lit := (l.1, !l.2)
def sat (v : Valuation) (c : Clause) : Prop := c.any (eval v) = true
def consistent (v : Valuation) (bad : List Lit) : Prop :=
  ∀ l ∈ bad, eval v l = false

def listed (x : Lit) : List Lit → Bool
  | [] => false
  | y :: ys => if x = y then true else listed x ys

private theorem listed_mem (x : Lit) (xs : List Lit) (h : listed x xs = true) : x ∈ xs := by
  induction xs with
  | nil => simp [listed] at h
  | cons y ys ih =>
    by_cases eq : x = y
    · exact List.mem_cons.mpr (Or.inl eq)
    · exact List.mem_cons_of_mem _ (ih (by simpa only [listed, ite_eq_right eq] using h))

/-- Transfer satisfaction from an original clause to a deduplicated or weakened clause. -/
theorem covered (v : Valuation) (source target : Clause) (h : sat v source)
    (ok : source.all (fun l => listed l target) = true) : sat v target := by
  obtain ⟨l, hl, e⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨l, listed_mem l target (List.all_eq_true.mp ok l hl), e⟩

/-- Hint-guided Reverse Unit Propagation checker. A step succeeds when the terminal
    hint clause has no unrefuted literal under the accumulated negation trail. -/
def checkHints (bad : List Lit) : List Clause → Bool
  | [] => false
  | c :: hints =>
    match c.filter (fun l => !(listed l bad)) with
    | [] => true
    | [l] => checkHints (flip l :: bad) hints
    | _ => false

private theorem flip_false (v : Valuation) (l : Lit) (h : eval v l = true) :
    eval v (flip l) = false := by
  rcases l with ⟨i, p⟩
  cases p <;> cases H : v i <;> simp_all [eval, flip]

/-- Inductive soundness of hint-guided Reverse Unit Propagation for any valuation. -/
theorem checkHints_sound (v : Valuation) (bad : List Lit) (hints : List Clause)
    (allSat : ∀ c ∈ hints, sat v c) (hb : consistent v bad)
    (ok : checkHints bad hints = true) : False := by
  induction hints generalizing bad with
  | nil => simp [checkHints] at ok
  | cons c cs ih =>
    obtain ⟨t, ht, et⟩ := List.any_eq_true.mp (allSat c (by simp))
    have tn : t ∉ bad := by
      intro hm
      have := hb t hm
      simp_all
    have mem : t ∈ c.filter (fun l => !(listed l bad)) := by
      apply List.mem_filter.mpr
      refine ⟨ht, ?_⟩
      cases h : listed t bad with
      | false => rfl
      | true => exact False.elim (tn (listed_mem t bad h))
    cases h : c.filter (fun l => !(listed l bad)) with
    | nil => rw [h] at mem; simp at mem
    | cons l rest =>
      cases rest with
      | nil =>
        rw [h] at mem
        have tl : t = l := by simpa using mem
        subst t
        apply ih (flip l :: bad) (fun d hd => allSat _ (List.mem_cons_of_mem _ hd))
        · intro k hk
          rcases List.mem_cons.mp hk with he | hm
          · subst k; exact flip_false v l et
          · exact hb _ hm
        · simpa only [checkHints, h] using ok
      | cons a rest => simp only [checkHints, h, Bool.false_eq_true] at ok

/-- Any clause verified by `checkHints` is logically entailed by its hints. -/
theorem addition (v : Valuation) (c : Clause) (hints : List Clause)
    (allSat : ∀ d ∈ hints, sat v d) (ok : checkHints c hints = true) : sat v c := by
  cases h : c.any (eval v) with
  | true => exact h
  | false =>
    apply False.elim
    apply checkHints_sound v c hints allSat _ ok
    intro k hk
    cases e : eval v k with
    | false => rfl
    | true =>
      have q : c.any (eval v) = true := List.any_eq_true.mpr ⟨k, hk, e⟩
      simp_all

def premises (v : Valuation) : List Clause → Prop
  | [] => True
  | c :: cs => sat v c ∧ premises v cs

theorem premiseAt {v : Valuation} {cs : List Clause} (hp : premises v cs)
    {d : Clause} (hm : d ∈ cs) : sat v d := by
  induction cs with
  | nil => simp at hm
  | cons a rest ih =>
    rcases List.mem_cons.mp hm with h | h
    · subst d; exact hp.1
    · exact ih hp.2 h

/-- Direct RUP clause addition from a conjunction of premise clauses. -/
theorem additionOf (v : Valuation) (c : Clause) (hints : List Clause)
    (hs : premises v hints) (ok : checkHints c hints = true) : sat v c :=
  addition v c hints (fun _ hm => premiseAt hs hm) ok

/-- Odd-charge Tseitin parity formula on K_4 (6 variables, 16 clauses, 15 RUP steps). -/
def k4_c0 : Clause := [(1, true), (2, true), (3, true)]
def k4_c1 : Clause := [(1, false), (2, false), (3, true)]
def k4_c2 : Clause := [(1, false), (2, true), (3, false)]
def k4_c3 : Clause := [(1, true), (2, false), (3, false)]
def k4_c4 : Clause := [(1, false), (4, true), (5, true)]
def k4_c5 : Clause := [(1, true), (4, false), (5, true)]
def k4_c6 : Clause := [(1, true), (4, true), (5, false)]
def k4_c7 : Clause := [(1, false), (4, false), (5, false)]
def k4_c8 : Clause := [(2, false), (4, true), (6, true)]
def k4_c9 : Clause := [(2, true), (4, false), (6, true)]
def k4_c10 : Clause := [(2, true), (4, true), (6, false)]
def k4_c11 : Clause := [(2, false), (4, false), (6, false)]
def k4_c12 : Clause := [(3, false), (5, true), (6, true)]
def k4_c13 : Clause := [(3, true), (5, false), (6, true)]
def k4_c14 : Clause := [(3, true), (5, true), (6, false)]
def k4_c15 : Clause := [(3, false), (5, false), (6, false)]
def k4_c16 : Clause := [(1, false), (2, false), (4, false)]
def k4_c17 : Clause := [(1, false), (2, false), (4, true)]
def k4_c18 : Clause := [(1, false), (2, false)]
def k4_c19 : Clause := [(1, false), (2, true), (4, false)]
def k4_c20 : Clause := [(1, false), (2, true), (4, true)]
def k4_c21 : Clause := [(1, false), (2, true)]
def k4_c22 : Clause := [(1, false)]
def k4_c23 : Clause := [(1, true), (2, false), (4, false)]
def k4_c24 : Clause := [(1, true), (2, false), (4, true)]
def k4_c25 : Clause := [(1, true), (2, false)]
def k4_c26 : Clause := [(1, true), (2, true), (4, false)]
def k4_c27 : Clause := [(1, true), (2, true), (4, true)]
def k4_c28 : Clause := [(1, true), (2, true)]
def k4_c29 : Clause := [(1, true)]
def k4_c30 : Clause := []
def k4_formula : List Clause := [k4_c0, k4_c1, k4_c2, k4_c3, k4_c4, k4_c5, k4_c6, k4_c7, k4_c8, k4_c9, k4_c10, k4_c11, k4_c12, k4_c13, k4_c14, k4_c15]

theorem tseitinK4_unsat (v : Valuation) (h : premises v k4_formula) : False := by
  have h0 : sat v k4_c0 := h.1
  have r0 := h.2
  have h1 : sat v k4_c1 := r0.1
  have r1 := r0.2
  have h2 : sat v k4_c2 := r1.1
  have r2 := r1.2
  have h3 : sat v k4_c3 := r2.1
  have r3 := r2.2
  have h4 : sat v k4_c4 := r3.1
  have r4 := r3.2
  have h5 : sat v k4_c5 := r4.1
  have r5 := r4.2
  have h6 : sat v k4_c6 := r5.1
  have r6 := r5.2
  have h7 : sat v k4_c7 := r6.1
  have r7 := r6.2
  have h8 : sat v k4_c8 := r7.1
  have r8 := r7.2
  have h9 : sat v k4_c9 := r8.1
  have r9 := r8.2
  have h10 : sat v k4_c10 := r9.1
  have r10 := r9.2
  have h11 : sat v k4_c11 := r10.1
  have r11 := r10.2
  have h12 : sat v k4_c12 := r11.1
  have r12 := r11.2
  have h13 : sat v k4_c13 := r12.1
  have r13 := r12.2
  have h14 : sat v k4_c14 := r13.1
  have r14 := r13.2
  have h15 : sat v k4_c15 := r14.1
  have h16 : sat v k4_c16 := additionOf v k4_c16 [k4_c1, k4_c2, k4_c3, k4_c7, k4_c4, k4_c5, k4_c11, k4_c8, k4_c9, k4_c12] (And.intro h1 (And.intro h2 (And.intro h3 (And.intro h7 (And.intro h4 (And.intro h5 (And.intro h11 (And.intro h8 (And.intro h9 (And.intro h12 (True.intro))))))))))) (by decide)
  have h17 : sat v k4_c17 := additionOf v k4_c17 [k4_c1, k4_c2, k4_c3, k4_c4, k4_c6, k4_c7, k4_c8, k4_c10, k4_c11, k4_c15] (And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 (And.intro h6 (And.intro h7 (And.intro h8 (And.intro h10 (And.intro h11 (And.intro h15 (True.intro))))))))))) (by decide)
  have h18 : sat v k4_c18 := additionOf v k4_c18 [k4_c1, k4_c2, k4_c3, k4_c16, k4_c4, k4_c6, k4_c7, k4_c8, k4_c10, k4_c11, k4_c15] (And.intro h1 (And.intro h2 (And.intro h3 (And.intro h16 (And.intro h4 (And.intro h6 (And.intro h7 (And.intro h8 (And.intro h10 (And.intro h11 (And.intro h15 (True.intro)))))))))))) (by decide)
  have h19 : sat v k4_c19 := additionOf v k4_c19 [k4_c2, k4_c0, k4_c1, k4_c7, k4_c4, k4_c5, k4_c9, k4_c10, k4_c11, k4_c14] (And.intro h2 (And.intro h0 (And.intro h1 (And.intro h7 (And.intro h4 (And.intro h5 (And.intro h9 (And.intro h10 (And.intro h11 (And.intro h14 (True.intro))))))))))) (by decide)
  have h20 : sat v k4_c20 := additionOf v k4_c20 [k4_c2, k4_c0, k4_c1, k4_c4, k4_c6, k4_c7, k4_c10, k4_c8, k4_c9, k4_c13] (And.intro h2 (And.intro h0 (And.intro h1 (And.intro h4 (And.intro h6 (And.intro h7 (And.intro h10 (And.intro h8 (And.intro h9 (And.intro h13 (True.intro))))))))))) (by decide)
  have h21 : sat v k4_c21 := additionOf v k4_c21 [k4_c2, k4_c0, k4_c1, k4_c18, k4_c19, k4_c4, k4_c6, k4_c7, k4_c10, k4_c8, k4_c9, k4_c13] (And.intro h2 (And.intro h0 (And.intro h1 (And.intro h18 (And.intro h19 (And.intro h4 (And.intro h6 (And.intro h7 (And.intro h10 (And.intro h8 (And.intro h9 (And.intro h13 (True.intro))))))))))))) (by decide)
  have h22 : sat v k4_c22 := additionOf v k4_c22 [k4_c18, k4_c2, k4_c0, k4_c1, k4_c19, k4_c4, k4_c6, k4_c7, k4_c10, k4_c8, k4_c9, k4_c13] (And.intro h18 (And.intro h2 (And.intro h0 (And.intro h1 (And.intro h19 (And.intro h4 (And.intro h6 (And.intro h7 (And.intro h10 (And.intro h8 (And.intro h9 (And.intro h13 (True.intro))))))))))))) (by decide)
  have h23 : sat v k4_c23 := additionOf v k4_c23 [k4_c3, k4_c0, k4_c1, k4_c5, k4_c6, k4_c7, k4_c11, k4_c8, k4_c9, k4_c13] (And.intro h3 (And.intro h0 (And.intro h1 (And.intro h5 (And.intro h6 (And.intro h7 (And.intro h11 (And.intro h8 (And.intro h9 (And.intro h13 (True.intro))))))))))) (by decide)
  have h24 : sat v k4_c24 := additionOf v k4_c24 [k4_c3, k4_c0, k4_c1, k4_c6, k4_c4, k4_c5, k4_c8, k4_c10, k4_c11, k4_c14] (And.intro h3 (And.intro h0 (And.intro h1 (And.intro h6 (And.intro h4 (And.intro h5 (And.intro h8 (And.intro h10 (And.intro h11 (And.intro h14 (True.intro))))))))))) (by decide)
  have h25 : sat v k4_c25 := additionOf v k4_c25 [k4_c3, k4_c0, k4_c1, k4_c18, k4_c22, k4_c23, k4_c6, k4_c4, k4_c5, k4_c8, k4_c10, k4_c11, k4_c14] (And.intro h3 (And.intro h0 (And.intro h1 (And.intro h18 (And.intro h22 (And.intro h23 (And.intro h6 (And.intro h4 (And.intro h5 (And.intro h8 (And.intro h10 (And.intro h11 (And.intro h14 (True.intro)))))))))))))) (by decide)
  have h26 : sat v k4_c26 := additionOf v k4_c26 [k4_c0, k4_c2, k4_c3, k4_c5, k4_c6, k4_c7, k4_c9, k4_c10, k4_c11, k4_c15] (And.intro h0 (And.intro h2 (And.intro h3 (And.intro h5 (And.intro h6 (And.intro h7 (And.intro h9 (And.intro h10 (And.intro h11 (And.intro h15 (True.intro))))))))))) (by decide)
  have h27 : sat v k4_c27 := additionOf v k4_c27 [k4_c0, k4_c2, k4_c3, k4_c6, k4_c4, k4_c5, k4_c10, k4_c8, k4_c9, k4_c12] (And.intro h0 (And.intro h2 (And.intro h3 (And.intro h6 (And.intro h4 (And.intro h5 (And.intro h10 (And.intro h8 (And.intro h9 (And.intro h12 (True.intro))))))))))) (by decide)
  have h28 : sat v k4_c28 := additionOf v k4_c28 [k4_c0, k4_c2, k4_c3, k4_c21, k4_c22, k4_c25, k4_c26, k4_c6, k4_c4, k4_c5, k4_c10, k4_c8, k4_c9, k4_c12] (And.intro h0 (And.intro h2 (And.intro h3 (And.intro h21 (And.intro h22 (And.intro h25 (And.intro h26 (And.intro h6 (And.intro h4 (And.intro h5 (And.intro h10 (And.intro h8 (And.intro h9 (And.intro h12 (True.intro))))))))))))))) (by decide)
  have h29 : sat v k4_c29 := additionOf v k4_c29 [k4_c22, k4_c25, k4_c0, k4_c2, k4_c3, k4_c21, k4_c26, k4_c6, k4_c4, k4_c5, k4_c10, k4_c8, k4_c9, k4_c12] (And.intro h22 (And.intro h25 (And.intro h0 (And.intro h2 (And.intro h3 (And.intro h21 (And.intro h26 (And.intro h6 (And.intro h4 (And.intro h5 (And.intro h10 (And.intro h8 (And.intro h9 (And.intro h12 (True.intro))))))))))))))) (by decide)
  have h30 : sat v k4_c30 := additionOf v k4_c30 [k4_c22, k4_c25, k4_c0, k4_c2, k4_c3, k4_c21, k4_c26, k4_c6, k4_c4, k4_c5, k4_c10, k4_c8, k4_c9, k4_c12] (And.intro h22 (And.intro h25 (And.intro h0 (And.intro h2 (And.intro h3 (And.intro h21 (And.intro h26 (And.intro h6 (And.intro h4 (And.intro h5 (And.intro h10 (And.intro h8 (And.intro h9 (And.intro h12 (True.intro))))))))))))))) (by decide)
  exact Bool.noConfusion h30

/-- Pigeonhole principle PHP(4,3) (12 variables, 22 clauses, 17 RUP steps). -/
def php43_c0 : Clause := [(1, true), (2, true), (3, true)]
def php43_c1 : Clause := [(4, true), (5, true), (6, true)]
def php43_c2 : Clause := [(7, true), (8, true), (9, true)]
def php43_c3 : Clause := [(10, true), (11, true), (12, true)]
def php43_c4 : Clause := [(1, false), (4, false)]
def php43_c5 : Clause := [(1, false), (7, false)]
def php43_c6 : Clause := [(1, false), (10, false)]
def php43_c7 : Clause := [(4, false), (7, false)]
def php43_c8 : Clause := [(4, false), (10, false)]
def php43_c9 : Clause := [(7, false), (10, false)]
def php43_c10 : Clause := [(2, false), (5, false)]
def php43_c11 : Clause := [(2, false), (8, false)]
def php43_c12 : Clause := [(2, false), (11, false)]
def php43_c13 : Clause := [(5, false), (8, false)]
def php43_c14 : Clause := [(5, false), (11, false)]
def php43_c15 : Clause := [(8, false), (11, false)]
def php43_c16 : Clause := [(3, false), (6, false)]
def php43_c17 : Clause := [(3, false), (9, false)]
def php43_c18 : Clause := [(3, false), (12, false)]
def php43_c19 : Clause := [(6, false), (9, false)]
def php43_c20 : Clause := [(6, false), (12, false)]
def php43_c21 : Clause := [(9, false), (12, false)]
def php43_c22 : Clause := [(1, false), (2, false)]
def php43_c23 : Clause := [(1, false), (2, true), (3, false)]
def php43_c24 : Clause := [(1, false), (2, true), (3, true), (5, false)]
def php43_c25 : Clause := [(1, false), (2, true), (3, true), (5, true)]
def php43_c26 : Clause := [(1, false), (2, true), (3, true)]
def php43_c27 : Clause := [(1, false), (2, true)]
def php43_c28 : Clause := [(1, false)]
def php43_c29 : Clause := [(1, true), (2, false), (3, false)]
def php43_c30 : Clause := [(1, true), (2, false), (3, true), (4, false)]
def php43_c31 : Clause := [(1, true), (2, false), (3, true), (4, true)]
def php43_c32 : Clause := [(1, true), (2, false), (3, true)]
def php43_c33 : Clause := [(1, true), (2, false)]
def php43_c34 : Clause := [(1, true), (2, true), (4, false)]
def php43_c35 : Clause := [(1, true), (2, true), (4, true)]
def php43_c36 : Clause := [(1, true), (2, true)]
def php43_c37 : Clause := [(1, true)]
def php43_c38 : Clause := []
def php43_formula : List Clause := [php43_c0, php43_c1, php43_c2, php43_c3, php43_c4, php43_c5, php43_c6, php43_c7, php43_c8, php43_c9, php43_c10, php43_c11, php43_c12, php43_c13, php43_c14, php43_c15, php43_c16, php43_c17, php43_c18, php43_c19, php43_c20, php43_c21]

theorem php43_unsat (v : Valuation) (h : premises v php43_formula) : False := by
  have h0 : sat v php43_c0 := h.1
  have r0 := h.2
  have h1 : sat v php43_c1 := r0.1
  have r1 := r0.2
  have h2 : sat v php43_c2 := r1.1
  have r2 := r1.2
  have h3 : sat v php43_c3 := r2.1
  have r3 := r2.2
  have h4 : sat v php43_c4 := r3.1
  have r4 := r3.2
  have h5 : sat v php43_c5 := r4.1
  have r5 := r4.2
  have h6 : sat v php43_c6 := r5.1
  have r6 := r5.2
  have h7 : sat v php43_c7 := r6.1
  have r7 := r6.2
  have h8 : sat v php43_c8 := r7.1
  have r8 := r7.2
  have h9 : sat v php43_c9 := r8.1
  have r9 := r8.2
  have h10 : sat v php43_c10 := r9.1
  have r10 := r9.2
  have h11 : sat v php43_c11 := r10.1
  have r11 := r10.2
  have h12 : sat v php43_c12 := r11.1
  have r12 := r11.2
  have h13 : sat v php43_c13 := r12.1
  have r13 := r12.2
  have h14 : sat v php43_c14 := r13.1
  have r14 := r13.2
  have h15 : sat v php43_c15 := r14.1
  have r15 := r14.2
  have h16 : sat v php43_c16 := r15.1
  have r16 := r15.2
  have h17 : sat v php43_c17 := r16.1
  have r17 := r16.2
  have h18 : sat v php43_c18 := r17.1
  have r18 := r17.2
  have h19 : sat v php43_c19 := r18.1
  have r19 := r18.2
  have h20 : sat v php43_c20 := r19.1
  have r20 := r19.2
  have h21 : sat v php43_c21 := r20.1
  have h22 : sat v php43_c22 := additionOf v php43_c22 [php43_c4, php43_c5, php43_c6, php43_c10, php43_c1, php43_c11, php43_c2, php43_c12, php43_c3, php43_c16, php43_c17, php43_c18, php43_c19] (And.intro h4 (And.intro h5 (And.intro h6 (And.intro h10 (And.intro h1 (And.intro h11 (And.intro h2 (And.intro h12 (And.intro h3 (And.intro h16 (And.intro h17 (And.intro h18 (And.intro h19 (True.intro)))))))))))))) (by decide)
  have h23 : sat v php43_c23 := additionOf v php43_c23 [php43_c4, php43_c5, php43_c6, php43_c16, php43_c1, php43_c10, php43_c13, php43_c2, php43_c14, php43_c3, php43_c17] (And.intro h4 (And.intro h5 (And.intro h6 (And.intro h16 (And.intro h1 (And.intro h10 (And.intro h13 (And.intro h2 (And.intro h14 (And.intro h3 (And.intro h17 (True.intro)))))))))))) (by decide)
  have h24 : sat v php43_c24 := additionOf v php43_c24 [php43_c0, php43_c4, php43_c5, php43_c6, php43_c10, php43_c13, php43_c2, php43_c14, php43_c3, php43_c17, php43_c18, php43_c19, php43_c1, php43_c20, php43_c21] (And.intro h0 (And.intro h4 (And.intro h5 (And.intro h6 (And.intro h10 (And.intro h13 (And.intro h2 (And.intro h14 (And.intro h3 (And.intro h17 (And.intro h18 (And.intro h19 (And.intro h1 (And.intro h20 (And.intro h21 (True.intro)))))))))))))))) (by decide)
  have h25 : sat v php43_c25 := additionOf v php43_c25 [php43_c0, php43_c4, php43_c1, php43_c5, php43_c6, php43_c16, php43_c19, php43_c2, php43_c11, php43_c13, php43_c15, php43_c3, php43_c18, php43_c20] (And.intro h0 (And.intro h4 (And.intro h1 (And.intro h5 (And.intro h6 (And.intro h16 (And.intro h19 (And.intro h2 (And.intro h11 (And.intro h13 (And.intro h15 (And.intro h3 (And.intro h18 (And.intro h20 (True.intro))))))))))))))) (by decide)
  have h26 : sat v php43_c26 := additionOf v php43_c26 [php43_c0, php43_c4, php43_c5, php43_c6, php43_c22, php43_c23, php43_c24, php43_c1, php43_c16, php43_c19, php43_c2, php43_c11, php43_c13, php43_c15, php43_c3, php43_c18, php43_c20] (And.intro h0 (And.intro h4 (And.intro h5 (And.intro h6 (And.intro h22 (And.intro h23 (And.intro h24 (And.intro h1 (And.intro h16 (And.intro h19 (And.intro h2 (And.intro h11 (And.intro h13 (And.intro h15 (And.intro h3 (And.intro h18 (And.intro h20 (True.intro)))))))))))))))))) (by decide)
  have h27 : sat v php43_c27 := additionOf v php43_c27 [php43_c4, php43_c5, php43_c6, php43_c22, php43_c23, php43_c0, php43_c24, php43_c1, php43_c16, php43_c19, php43_c2, php43_c11, php43_c13, php43_c15, php43_c3, php43_c18, php43_c20] (And.intro h4 (And.intro h5 (And.intro h6 (And.intro h22 (And.intro h23 (And.intro h0 (And.intro h24 (And.intro h1 (And.intro h16 (And.intro h19 (And.intro h2 (And.intro h11 (And.intro h13 (And.intro h15 (And.intro h3 (And.intro h18 (And.intro h20 (True.intro)))))))))))))))))) (by decide)
  have h28 : sat v php43_c28 := additionOf v php43_c28 [php43_c4, php43_c5, php43_c6, php43_c22, php43_c23, php43_c0, php43_c24, php43_c1, php43_c16, php43_c19, php43_c2, php43_c11, php43_c13, php43_c15, php43_c3, php43_c18, php43_c20] (And.intro h4 (And.intro h5 (And.intro h6 (And.intro h22 (And.intro h23 (And.intro h0 (And.intro h24 (And.intro h1 (And.intro h16 (And.intro h19 (And.intro h2 (And.intro h11 (And.intro h13 (And.intro h15 (And.intro h3 (And.intro h18 (And.intro h20 (True.intro)))))))))))))))))) (by decide)
  have h29 : sat v php43_c29 := additionOf v php43_c29 [php43_c10, php43_c11, php43_c12, php43_c16, php43_c1, php43_c4, php43_c7, php43_c2, php43_c8, php43_c3, php43_c17] (And.intro h10 (And.intro h11 (And.intro h12 (And.intro h16 (And.intro h1 (And.intro h4 (And.intro h7 (And.intro h2 (And.intro h8 (And.intro h3 (And.intro h17 (True.intro)))))))))))) (by decide)
  have h30 : sat v php43_c30 := additionOf v php43_c30 [php43_c0, php43_c4, php43_c7, php43_c8, php43_c10, php43_c11, php43_c2, php43_c12, php43_c3, php43_c17, php43_c18, php43_c19, php43_c1, php43_c20, php43_c21] (And.intro h0 (And.intro h4 (And.intro h7 (And.intro h8 (And.intro h10 (And.intro h11 (And.intro h2 (And.intro h12 (And.intro h3 (And.intro h17 (And.intro h18 (And.intro h19 (And.intro h1 (And.intro h20 (And.intro h21 (True.intro)))))))))))))))) (by decide)
  have h31 : sat v php43_c31 := additionOf v php43_c31 [php43_c0, php43_c10, php43_c1, php43_c11, php43_c12, php43_c16, php43_c19, php43_c2, php43_c5, php43_c7, php43_c9, php43_c3, php43_c18, php43_c20] (And.intro h0 (And.intro h10 (And.intro h1 (And.intro h11 (And.intro h12 (And.intro h16 (And.intro h19 (And.intro h2 (And.intro h5 (And.intro h7 (And.intro h9 (And.intro h3 (And.intro h18 (And.intro h20 (True.intro))))))))))))))) (by decide)
  have h32 : sat v php43_c32 := additionOf v php43_c32 [php43_c0, php43_c10, php43_c11, php43_c12, php43_c22, php43_c28, php43_c29, php43_c30, php43_c1, php43_c16, php43_c19, php43_c2, php43_c5, php43_c7, php43_c9, php43_c3, php43_c18, php43_c20] (And.intro h0 (And.intro h10 (And.intro h11 (And.intro h12 (And.intro h22 (And.intro h28 (And.intro h29 (And.intro h30 (And.intro h1 (And.intro h16 (And.intro h19 (And.intro h2 (And.intro h5 (And.intro h7 (And.intro h9 (And.intro h3 (And.intro h18 (And.intro h20 (True.intro))))))))))))))))))) (by decide)
  have h33 : sat v php43_c33 := additionOf v php43_c33 [php43_c10, php43_c11, php43_c12, php43_c22, php43_c28, php43_c29, php43_c0, php43_c30, php43_c1, php43_c16, php43_c19, php43_c2, php43_c5, php43_c7, php43_c9, php43_c3, php43_c18, php43_c20] (And.intro h10 (And.intro h11 (And.intro h12 (And.intro h22 (And.intro h28 (And.intro h29 (And.intro h0 (And.intro h30 (And.intro h1 (And.intro h16 (And.intro h19 (And.intro h2 (And.intro h5 (And.intro h7 (And.intro h9 (And.intro h3 (And.intro h18 (And.intro h20 (True.intro))))))))))))))))))) (by decide)
  have h34 : sat v php43_c34 := additionOf v php43_c34 [php43_c0, php43_c4, php43_c7, php43_c8, php43_c16, php43_c17, php43_c2, php43_c11, php43_c13, php43_c1, php43_c15, php43_c3, php43_c18] (And.intro h0 (And.intro h4 (And.intro h7 (And.intro h8 (And.intro h16 (And.intro h17 (And.intro h2 (And.intro h11 (And.intro h13 (And.intro h1 (And.intro h15 (And.intro h3 (And.intro h18 (True.intro)))))))))))))) (by decide)
  have h35 : sat v php43_c35 := additionOf v php43_c35 [php43_c0, php43_c16, php43_c1, php43_c10, php43_c13, php43_c14, php43_c17, php43_c2, php43_c5, php43_c7, php43_c9, php43_c3, php43_c18] (And.intro h0 (And.intro h16 (And.intro h1 (And.intro h10 (And.intro h13 (And.intro h14 (And.intro h17 (And.intro h2 (And.intro h5 (And.intro h7 (And.intro h9 (And.intro h3 (And.intro h18 (True.intro)))))))))))))) (by decide)
  have h36 : sat v php43_c36 := additionOf v php43_c36 [php43_c0, php43_c16, php43_c17, php43_c18, php43_c23, php43_c27, php43_c28, php43_c29, php43_c33, php43_c34, php43_c1, php43_c10, php43_c13, php43_c2, php43_c5, php43_c7, php43_c9, php43_c3, php43_c12, php43_c14] (And.intro h0 (And.intro h16 (And.intro h17 (And.intro h18 (And.intro h23 (And.intro h27 (And.intro h28 (And.intro h29 (And.intro h33 (And.intro h34 (And.intro h1 (And.intro h10 (And.intro h13 (And.intro h2 (And.intro h5 (And.intro h7 (And.intro h9 (And.intro h3 (And.intro h12 (And.intro h14 (True.intro))))))))))))))))))))) (by decide)
  have h37 : sat v php43_c37 := additionOf v php43_c37 [php43_c28, php43_c33, php43_c0, php43_c16, php43_c17, php43_c18, php43_c23, php43_c27, php43_c29, php43_c34, php43_c1, php43_c10, php43_c13, php43_c2, php43_c5, php43_c7, php43_c9, php43_c3, php43_c12, php43_c14] (And.intro h28 (And.intro h33 (And.intro h0 (And.intro h16 (And.intro h17 (And.intro h18 (And.intro h23 (And.intro h27 (And.intro h29 (And.intro h34 (And.intro h1 (And.intro h10 (And.intro h13 (And.intro h2 (And.intro h5 (And.intro h7 (And.intro h9 (And.intro h3 (And.intro h12 (And.intro h14 (True.intro))))))))))))))))))))) (by decide)
  have h38 : sat v php43_c38 := additionOf v php43_c38 [php43_c28, php43_c33, php43_c0, php43_c16, php43_c17, php43_c18, php43_c23, php43_c27, php43_c29, php43_c34, php43_c1, php43_c10, php43_c13, php43_c2, php43_c5, php43_c7, php43_c9, php43_c3, php43_c12, php43_c14] (And.intro h28 (And.intro h33 (And.intro h0 (And.intro h16 (And.intro h17 (And.intro h18 (And.intro h23 (And.intro h27 (And.intro h29 (And.intro h34 (And.intro h1 (And.intro h10 (And.intro h13 (And.intro h2 (And.intro h5 (And.intro h7 (And.intro h9 (And.intro h3 (And.intro h12 (And.intro h14 (True.intro))))))))))))))))))))) (by decide)
  exact Bool.noConfusion h38

end Wirkung.RUP
