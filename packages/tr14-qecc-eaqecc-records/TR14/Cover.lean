/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import Init
namespace TR14
set_option autoImplicit false

local instance (priority := 2000) : LawfulBEq Nat where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

def cover (masks : Array Nat) : Nat → Nat → Nat → Bool
  | 0, _, x => x != 0
  | _ + 1, 0, x => x != 0
  | n + 1, b + 1, x =>
    cover masks n b (x &&& masks[n]!) && cover masks n (b + 1) x

/-- Split helper for top-level parallel/chunked verification of large covers. -/
theorem cover_step (masks : Array Nat) (n b x : Nat)
    (h1 : cover masks n b (x &&& masks[n]!) = true)
    (h2 : cover masks n (b + 1) x = true) :
    cover masks (n + 1) (b + 1) x = true := by
  simp [cover, h1, h2]

private theorem fewer (n : Nat) (xs : List Nat) (h : n ∈ xs) :
    (xs.filter (fun i => i != n)).length < xs.length := by
  induction xs with
  | nil => simp at h
  | cons a t ih =>
    by_cases eq : a = n
    · subst a
      simp only [bne_self_eq_false, List.filter_cons_of_neg, Bool.false_eq_true,
        not_false_eq_true, List.length_cons]
      have := List.length_filter_le (fun i => i != n) t
      omega
    · have h' : n ∈ t := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      simpa [List.filter_cons, eq] using ih h'

private theorem nonzeroBit (x : Nat) (h : x ≠ 0) : ∃ j, x.testBit j = true := by
  by_cases odd : x % 2 = 1
  · exact ⟨0, by simpa [Nat.testBit_zero] using odd⟩
  · obtain ⟨i, hi⟩ := nonzeroBit (x / 2) (by omega)
    exact ⟨i + 1, by simpa only [Nat.testBit_add_one] using hi⟩
termination_by x

theorem cover_sound (masks : Array Nat) (n b x : Nat) (ok : cover masks n b x = true)
    (tail : List Nat) (bound : ∀ i ∈ tail, i < n) (size : tail.length ≤ b) :
    ∃ j, x.testBit j = true ∧ ∀ i ∈ tail, (masks[i]!).testBit j = true := by
  induction n generalizing b x tail with
  | zero =>
    have h : x ≠ 0 := by simpa [cover] using ok
    cases tail with
    | nil => obtain ⟨j, hj⟩ := nonzeroBit x h; exact ⟨j, hj, by simp⟩
    | cons a t => exact False.elim (Nat.not_lt_zero _ (bound a (by simp)))
  | succ n ih =>
    cases b with
    | zero =>
      have h : x ≠ 0 := by simpa [cover] using ok
      cases tail with
      | nil => obtain ⟨j, hj⟩ := nonzeroBit x h; exact ⟨j, hj, by simp⟩
      | cons a t => simp at size
    | succ b =>
      have checks := Bool.and_eq_true_iff.mp ok
      by_cases mem : n ∈ tail
      · let small := tail.filter (fun i => i != n)
        have smaller : small.length < tail.length := fewer n tail mem
        obtain ⟨j, hj, h⟩ := ih b _ checks.1 small (by
          intro i hi
          obtain ⟨ht, ne⟩ := List.mem_filter.mp hi
          have := bound i ht
          have : i ≠ n := by simpa using ne
          omega) (by omega)
        have both := Bool.and_eq_true_iff.mp ((Nat.testBit_and ..) ▸ hj)
        refine ⟨j, both.1, ?_⟩
        intro i hi
        by_cases eq : i = n
        · simpa [eq] using both.2
        · exact h i (List.mem_filter.mpr ⟨hi, by simpa using eq⟩)
      · exact ih (b + 1) x checks.2 tail (by
          intro i hi
          have := bound i hi
          have : i ≠ n := fun eq => mem (eq ▸ hi)
          omega) size

theorem all_range (p : Nat → Bool) (n i : Nat) (ok : (List.range n).all p = true) (hi : i < n) :
    p i = true :=
  List.all_eq_true.mp ok _ (List.mem_range.mpr hi)

end TR14
