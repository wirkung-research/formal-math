-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Minimum
import WirkungKS3DMinimum31.UniqBranch04

namespace Wirkung.KS3DMinimum31.Cube

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem ucs_witnesses : ucs.toList.all valid = true := by
  have h1 : cs.toList.all valid = true := witnesses
  have h2 : extraCovers.toList.all valid = true := extraWitnesses
  have hcat : ucs.toList = cs.toList ++ extraCovers.toList := by
    simp [ucs, Array.toList_append]
  rw [hcat, List.all_append, h1, h2]
  rfl

theorem eighteenDeletions (del : Nat → Bool)
    (h : ((List.range 49).filter del).length = 18) :
    (∃ i : Fin ucs.size, ∀ v ∈ ucs[i].missing, del v = true) ∨
    (∃ k : Fin 6, ∀ v < 49, del v = (ck31Del k).contains v) :=
  usound ut0 (List.range 49) [] 18 uok_ut0 del
    (by intro v hv; simp at hv)
    (by intro v hv _; exact Or.inl (List.mem_range.mpr hv))
    h

/-- Every 31-ray subset of the 49-ray height-2 integer cube `[-2, 2]^3 \ {0}` is
    either Kochen-Specker colourable or coincides with one of the 6 explicit
    `B_3`-copies of Conway-Kochen 31. -/
theorem thirtyOneClassification (del : Nat → Bool)
    (h : ((List.range 49).filter (fun x => !(del x))).length = 31) :
    (∃ paint : Nat → Bool, legal del paint) ∨
    (∃ k : Fin 6, ∀ v < 49, del v = (ck31Del k).contains v) := by
  have count := complementary (List.range 49) del
  rw [List.length_range] at count
  rcases eighteenDeletions del (by omega) with ⟨i, sub⟩ | horb
  · left
    refine ⟨ucs[i].paint.contains, ?_⟩
    intro c hc
    have ok := List.all_eq_true.mp ucs_witnesses ucs[i] (Array.getElem_mem_toList ..)
    have sat := List.all_eq_true.mp ok c (tableExact ▸ hc)
    rcases Bool.or_eq_true_iff.mp sat with gone | hit
    · obtain ⟨v, hv, hm⟩ := List.any_eq_true.mp gone
      exact Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨v, hv, sub v (containsMem hm)⟩))
    · exact Bool.or_eq_true_iff.mpr (.inr hit)
  · exact Or.inr horb

private theorem legal_congr {del₁ del₂ paint : Nat → Bool}
    (heq : ∀ v < 49, del₁ v = del₂ v) (h : legal del₁ paint) : legal del₂ paint := by
  intro c hc
  have h1 := h c hc
  have hmem : c ∈ table := tableExact ▸ hc
  have hlt : ∀ v ∈ c.1, v < 49 := by
    have hall : table.all (fun ctx => ctx.1.all (fun v => decide (v < 49))) = true := by decide
    intro v hv
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall c hmem) v hv)
  rcases Bool.or_eq_true_iff.mp h1 with gone | hit
  · obtain ⟨v, hv, hd⟩ := List.any_eq_true.mp gone
    exact Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨v, hv, (heq v (hlt v hv)) ▸ hd⟩))
  · exact Bool.or_eq_true_iff.mpr (.inr hit)

/-- Exact classification of all 31-ray Kochen-Specker sets inside `[-2, 2]^3 \ {0}`:
    a 31-ray subset is KS-uncolourable if and only if it equals one of the 6
    `B_3`-symmetric copies of Conway-Kochen 31. -/
theorem thirtyOneUncolourable_iff_ck31Orbit (del : Nat → Bool)
    (h : ((List.range 49).filter (fun x => !(del x))).length = 31) :
    (¬ ∃ paint : Nat → Bool, legal del paint) ↔
    (∃ k : Fin 6, ∀ v < 49, del v = (ck31Del k).contains v) := by
  constructor
  · intro huncol
    rcases thirtyOneClassification del h with hcol | horb
    · exact absurd hcol huncol
    · exact horb
  · rintro ⟨k, heq⟩ ⟨paint, hleg⟩
    exact ck31Orbit_uncolourable k paint (legal_congr heq hleg)

end Wirkung.KS3DMinimum31.Cube
