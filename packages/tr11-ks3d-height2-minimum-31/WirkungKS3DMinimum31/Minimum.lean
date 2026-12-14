-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Branch023
import WirkungKS3DMinimum31.Models000
import WirkungKS3DMinimum31.Models012
import WirkungKS3DMinimum31.Models024
import WirkungKS3DMinimum31.Models036
import WirkungKS3DMinimum31.Models048
import WirkungKS3DMinimum31.Models060
import WirkungKS3DMinimum31.Models072
import WirkungKS3DMinimum31.Models084
import WirkungKS3DMinimum31.Models096
import WirkungKS3DMinimum31.Models108
import WirkungKS3DMinimum31.Models120
import WirkungKS3DMinimum31.Models132
import WirkungKS3DMinimum31.Models144
import WirkungKS3DMinimum31.Models156
namespace Wirkung.KS3DMinimum31.Cube
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem nineteenDeletions (del : Nat → Bool) (h : 19 ≤ ((List.range 49).filter del).length) :
    ∃ i : Fin cs.size, ∀ v ∈ cs[i].missing, del v = true :=
  sound cs t0 (List.range 49) [] 19 ok0 del (by simp) h
theorem witnesses : cs.toList.all valid = true :=
  Bool.and_eq_true_iff.mpr ⟨good0,Bool.and_eq_true_iff.mpr ⟨good1,Bool.and_eq_true_iff.mpr ⟨good2,Bool.and_eq_true_iff.mpr ⟨good3,Bool.and_eq_true_iff.mpr ⟨good4,Bool.and_eq_true_iff.mpr ⟨good5,Bool.and_eq_true_iff.mpr ⟨good6,Bool.and_eq_true_iff.mpr ⟨good7,Bool.and_eq_true_iff.mpr ⟨good8,Bool.and_eq_true_iff.mpr ⟨good9,Bool.and_eq_true_iff.mpr ⟨good10,Bool.and_eq_true_iff.mpr ⟨good11,Bool.and_eq_true_iff.mpr ⟨good12,Bool.and_eq_true_iff.mpr ⟨good13,Bool.and_eq_true_iff.mpr ⟨good14,Bool.and_eq_true_iff.mpr ⟨good15,Bool.and_eq_true_iff.mpr ⟨good16,Bool.and_eq_true_iff.mpr ⟨good17,Bool.and_eq_true_iff.mpr ⟨good18,Bool.and_eq_true_iff.mpr ⟨good19,Bool.and_eq_true_iff.mpr ⟨good20,Bool.and_eq_true_iff.mpr ⟨good21,Bool.and_eq_true_iff.mpr ⟨good22,Bool.and_eq_true_iff.mpr ⟨good23,Bool.and_eq_true_iff.mpr ⟨good24,Bool.and_eq_true_iff.mpr ⟨good25,Bool.and_eq_true_iff.mpr ⟨good26,Bool.and_eq_true_iff.mpr ⟨good27,Bool.and_eq_true_iff.mpr ⟨good28,Bool.and_eq_true_iff.mpr ⟨good29,Bool.and_eq_true_iff.mpr ⟨good30,Bool.and_eq_true_iff.mpr ⟨good31,Bool.and_eq_true_iff.mpr ⟨good32,Bool.and_eq_true_iff.mpr ⟨good33,Bool.and_eq_true_iff.mpr ⟨good34,Bool.and_eq_true_iff.mpr ⟨good35,Bool.and_eq_true_iff.mpr ⟨good36,Bool.and_eq_true_iff.mpr ⟨good37,Bool.and_eq_true_iff.mpr ⟨good38,Bool.and_eq_true_iff.mpr ⟨good39,Bool.and_eq_true_iff.mpr ⟨good40,Bool.and_eq_true_iff.mpr ⟨good41,Bool.and_eq_true_iff.mpr ⟨good42,Bool.and_eq_true_iff.mpr ⟨good43,Bool.and_eq_true_iff.mpr ⟨good44,Bool.and_eq_true_iff.mpr ⟨good45,Bool.and_eq_true_iff.mpr ⟨good46,Bool.and_eq_true_iff.mpr ⟨good47,Bool.and_eq_true_iff.mpr ⟨good48,Bool.and_eq_true_iff.mpr ⟨good49,Bool.and_eq_true_iff.mpr ⟨good50,Bool.and_eq_true_iff.mpr ⟨good51,Bool.and_eq_true_iff.mpr ⟨good52,Bool.and_eq_true_iff.mpr ⟨good53,Bool.and_eq_true_iff.mpr ⟨good54,Bool.and_eq_true_iff.mpr ⟨good55,Bool.and_eq_true_iff.mpr ⟨good56,Bool.and_eq_true_iff.mpr ⟨good57,Bool.and_eq_true_iff.mpr ⟨good58,Bool.and_eq_true_iff.mpr ⟨good59,Bool.and_eq_true_iff.mpr ⟨good60,Bool.and_eq_true_iff.mpr ⟨good61,Bool.and_eq_true_iff.mpr ⟨good62,Bool.and_eq_true_iff.mpr ⟨good63,Bool.and_eq_true_iff.mpr ⟨good64,Bool.and_eq_true_iff.mpr ⟨good65,Bool.and_eq_true_iff.mpr ⟨good66,Bool.and_eq_true_iff.mpr ⟨good67,Bool.and_eq_true_iff.mpr ⟨good68,Bool.and_eq_true_iff.mpr ⟨good69,Bool.and_eq_true_iff.mpr ⟨good70,Bool.and_eq_true_iff.mpr ⟨good71,Bool.and_eq_true_iff.mpr ⟨good72,Bool.and_eq_true_iff.mpr ⟨good73,Bool.and_eq_true_iff.mpr ⟨good74,Bool.and_eq_true_iff.mpr ⟨good75,Bool.and_eq_true_iff.mpr ⟨good76,Bool.and_eq_true_iff.mpr ⟨good77,Bool.and_eq_true_iff.mpr ⟨good78,Bool.and_eq_true_iff.mpr ⟨good79,Bool.and_eq_true_iff.mpr ⟨good80,Bool.and_eq_true_iff.mpr ⟨good81,Bool.and_eq_true_iff.mpr ⟨good82,Bool.and_eq_true_iff.mpr ⟨good83,Bool.and_eq_true_iff.mpr ⟨good84,Bool.and_eq_true_iff.mpr ⟨good85,Bool.and_eq_true_iff.mpr ⟨good86,Bool.and_eq_true_iff.mpr ⟨good87,Bool.and_eq_true_iff.mpr ⟨good88,Bool.and_eq_true_iff.mpr ⟨good89,Bool.and_eq_true_iff.mpr ⟨good90,Bool.and_eq_true_iff.mpr ⟨good91,Bool.and_eq_true_iff.mpr ⟨good92,Bool.and_eq_true_iff.mpr ⟨good93,Bool.and_eq_true_iff.mpr ⟨good94,Bool.and_eq_true_iff.mpr ⟨good95,Bool.and_eq_true_iff.mpr ⟨good96,Bool.and_eq_true_iff.mpr ⟨good97,Bool.and_eq_true_iff.mpr ⟨good98,Bool.and_eq_true_iff.mpr ⟨good99,Bool.and_eq_true_iff.mpr ⟨good100,Bool.and_eq_true_iff.mpr ⟨good101,Bool.and_eq_true_iff.mpr ⟨good102,Bool.and_eq_true_iff.mpr ⟨good103,Bool.and_eq_true_iff.mpr ⟨good104,Bool.and_eq_true_iff.mpr ⟨good105,Bool.and_eq_true_iff.mpr ⟨good106,Bool.and_eq_true_iff.mpr ⟨good107,Bool.and_eq_true_iff.mpr ⟨good108,Bool.and_eq_true_iff.mpr ⟨good109,Bool.and_eq_true_iff.mpr ⟨good110,Bool.and_eq_true_iff.mpr ⟨good111,Bool.and_eq_true_iff.mpr ⟨good112,Bool.and_eq_true_iff.mpr ⟨good113,Bool.and_eq_true_iff.mpr ⟨good114,Bool.and_eq_true_iff.mpr ⟨good115,Bool.and_eq_true_iff.mpr ⟨good116,Bool.and_eq_true_iff.mpr ⟨good117,Bool.and_eq_true_iff.mpr ⟨good118,Bool.and_eq_true_iff.mpr ⟨good119,Bool.and_eq_true_iff.mpr ⟨good120,Bool.and_eq_true_iff.mpr ⟨good121,Bool.and_eq_true_iff.mpr ⟨good122,Bool.and_eq_true_iff.mpr ⟨good123,Bool.and_eq_true_iff.mpr ⟨good124,Bool.and_eq_true_iff.mpr ⟨good125,Bool.and_eq_true_iff.mpr ⟨good126,Bool.and_eq_true_iff.mpr ⟨good127,Bool.and_eq_true_iff.mpr ⟨good128,Bool.and_eq_true_iff.mpr ⟨good129,Bool.and_eq_true_iff.mpr ⟨good130,Bool.and_eq_true_iff.mpr ⟨good131,Bool.and_eq_true_iff.mpr ⟨good132,Bool.and_eq_true_iff.mpr ⟨good133,Bool.and_eq_true_iff.mpr ⟨good134,Bool.and_eq_true_iff.mpr ⟨good135,Bool.and_eq_true_iff.mpr ⟨good136,Bool.and_eq_true_iff.mpr ⟨good137,Bool.and_eq_true_iff.mpr ⟨good138,Bool.and_eq_true_iff.mpr ⟨good139,Bool.and_eq_true_iff.mpr ⟨good140,Bool.and_eq_true_iff.mpr ⟨good141,Bool.and_eq_true_iff.mpr ⟨good142,Bool.and_eq_true_iff.mpr ⟨good143,Bool.and_eq_true_iff.mpr ⟨good144,Bool.and_eq_true_iff.mpr ⟨good145,Bool.and_eq_true_iff.mpr ⟨good146,Bool.and_eq_true_iff.mpr ⟨good147,Bool.and_eq_true_iff.mpr ⟨good148,Bool.and_eq_true_iff.mpr ⟨good149,Bool.and_eq_true_iff.mpr ⟨good150,Bool.and_eq_true_iff.mpr ⟨good151,Bool.and_eq_true_iff.mpr ⟨good152,Bool.and_eq_true_iff.mpr ⟨good153,Bool.and_eq_true_iff.mpr ⟨good154,Bool.and_eq_true_iff.mpr ⟨good155,Bool.and_eq_true_iff.mpr ⟨good156,Bool.and_eq_true_iff.mpr ⟨good157,Bool.and_eq_true_iff.mpr ⟨good158,Bool.and_eq_true_iff.mpr ⟨good159,Bool.and_eq_true_iff.mpr ⟨good160,Bool.and_eq_true_iff.mpr ⟨good161,Bool.and_eq_true_iff.mpr ⟨good162,Bool.and_eq_true_iff.mpr ⟨good163,Bool.and_eq_true_iff.mpr ⟨good164,rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem complementary (xs : List Nat) (f : Nat → Bool) :
    (xs.filter f).length + (xs.filter (fun x => !(f x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : f x <;> simp [e] at * <;> omega
theorem anyThirtyColourable (del : Nat → Bool) (h : ((List.range 49).filter (fun x => !(del x))).length ≤ 30) :
    ∃ paint : Nat → Bool, legal del paint := by
  have count := complementary (List.range 49) del
  rw [List.length_range] at count
  obtain ⟨i,sub⟩ := nineteenDeletions del (by omega)
  refine ⟨cs[i].paint.contains,?_⟩
  intro c hc
  have ok := List.all_eq_true.mp witnesses cs[i] (Array.getElem_mem_toList ..)
  have sat := List.all_eq_true.mp ok c (tableExact ▸ hc)
  rcases Bool.or_eq_true_iff.mp sat with gone | hit
  · obtain ⟨v,hv,hm⟩ := List.any_eq_true.mp gone
    exact Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨v,hv,sub v (containsMem hm)⟩))
  · exact Bool.or_eq_true_iff.mpr (.inr hit)
end Wirkung.KS3DMinimum31.Cube

