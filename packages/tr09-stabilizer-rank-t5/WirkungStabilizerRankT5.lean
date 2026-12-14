/-
  Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
  Wirkung Technical Report #09 — Machine-Checked Classification of 4-Term |T⟩^⊗4
    Decompositions and Stabilizer-Rank Bounds 5 ≤ χ(|T⟩^⊗5) ≤ χ(|T⟩^⊗6) ≤ 6:
    Pure Lean 4.36.0 Core (`import Init` only, zero Mathlib, zero Classical.choice)
    over every commutative ring R containing Z[ζ_8] with {1, ζ_8} linearly independent
    over Z[i] (in particular C with ζ_8 = exp(iπ/4)).
-/
import WirkungStabilizerRankT5.Lift5

namespace Wirkung.StabilizerRankT5

export Peel (fourTermT4_mem_S4 stabilizerState4_in_orbRay orbRay_valid_all)
export Lift5 (
  IsStabilizerState5 IsStabilizerState6 E5 O5 E6 O6
  stab5_allSlices_in_S5_192
  stabilizerRankT5_ge_5 stabilizerRankT5_le_6
  stabilizerRankT6_ge_5 stabilizerRankT6_le_6
  cat6_e1_isStab cat6_e2_isStab cat6_e3_isStab
  cat6_f1_isStab cat6_f2_isStab cat6_f3_isStab
)

end Wirkung.StabilizerRankT5
