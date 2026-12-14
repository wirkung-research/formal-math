/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import TR14.Rec_q2_n24_k7_d6
import TR14.Rec_ea_q2_n12_k5_c1_d4
import TR14.Rec_ea_q2_n16_k3_c2_d6
namespace TR14.Propagated
open TR14

/-- Propagated Binary QECC [[25, 7, 6]]_2 via ancilla extension of [[24, 7, 6]]_2. -/
theorem prop_q2_n25_k7_d6 :
    ∀ e, GF2.validSites 25 e → GF2.siteNodup e →
      GF2.normal (GF2.extH Rec_q2_n24_k7_d6.H 17 24) 18 e → e ≠ [] → e.length < 6 →
      ∀ a ∈ e, a.site = 24 ∧ a.value = (false, true) :=
  GF2.ext_preserves_lower Rec_q2_n24_k7_d6.H 17 24 6 Rec_q2_n24_k7_d6.lower_bound

/-- Propagated Binary EAQECC [[23, 7, 6; 1]]_2 via length-reduction of [[24, 7, 6]]_2. -/
theorem prop_ea_q2_n23_k7_c1_d6 :
    ∀ e, GF2.validSites 23 e → GF2.siteNodup e →
      GF2.normal (GF2.redH Rec_q2_n24_k7_d6.H 23) 17 e → e ≠ [] → e.length < 6 → False :=
  GF2.ea_red_preserves_lower Rec_q2_n24_k7_d6.H 17 23 6 Rec_q2_n24_k7_d6.lower_bound

/-- Propagated Binary EAQECC [[22, 7, 6; 2]]_2 via 2x length-reduction of [[24, 7, 6]]_2. -/
theorem prop_ea_q2_n22_k7_c2_d6 :
    ∀ e, GF2.validSites 22 e → GF2.siteNodup e →
      GF2.normal (GF2.redH (GF2.redH Rec_q2_n24_k7_d6.H 23) 22) 17 e → e ≠ [] → e.length < 6 → False :=
  GF2.ea_red_preserves_lower (GF2.redH Rec_q2_n24_k7_d6.H 23) 17 22 6 prop_ea_q2_n23_k7_c1_d6

/-- Propagated Binary EAQECC [[11, 5, 4; 2]]_2 via length-reduction of [[12, 5, 4; 1]]_2. -/
theorem prop_ea_q2_n11_k5_c2_d4 :
    ∀ e, GF2.validSites 11 e → GF2.siteNodup e →
      GF2.normal (GF2.redH Rec_ea_q2_n12_k5_c1_d4.H 11) 8 e → e ≠ [] → e.length < 4 → False :=
  GF2.ea_red_preserves_lower Rec_ea_q2_n12_k5_c1_d4.H 8 11 4 Rec_ea_q2_n12_k5_c1_d4.lower_bound

/-- Propagated Binary EAQECC [[10, 5, 4; 3]]_2 via 2x length-reduction of [[12, 5, 4; 1]]_2. -/
theorem prop_ea_q2_n10_k5_c3_d4 :
    ∀ e, GF2.validSites 10 e → GF2.siteNodup e →
      GF2.normal (GF2.redH (GF2.redH Rec_ea_q2_n12_k5_c1_d4.H 11) 10) 8 e → e ≠ [] → e.length < 4 → False :=
  GF2.ea_red_preserves_lower (GF2.redH Rec_ea_q2_n12_k5_c1_d4.H 11) 8 10 4 prop_ea_q2_n11_k5_c2_d4

/-- Propagated Binary EAQECC [[17, 3, 6; 2]]_2 via ancilla extension of [[16, 3, 6; 2]]_2. -/
theorem prop_ea_q2_n17_k3_c2_d6 :
    ∀ e, GF2.validSites 17 e → GF2.siteNodup e →
      GF2.normal (GF2.extH Rec_ea_q2_n16_k3_c2_d6.H 15 16) 16 e → e ≠ [] → e.length < 6 →
      ∀ a ∈ e, a.site = 16 ∧ a.value = (false, true) :=
  GF2.ext_preserves_lower Rec_ea_q2_n16_k3_c2_d6.H 15 16 6 Rec_ea_q2_n16_k3_c2_d6.lower_bound

end TR14.Propagated
