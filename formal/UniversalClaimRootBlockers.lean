import RemainingSevenUniversalIndependence

namespace WaslFasl.UniversalClaimRootBlockers

open RemainingSevenUniversalIndependence

theorem w0_appearance_does_not_entail_externality :
    ∃ x, AppearanceExternality.Appears x ∧ ¬ AppearanceExternality.External x :=
  AppearanceExternality.appearance_alone_does_not_force_externality

theorem w10_realization_does_not_entail_first_hyle :
    ∃ x, HyleUniversal.Realized x ∧ ¬ HyleUniversal.FirstHyle x :=
  HyleUniversal.realized_item_can_lack_hyle

theorem w14_distinct_actual_ground_remains_consistent :
    DistinctExternalGround.Actual false ∧
    DistinctExternalGround.Actual true ∧
    false ≠ true ∧
    DistinctExternalGround.Ground false true :=
  DistinctExternalGround.distinct_actual_ground_model

theorem w147_realized_necessary_referent_remains_consistent :
    ∃ entity : Bool,
      NecessaryReferent.Realized entity ∧
      NecessaryReferent.Necessary entity ∧
      ¬ NecessaryReferent.RouteSucceeds entity :=
  NecessaryReferent.a_realized_necessary_referent_is_consistent_with_failed_routes

theorem w11_existence_branch_requires_the_w10_bridge
    (h : ∀ x, HyleUniversal.Realized x → HyleUniversal.FirstHyle x) : False := by
  obtain ⟨x, hx, noHyle⟩ := w10_realization_does_not_entail_first_hyle
  exact noHyle (h x hx)

theorem w15_broad_motion_to_hyle_requires_the_w10_bridge :
    ¬ (∀ x, HyleUniversal.BroadMotion x → HyleUniversal.FirstHyle x) := by
  intro h
  obtain ⟨x, motion, noHyle, _⟩ := HyleUniversal.broad_motion_can_lack_hyle_and_special_motion
  exact noHyle (h x motion)

theorem w16_internal_hylomorphic_exclusion_does_not_exclude_external_ground :
    (∀ x, ¬ DistinctExternalGround.Form x) ∧
    (∀ x, ¬ DistinctExternalGround.Hyle x) ∧
    DistinctExternalGround.Ground false true :=
  DistinctExternalGround.external_ground_survives_exclusion_of_form_and_hyle

#print axioms w0_appearance_does_not_entail_externality
#print axioms w10_realization_does_not_entail_first_hyle
#print axioms w14_distinct_actual_ground_remains_consistent
#print axioms w147_realized_necessary_referent_remains_consistent
#print axioms w11_existence_branch_requires_the_w10_bridge
#print axioms w15_broad_motion_to_hyle_requires_the_w10_bridge
#print axioms w16_internal_hylomorphic_exclusion_does_not_exclude_external_ground

end WaslFasl.UniversalClaimRootBlockers
