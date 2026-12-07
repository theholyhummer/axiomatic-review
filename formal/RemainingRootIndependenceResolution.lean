import Q5StrictReaudit
import Q7StrictReaudit
import RemainingSevenUniversalIndependence

namespace WaslFasl.RemainingRootIndependenceResolution

/-- The original universal Q5 regress conclusion is not entailed by local
actual dependence transitivity and irreflexivity. -/
theorem q5_original_regress_root_is_not_forced :
    ¬ (∀ (prior : Nat → Nat → Prop) (actual : Nat → Prop),
      (∀ a b c, prior a b → prior b c → prior a c) →
      (∀ a, ¬ prior a a) →
      actual 0 →
      (∀ x, actual x → ∃ y, prior y x ∧ actual y) →
      ∃ root, actual root ∧ ∀ y, ¬ prior y root) :=
  WaslFasl.Q5StrictReaudit.local_actual_dependence_does_not_entail_a_root

/-- Q7.5/Q7.6 local actual inherence can coexist with no terminal bearer. -/
theorem q75_q76_terminal_bearer_is_not_forced :
    ∃ (prior : Nat → Nat → Prop) (actual : Nat → Prop),
      (∀ a b c, prior a b → prior b c → prior a c) ∧
      (∀ a, ¬ prior a a) ∧
      actual 0 ∧
      (∀ x, actual x → ∃ y, prior y x ∧ actual y) ∧
      ¬ (∃ root, actual root ∧ ∀ y, ¬ prior y root) :=
  WaslFasl.Q7StrictReaudit.local_actual_support_still_allows_no_terminal_bearer

/-- W14's universal denial of a distinct actual existential ground is not
entailed by the current strict-order materials. -/
theorem w14_distinct_actual_ground_is_consistent :
    WaslFasl.RemainingSevenUniversalIndependence.DistinctExternalGround.Actual false ∧
    WaslFasl.RemainingSevenUniversalIndependence.DistinctExternalGround.Actual true ∧
    false ≠ true ∧
    WaslFasl.RemainingSevenUniversalIndependence.DistinctExternalGround.Ground false true :=
  WaslFasl.RemainingSevenUniversalIndependence.DistinctExternalGround.distinct_actual_ground_model

/-- W14.7's proof-route failures do not entail absence of a realized necessary
referent. -/
theorem w147_realized_necessary_referent_is_consistent :
    ∃ entity : Bool,
      WaslFasl.RemainingSevenUniversalIndependence.NecessaryReferent.Realized entity ∧
      WaslFasl.RemainingSevenUniversalIndependence.NecessaryReferent.Necessary entity ∧
      ¬ WaslFasl.RemainingSevenUniversalIndependence.NecessaryReferent.RouteSucceeds entity :=
  WaslFasl.RemainingSevenUniversalIndependence.NecessaryReferent.a_realized_necessary_referent_is_consistent_with_failed_routes

/-- W16's elimination of internal form and hyle does not entail elimination of
a distinct external existential ground. -/
theorem w16_external_ground_survives_internal_exhaustion :
    (∀ x, ¬ WaslFasl.RemainingSevenUniversalIndependence.DistinctExternalGround.Form x) ∧
    (∀ x, ¬ WaslFasl.RemainingSevenUniversalIndependence.DistinctExternalGround.Hyle x) ∧
    WaslFasl.RemainingSevenUniversalIndependence.DistinctExternalGround.Ground false true :=
  WaslFasl.RemainingSevenUniversalIndependence.DistinctExternalGround.external_ground_survives_exclusion_of_form_and_hyle

#print axioms q5_original_regress_root_is_not_forced
#print axioms q75_q76_terminal_bearer_is_not_forced
#print axioms w14_distinct_actual_ground_is_consistent
#print axioms w147_realized_necessary_referent_is_consistent
#print axioms w16_external_ground_survives_internal_exhaustion

end WaslFasl.RemainingRootIndependenceResolution
