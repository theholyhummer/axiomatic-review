import Q5StrictReaudit
import Q7StrictReaudit
import RemainingSevenUniversalIndependence
import RemainingConnectionIndependence

namespace WaslFasl.StrictGlobalIntegrity

/-- Current local grounding materials do not entail a terminal constitutive root. -/
theorem grounding_regress_blocker :
    ¬ (∀ (prior : Nat → Nat → Prop) (actual : Nat → Prop),
      (∀ a b c, prior a b → prior b c → prior a c) →
      (∀ a, ¬ prior a a) →
      actual 0 →
      (∀ x, actual x → ∃ y, prior y x ∧ actual y) →
      ∃ root, actual root ∧ ∀ y, ¬ prior y root) :=
  WaslFasl.Q5StrictReaudit.local_actual_dependence_does_not_entail_a_root

/-- Q7 terminal-bearer inference is blocked by the same actual strict regress model. -/
theorem terminal_bearer_blocker :
    ∃ (prior : Nat → Nat → Prop) (actual : Nat → Prop),
      (∀ a b c, prior a b → prior b c → prior a c) ∧
      (∀ a, ¬ prior a a) ∧
      actual 0 ∧
      (∀ x, actual x → ∃ y, prior y x ∧ actual y) ∧
      ¬ (∃ root, actual root ∧ ∀ y, ¬ prior y root) :=
  WaslFasl.Q7StrictReaudit.local_actual_support_still_allows_no_terminal_bearer

/-- Q7.4 report-independence alone leaves total-awareness constitution possible. -/
theorem total_awareness_blocker :
    ∃ (report totalAwareness criterion : Bool → Prop),
      report true ∧ report false ∧
      totalAwareness true ∧ ¬ totalAwareness false ∧
      criterion true ∧ ¬ criterion false ∧
      (∀ w, criterion w ↔ totalAwareness w) :=
  WaslFasl.Q7StrictReaudit.report_independence_still_allows_total_awareness_constitution

/-- The current W10 local appearance condition does not entail hyle as a
condition of existence for every realized item. -/
theorem w10_universal_hyle_blocker :
    ∃ (existsAt appears hyle : Bool → Prop),
      (∀ x, appears x → hyle x) ∧ existsAt false ∧ ¬ hyle false :=
  WaslFasl.RemainingConnectionIndependence
    .wasl10_appearance_condition_does_not_entail_hyle_as_existence_condition

/-- W14 can coexist with a distinct actual external ground. -/
theorem w14_distinct_ground_blocker :
    WaslFasl.RemainingSevenUniversalIndependence.DistinctExternalGround.Actual false ∧
    WaslFasl.RemainingSevenUniversalIndependence.DistinctExternalGround.Actual true ∧
    false ≠ true ∧
    WaslFasl.RemainingSevenUniversalIndependence.DistinctExternalGround.Ground false true :=
  WaslFasl.RemainingSevenUniversalIndependence.DistinctExternalGround.distinct_actual_ground_model

/-- W28 structural noncontradiction is compatible with an external source. -/
theorem w28_external_source_blocker :
    ∃ externalSource : Prop,
      externalSource ∧ ∀ p : Prop, ¬ (p ∧ ¬ p) :=
  WaslFasl.RemainingConnectionIndependence
    .wasl28_structural_noncontradiction_is_compatible_with_external_source

#print axioms grounding_regress_blocker
#print axioms terminal_bearer_blocker
#print axioms total_awareness_blocker
#print axioms w10_universal_hyle_blocker
#print axioms w14_distinct_ground_blocker
#print axioms w28_external_source_blocker

end WaslFasl.StrictGlobalIntegrity
