import BookProofs
import ConnectionsElevenToFifteenAudit

namespace WaslFasl.RemainingLocalPositiveCores

namespace WMinusTwo

/-- Pure apriority in this connection means that the validity-condition is not
constituted by the actual exercise whose possibility it conditions. -/
def PureApriority {Role : Type} (dependsOn : Role → Role → Prop)
    (validity exercise : Role) : Prop :=
  ¬ dependsOn validity exercise

/-- Once objective validity is stipulated to depend constitutively on actual
exercise, pure apriority in the stated sense is lost.  No regress principle is
needed for this local conditional. -/
theorem exercise_dependence_excludes_pure_apriority
    {Role : Type} (dependsOn : Role → Role → Prop)
    (validity exercise : Role)
    (validityDependsOnExercise : dependsOn validity exercise) :
    ¬ PureApriority dependsOn validity exercise := by
  intro pure
  exact pure validityDependsOnExercise

end WMinusTwo

namespace W125

/-- Determinate readiness is readiness with a specific endpoint relation. -/
def DeterminateReadiness {Bearer Act : Type}
    (readyFor : Bearer → Act → Prop) (b : Bearer) : Prop :=
  ∃ a, readyFor b a

theorem determinate_readiness_has_a_specific_endpoint
    {Bearer Act : Type} {readyFor : Bearer → Act → Prop} {b : Bearer}
    (h : DeterminateReadiness readyFor b) :
    ∃ a, readyFor b a :=
  h

theorem no_specific_relation_means_no_determinate_readiness
    {Bearer Act : Type} {readyFor : Bearer → Act → Prop} {b : Bearer}
    (none : ∀ a, ¬ readyFor b a) :
    ¬ DeterminateReadiness readyFor b := by
  rintro ⟨a, ha⟩
  exact none a ha

/-- Endpoint determination is distinct from endpoint occurrence. -/
theorem endpoint_need_not_be_actualized :
    ∃ (designates : Bool → Bool → Prop) (actualized : Bool → Prop),
      designates true true ∧ ¬ actualized true :=
  WaslFasl.ConnectionsElevenToFifteenAudit.W13
    .endpoint_determination_can_hold_without_endpoint_occurrence

end W125

namespace W13

/-- A bearer retained under the very respect of receptivity retains the
capacity that constitutes that respect. -/
structure ReceptiveState (Bearer : Type) where
  bearer : Bearer
  capacity : Prop

theorem receptive_state_retains_its_capacity
    {Bearer : Type} (s : ReceptiveState Bearer) :
    s.capacity → s.capacity :=
  id

/-- A directed potency can remain present while its endpoint is not yet
actualized.  Thus persistence of the root capacity does not assert continuous
actual motion. -/
theorem directed_capacity_can_persist_without_actualized_act :
    ∃ (potency actualized : Bool → Prop),
      potency true ∧ ¬ actualized true :=
  WaslFasl.ConnectionsElevenToFifteenAudit.W13
    .directed_potency_does_not_entail_actualized_act

end W13

#print axioms WMinusTwo.exercise_dependence_excludes_pure_apriority
#print axioms W125.determinate_readiness_has_a_specific_endpoint
#print axioms W125.no_specific_relation_means_no_determinate_readiness
#print axioms W125.endpoint_need_not_be_actualized
#print axioms W13.receptive_state_retains_its_capacity
#print axioms W13.directed_capacity_can_persist_without_actualized_act

end WaslFasl.RemainingLocalPositiveCores
