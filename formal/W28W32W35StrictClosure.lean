import BookProofs
import ConnectionTwentyEightFullClosure

namespace WaslFasl.W28W32W35StrictClosure

namespace W28

def NonContradictionCondition (p : Prop) : Prop := ¬ (p ∧ ¬ p)

theorem noncontradiction_is_a_structural_condition_of_any_asserted_content
    (p : Prop) :
    NonContradictionCondition p := by
  rintro ⟨hp, hnp⟩
  exact hnp hp

theorem structural_status_does_not_require_denial_of_external_origin
    {valid principle origin : Prop}
    (structural :
      WaslFasl.ConnectionTwentyEightFullClosure.StructuralRequirement valid principle)
    (external :
      WaslFasl.ConnectionTwentyEightFullClosure.ExternalOrigin origin principle) :
    WaslFasl.ConnectionTwentyEightFullClosure.StructuralRequirement valid principle ∧
    WaslFasl.ConnectionTwentyEightFullClosure.ExternalOrigin origin principle :=
  WaslFasl.ConnectionTwentyEightFullClosure
    .structural_requirement_does_not_deny_external_origin structural external

end W28

namespace W32

/-- Sense is not a logical necessary condition of every intellectual
appearance: the two predicates can be separated without contradiction. -/
theorem intellectual_appearance_need_not_require_sense :
    ∃ (appearsToIntellect sensePresent : Bool → Prop),
      appearsToIntellect true ∧ ¬ sensePresent true := by
  refine ⟨fun x => x = true, fun _ => False, rfl, ?_⟩
  exact id

/-- A sensory occurrence does not by logical form alone entail intellectual
discrimination of a determinate meaning. -/
theorem sensory_occurrence_alone_does_not_entail_intellectual_discrimination :
    ∃ (sensePresent discriminatedMeaning : Bool → Prop),
      sensePresent true ∧ ¬ discriminatedMeaning true := by
  refine ⟨fun _ => True, fun _ => False, True.intro, ?_⟩
  exact id

end W32

namespace W35

/-- Practical success can be present while the associated theoretical claim is
false; hence use/success is not by itself a truth-maker. -/
theorem practical_success_does_not_entail_theoretical_truth :
    ∃ (practicallySuccessful theoreticallyTrue : Bool → Prop),
      practicallySuccessful true ∧ ¬ theoreticallyTrue true := by
  refine ⟨fun _ => True, fun _ => False, True.intro, ?_⟩
  exact id

/-- Two incompatible interpretations may share the same successful practical
rule, so success alone does not select a unique truth-bearing interpretation. -/
theorem one_successful_rule_can_leave_two_interpretations_underdetermined :
    ∃ (successful interpretationA interpretationB : Bool → Prop),
      successful true ∧ interpretationA true ∧ ¬ interpretationB true := by
  refine ⟨fun _ => True, fun x => x = true, fun _ => False,
    True.intro, rfl, ?_⟩
  exact id

end W35

#print axioms W28.noncontradiction_is_a_structural_condition_of_any_asserted_content
#print axioms W28.structural_status_does_not_require_denial_of_external_origin
#print axioms W32.intellectual_appearance_need_not_require_sense
#print axioms W32.sensory_occurrence_alone_does_not_entail_intellectual_discrimination
#print axioms W35.practical_success_does_not_entail_theoretical_truth
#print axioms W35.one_successful_rule_can_leave_two_interpretations_underdetermined

end WaslFasl.W28W32W35StrictClosure
