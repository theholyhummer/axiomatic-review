import BookProofs

namespace WaslFasl.W35FullPremiseRepair

structure EmpiricalModel where
  practicallyUsable : Prop
  epistemicallyJustified : Prop
  practicallySuccessful : Prop
  theoreticallyTrue : Prop

def PracticalEntailsJustification : Prop :=
  ∀ m : EmpiricalModel,
    m.practicallyUsable → m.epistemicallyJustified

def SuccessEntailsTruth : Prop :=
  ∀ m : EmpiricalModel,
    m.practicallySuccessful → m.theoreticallyTrue

/-- A rule can be determinate and usable while acceptance of the associated
descriptive claim remains suspended. -/
theorem usable_model_with_suspended_justification :
    ∃ m : EmpiricalModel,
      m.practicallyUsable ∧ ¬ m.epistemicallyJustified := by
  exact ⟨⟨True, False, False, False⟩, True.intro, id⟩

theorem practical_use_does_not_entail_epistemic_justification :
    ¬ PracticalEntailsJustification := by
  intro entails
  obtain ⟨m, usable, unjustified⟩ :=
    usable_model_with_suspended_justification
  exact unjustified (entails m usable)

/-- Practical success can occur without the theoretical claim being true. -/
theorem successful_model_with_false_theory :
    ∃ m : EmpiricalModel,
      m.practicallySuccessful ∧ ¬ m.theoreticallyTrue := by
  exact ⟨⟨True, False, True, False⟩, True.intro, id⟩

theorem practical_success_does_not_entail_theoretical_truth :
    ¬ SuccessEntailsTruth := by
  intro entails
  obtain ⟨m, successful, falseTheory⟩ :=
    successful_model_with_false_theory
  exact falseTheory (entails m successful)

structure SharedRuleInterpretations where
  ruleUsable : Prop
  ruleSuccessful : Prop
  interpretationA : Prop
  interpretationB : Prop

/-- One and the same practical rule and success condition can be paired with
opposed theoretical reports.  Their common practical component therefore
cannot select the truth value by itself. -/
theorem one_successful_rule_allows_opposed_theoretical_reports :
    ∃ x : SharedRuleInterpretations,
      x.ruleUsable ∧ x.ruleSuccessful ∧
      x.interpretationA ∧ ¬ x.interpretationB := by
  exact ⟨⟨True, True, True, False⟩,
    True.intro, True.intro, True.intro, id⟩

/-- Absence of epistemic entitlement is not itself entitlement to the
negation. -/
theorem suspension_is_distinct_from_falsity :
    ∃ accepted claim : Prop,
      ¬ accepted ∧ ¬ claim ∧
      ¬ (¬ accepted → claim) := by
  exact ⟨False, False, id, id, fun h => h id⟩

/-- W35 title. -/
theorem w35_full_title :
    (¬ PracticalEntailsJustification) ∧
    (¬ SuccessEntailsTruth) := by
  exact ⟨practical_use_does_not_entail_epistemic_justification,
    practical_success_does_not_entail_theoretical_truth⟩

#print axioms usable_model_with_suspended_justification
#print axioms practical_use_does_not_entail_epistemic_justification
#print axioms successful_model_with_false_theory
#print axioms practical_success_does_not_entail_theoretical_truth
#print axioms one_successful_rule_allows_opposed_theoretical_reports
#print axioms suspension_is_distinct_from_falsity
#print axioms w35_full_title

end WaslFasl.W35FullPremiseRepair
