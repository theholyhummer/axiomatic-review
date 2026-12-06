import BookProofs

namespace WaslFasl.ConnectionMinusOneFullClosure

theorem one_fixed_condition_has_universal_scope
    {Domain Condition : Type}
    (fixed : Condition)
    (requires : Domain → Condition → Prop)
    (sameCondition : ∀ domain, requires domain fixed) :
    ∃ condition, ∀ domain, requires domain condition :=
  ⟨fixed, sameCondition⟩

inductive Domain
  | experience | awareness | speech

theorem one_fixed_bridge_conditions_experience_awareness_and_speech
    {Condition : Type}
    (fixed : Condition)
    (requires : Domain → Condition → Prop)
    (experience : requires .experience fixed)
    (awareness : requires .awareness fixed)
    (speech : requires .speech fixed) :
    ∃ condition,
      requires .experience condition ∧
      requires .awareness condition ∧
      requires .speech condition :=
  ⟨fixed, experience, awareness, speech⟩

theorem distributed_witness_countermodel_does_not_refute_fixed_witness
    {Domain Condition : Type}
    (fixed : Condition)
    (requires : Domain → Condition → Prop)
    (sameCondition : ∀ domain, requires domain fixed) :
    (∀ domain, ∃ condition, requires domain condition) ∧
    (∃ condition, ∀ domain, requires domain condition) := by
  constructor
  · intro domain
    exact ⟨fixed, sameCondition domain⟩
  · exact ⟨fixed, sameCondition⟩

#print axioms one_fixed_condition_has_universal_scope
#print axioms one_fixed_bridge_conditions_experience_awareness_and_speech
#print axioms distributed_witness_countermodel_does_not_refute_fixed_witness

end WaslFasl.ConnectionMinusOneFullClosure
