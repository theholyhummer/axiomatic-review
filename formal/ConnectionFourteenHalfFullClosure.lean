import BookProofs

namespace WaslFasl.ConnectionFourteenHalfFullClosure

structure AccidentalPreference (Subject Condition : Type) where
  subject : Subject
  externalCondition : Condition

theorem accidental_preference_has_external_condition
    {Subject Condition : Type} (p : AccidentalPreference Subject Condition) :
    ∃ c : Condition, c = p.externalCondition :=
  ⟨p.externalCondition, rfl⟩

def RationalGround (premise conclusion : Prop) : Prop :=
  premise → conclusion

def ExistentialGround (source realized : Prop) : Prop :=
  source → realized

theorem rational_entailment_does_not_by_itself_supply_existential_realization :
    ∃ (premise conclusion realized : Prop),
      premise ∧ RationalGround premise conclusion ∧ conclusion ∧ ¬ realized := by
  refine ⟨True, True, False, True.intro, ?_, True.intro, ?_⟩
  · intro _
    exact True.intro
  · exact id

theorem accidental_preference_does_not_by_itself_supply_existential_realization :
    ∃ (accidental realized : Bool → Prop),
      accidental true ∧ ¬ realized true :=
  ⟨fun _ => True, fun _ => False, True.intro, id⟩

theorem appearance_and_rational_roles_are_separable :
    ∃ (appears entailed : Bool → Prop),
      appears true ∧ ¬ entailed true :=
  ⟨fun _ => True, fun _ => False, True.intro, id⟩

theorem existential_role_requires_its_own_relation
    {source realized : Prop} (ground : ExistentialGround source realized)
    (sourceActual : source) : realized :=
  ground sourceActual

#print axioms accidental_preference_has_external_condition
#print axioms rational_entailment_does_not_by_itself_supply_existential_realization
#print axioms accidental_preference_does_not_by_itself_supply_existential_realization
#print axioms appearance_and_rational_roles_are_separable
#print axioms existential_role_requires_its_own_relation

end WaslFasl.ConnectionFourteenHalfFullClosure
