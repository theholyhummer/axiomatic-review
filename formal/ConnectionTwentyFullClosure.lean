import BookProofs

namespace WaslFasl.ConnectionTwentyFullClosure

structure AppearanceProfile (Bearer Act Condition : Type) where
  bearer : Bearer
  incoming : Act
  condition : Condition

def FactorsThroughProfile
    {Bearer Act Condition Agent Output : Type}
    (appearance : AppearanceProfile Bearer Act Condition → Agent → Output) : Prop :=
  ∃ base : AppearanceProfile Bearer Act Condition → Output,
    ∀ profile agent, appearance profile agent = base profile

theorem fixed_profile_is_agent_independent
    {Bearer Act Condition Agent Output : Type}
    {appearance : AppearanceProfile Bearer Act Condition → Agent → Output}
    (factors : FactorsThroughProfile appearance)
    (profile : AppearanceProfile Bearer Act Condition)
    (a b : Agent) :
    appearance profile a = appearance profile b := by
  obtain ⟨base, h⟩ := factors
  exact (h profile a).trans (h profile b).symm

theorem agent_effect_must_be_mediated_by_profile_change
    {Bearer Act Condition Agent Output : Type}
    {appearance : AppearanceProfile Bearer Act Condition → Agent → Output}
    (factors : FactorsThroughProfile appearance)
    {p q : AppearanceProfile Bearer Act Condition}
    {a b : Agent}
    (different : appearance p a ≠ appearance q b) :
    p ≠ q := by
  intro same
  subst q
  exact different (fixed_profile_is_agent_independent factors p a b)

theorem condition_role_does_not_identify_agent_role
    {Condition Agent : Type} (condition : Condition) (agent : Agent) :
    ∃ c : Condition, ∃ a : Agent, c = condition ∧ a = agent :=
  ⟨condition, agent, rfl, rfl⟩

#print axioms fixed_profile_is_agent_independent
#print axioms agent_effect_must_be_mediated_by_profile_change
#print axioms condition_role_does_not_identify_agent_role

end WaslFasl.ConnectionTwentyFullClosure
