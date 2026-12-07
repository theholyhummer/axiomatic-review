import BookProofs
import ConnectionTwentyFullClosure
import ConnectionsSeventeenToNineteenFullClosure

namespace WaslFasl.W18W20StrictReaudit

/-- A broad-motion predicate and an existence predicate can diverge unless an
independent bridge identifies their occurrences.  Abbreviating the two types
is therefore not itself a proof of the manuscript identity claim. -/
theorem broad_motion_does_not_logically_entail_same_existence_occurrence :
    ∃ (broadMotion existsAt : Bool → Prop),
      broadMotion true ∧ ¬ existsAt true := by
  refine ⟨fun x => x = true, fun _ => False, rfl, ?_⟩
  exact id

/-- The existing W18 equality is definitional after BroadMotionOccurrence is
abbreviated to ActualityOccurrence. -/
theorem existing_w18_identity_is_definitional {Existence : Type} (e : Existence) :
    (WaslFasl.ConnectionsSeventeenToNineteenFullClosure.ActualityOccurrence.mk e).existence = e :=
  rfl

/-- At one fixed appearance profile an arbitrary appearance map can still vary
with the agent.  Hence the factorization field in the existing positive W20
wrapper is a substantive bridge, not a logical consequence of the profile
datatype alone. -/
theorem fixed_profile_can_still_vary_with_agent :
    ∃ appearance : Unit → Bool → Bool,
      appearance () false ≠ appearance () true := by
  refine ⟨fun _ a => a, ?_⟩
  decide

/-- The existing positive theorem is explicitly conditional on factorization
through the profile. -/
theorem w20_positive_wrapper_is_factorization_conditional
    {Bearer Act Condition Agent Output : Type}
    {appearance :
      WaslFasl.ConnectionTwentyFullClosure.AppearanceProfile Bearer Act Condition →
      Agent → Output}
    (factors : WaslFasl.ConnectionTwentyFullClosure.FactorsThroughProfile appearance)
    (profile : WaslFasl.ConnectionTwentyFullClosure.AppearanceProfile Bearer Act Condition)
    (a b : Agent) :
    appearance profile a = appearance profile b :=
  WaslFasl.ConnectionTwentyFullClosure.fixed_profile_is_agent_independent
    factors profile a b

#print axioms broad_motion_does_not_logically_entail_same_existence_occurrence
#print axioms existing_w18_identity_is_definitional
#print axioms fixed_profile_can_still_vary_with_agent
#print axioms w20_positive_wrapper_is_factorization_conditional

end WaslFasl.W18W20StrictReaudit
