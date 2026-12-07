import ConnectionsFiveToTenClosure
import ConnectionsEightFiveToTwelveClosure

namespace WaslFasl.W6W85StrictReaudit

/-- An arbitrary truth predicate does not by itself produce a correction
ground.  The bridge from truth to a ground must therefore come from the
definition/material of truth, not from logical form alone. -/
theorem truth_predicate_alone_does_not_supply_a_ground :
    ∃ (truth : Bool → Prop) (supports : Unit → Bool → Prop),
      truth true ∧ ¬ (∃ g, supports g true) := by
  refine ⟨fun x => x = true, fun _ _ => False, rfl, ?_⟩
  rintro ⟨g, hg⟩
  exact hg

/-- The existing W6 positive wrapper is conditional on the very bridge whose
availability is at issue. -/
theorem w6_positive_wrapper_is_bridge_conditional
    {Item Ground : Type} (truth : Item → Prop) (supports : Ground → Item → Prop)
    (bridge : ∀ x, truth x → ∃ g, supports g x) :
    ∀ x, truth x → ∃ g, supports g x :=
  WaslFasl.ConnectionsFiveToTenClosure.W6.each_true_item_can_have_its_own_ground
    truth supports bridge

/-- One acceptance role can be borne by two numerically distinct bearers. -/
theorem one_acceptance_kind_does_not_force_one_numerical_bearer :
    ∃ accepts : Bool → Unit → Prop,
      accepts false () ∧ accepts true () ∧ false ≠ true :=
  WaslFasl.ConnectionsFiveToTenClosure.W85.same_capacity_kind_allows_two_bearers

/-- Existence of first-matter candidates alone does not entail numerical
uniqueness.  The positive W8.5 closure therefore depends essentially on its
classification and blocked-distinction fields. -/
theorem existence_of_first_matter_does_not_entail_unique_first :
    ∃ firstMatter : Bool → Prop,
      (∃ m, firstMatter m) ∧
      ¬ WaslFasl.ConnectionsEightFiveToTwelveClosure.W85.UniqueFirst firstMatter := by
  refine ⟨fun _ => True, ⟨false, True.intro⟩, ?_⟩
  rintro ⟨m, hm, unique⟩
  have hf : false = m := unique false True.intro
  have ht : true = m := unique true True.intro
  have bad : false = true := hf.trans ht.symm
  cases bad

#print axioms truth_predicate_alone_does_not_supply_a_ground
#print axioms w6_positive_wrapper_is_bridge_conditional
#print axioms one_acceptance_kind_does_not_force_one_numerical_bearer
#print axioms existence_of_first_matter_does_not_entail_unique_first

end WaslFasl.W6W85StrictReaudit
