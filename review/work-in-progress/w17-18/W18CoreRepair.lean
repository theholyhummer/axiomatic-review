import Init
namespace W18CoreRepair
-- W10.t11* treats specificity as relation to a particular act.
theorem specificity_requires_relational_target (S E : Prop) (book : S → E) : ¬ (S ∧ ¬ E) := by
  intro h; exact h.2 (book h.1)
-- Earlier W10.20 proves no strict cycle in the same constitutive direction.
theorem realized_act_not_constitutive_of_its_own_capacity
    (Pred : Nat → Nat → Prop) (q f : Nat)
    (trans : ∀ a b c, Pred a b → Pred b c → Pred a c)
    (irrefl : ∀ a, ¬ Pred a a) (capacityPrior : Pred q f) : ¬ Pred f q := by
  intro actPrior; exact irrefl q (trans q f q capacityPrior actPrior)
theorem target_is_not_current_actual_act (S A : Prop) (s : S) (book : S → ¬ A) : ¬ A := book s
-- A recipient can have an intrinsic ground, yet the specifying role still requires its act-target.
theorem real_ground_compatible_relational_specificity : ∃ G E S : Prop, G ∧ E ∧ S ∧ (S → E) :=
  ⟨True,True,True,True.intro,True.intro,True.intro,fun _ => True.intro⟩
-- The denial of one disposition does not determine another.
theorem negative_disposition_does_not_determine_other : ∃ first other : Bool → Prop,
  ¬ first false ∧ ¬ first true ∧ other true ∧ ¬ other false := by
  exact ⟨fun _ => False,fun x => x=true,fun h=>h,fun h=>h,rfl,fun h=>Bool.noConfusion h⟩
#print axioms specificity_requires_relational_target
#print axioms realized_act_not_constitutive_of_its_own_capacity
#print axioms target_is_not_current_actual_act
#print axioms real_ground_compatible_relational_specificity
#print axioms negative_disposition_does_not_determine_other
end W18CoreRepair
