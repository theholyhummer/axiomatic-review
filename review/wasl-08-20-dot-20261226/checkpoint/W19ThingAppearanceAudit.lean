import Init
namespace W19ThingAppearanceAudit
-- Giving every specific act the title of a conceivable thing still need not
-- make the actual appearance profile factor through readiness alone.
theorem conceivable_act_does_not_supply_specific_actual_appearance :
  ∃ (ready conceivable appears : Bool → Prop),
    (∀ f, ready f → conceivable f) ∧ ready true ∧ ¬ appears true :=
  ⟨fun _ => True,fun _ => True,fun _ => False,fun _ _ => trivial,trivial,id⟩
-- A common concept can be thought without thereby distinguishing its instances.
theorem shared_concept_leaves_individual_identification_unsettled :
  ∃ (concept : Bool → Unit), concept false = concept true ∧ false ≠ true :=
  ⟨fun _ => (),rfl,by decide⟩
-- Actual appearances in every rank follow if, and in the sense in which,
-- their required connection is supplied. The antecedent is the open bridge.
theorem rankwise_appearance_from_actual_bridge (R : Type) (ready appears : R → Prop)
  (bridge : ∀ r, ready r → appears r) (persistent : ∀ r, ready r) : ∀ r, appears r :=
  fun r => bridge r (persistent r)
#print axioms conceivable_act_does_not_supply_specific_actual_appearance
#print axioms shared_concept_leaves_individual_identification_unsettled
#print axioms rankwise_appearance_from_actual_bridge
end W19ThingAppearanceAudit
