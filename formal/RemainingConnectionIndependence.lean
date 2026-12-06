import BookProofs

set_option warningAsError true

namespace WaslFasl.RemainingConnectionIndependence

/-- The later W11/W12 thesis that hyle is required for an appearance does not
entail the unrestricted W10 thesis that hyle is required for existence. -/
theorem wasl10_appearance_condition_does_not_entail_hyle_as_existence_condition :
    ∃ (existsAt appears hyle : Bool → Prop),
      (∀ x, appears x → hyle x) ∧ existsAt false ∧ ¬ hyle false := by
  refine ⟨fun _ => True, fun x => x = true, fun x => x = true, ?_,
    True.intro, ?_⟩
  · intro x shown
    exact shown
  · intro impossible
    cases impossible

/-- A structural law excluding a proposition together with its negation is
compatible with the independent proposition that the law has an external
source.  Therefore the structural result of W28 cannot by itself establish
the further no-external-source thesis. -/
theorem wasl28_structural_noncontradiction_is_compatible_with_external_source :
    ∃ externalSource : Prop,
      externalSource ∧ ∀ p : Prop, ¬ (p ∧ ¬ p) := by
  refine ⟨True, True.intro, ?_⟩
  intro p both
  exact both.2 both.1

/-- Establishing one fixed bearer does not establish that it is the unique
fixed bearer.  This isolates the missing exhaustiveness bridge in W23. -/
theorem wasl23_fixed_hyle_does_not_entail_unique_fixed_subject :
    ∃ fixed : Bool → Prop,
      fixed false ∧ fixed true ∧ ¬ (∀ x, fixed x → x = false) := by
  refine ⟨fun _ => True, True.intro, True.intro, ?_⟩
  intro unique
  exact Bool.noConfusion (unique true True.intro)

#print axioms wasl10_appearance_condition_does_not_entail_hyle_as_existence_condition
#print axioms wasl28_structural_noncontradiction_is_compatible_with_external_source
#print axioms wasl23_fixed_hyle_does_not_entail_unique_fixed_subject

end WaslFasl.RemainingConnectionIndependence
