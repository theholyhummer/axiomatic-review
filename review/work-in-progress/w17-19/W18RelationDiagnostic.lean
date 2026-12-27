import Init
namespace W18Review
-- The condition extracted in W10 fourth proof 7 and t11*, not an ontological isomorphism.
def Particular (Capacity : Prop) (Directed : Prop) : Prop := Capacity ∧ Directed
theorem specified_requires_direction (C D : Prop) (h : Particular C D) : D := h.2
 theorem removal_of_direction (C D : Prop) (h : ¬ D) : ¬ Particular C D := fun k => h k.2
 theorem either_retained_general_or_lost (C D : Prop) (d : ¬ D) (h : C ∨ ¬ C) :
     (C ∧ ¬ Particular C D) ∨ (¬ C ∧ ¬ Particular C D) := by
   have n := removal_of_direction C D d
   exact h.elim (fun c => Or.inl ⟨c,n⟩) (fun c => Or.inr ⟨c,n⟩)
 theorem split_exclusive (C D : Prop) : ¬ ((C ∧ ¬ Particular C D) ∧ (¬ C ∧ ¬ Particular C D)) := by
   intro h; exact h.2.1 h.1.1
-- Particular potentiality and actual production from the same respect are incompatible.
def ParticularPotential (C D F : Prop) : Prop := C ∧ D ∧ ¬ F
theorem cannot_preserve_potential_at_actualization (C D F : Prop) (f : F) : ¬ ParticularPotential C D F := by
  intro h; exact h.2.2 f
 theorem manifestation_not_needed_for_specificity (C D F : Prop) (h : ParticularPotential C D F) : D ∧ ¬ F := h.2
-- Same underlying intrinsic state can be actual and direct a not-yet-realized manifestation.
theorem actual_intrinsic_and_unactualized_manifestation : ∃ I D F : Prop, I ∧ ParticularPotential I D F :=
  ⟨True,True,False,True.intro,True.intro,True.intro,fun h => h⟩
-- Negation of the actual effect is insufficient to entail capacity.
theorem absence_not_sufficiency : ∃ C F : Prop, ¬ F ∧ ¬ C := ⟨False,False,id,id⟩
-- Distinct direction assignments with the same actual intrinsic property.
theorem intrinsic_actuality_alone_not_target : ∃ I D : Bool → Prop,
    (∀ x, I x) ∧ D false ∧ ¬ D true := by
  exact ⟨fun _ => True,fun x => x = false,fun _ => True.intro,rfl,fun h => Bool.noConfusion h⟩
#print axioms specified_requires_direction
#print axioms removal_of_direction
#print axioms either_retained_general_or_lost
#print axioms split_exclusive
#print axioms cannot_preserve_potential_at_actualization
#print axioms manifestation_not_needed_for_specificity
#print axioms actual_intrinsic_and_unactualized_manifestation
#print axioms absence_not_sufficiency
#print axioms intrinsic_actuality_alone_not_target
end W18Review
