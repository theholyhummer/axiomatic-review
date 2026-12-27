-- Countermodels to highlighted inferential transitions, not a proof of the complete Ethics.
def DistinctCarrier (a b : Bool) : Prop := a ≠ b
def SharedDescription (_ : Bool) : Prop := True

theorem shared_property_no_identity :
    ∃ a b : Bool, SharedDescription a ∧ SharedDescription b ∧ DistinctCarrier a b :=
  ⟨false, true, trivial, trivial, by unfold DistinctCarrier; decide⟩

theorem empty_subject_no_existential_import :
    (∀ x : Empty, True) ∧ ¬ (∃ x : Empty, True) := by
  constructor
  · intro x; exact x.elim
  · intro h; exact h.elim (fun x _ => x.elim)

theorem no_external_producer_no_existence :
    ∃ E C : Prop, ¬ C ∧ ¬ E ∧ (C → E) :=
  ⟨False, False, id, id, id⟩

theorem separate_consistency_not_joint :
    (∃ x : Bool, x = true) ∧ (∃ x : Bool, x = false) ∧
      ¬ (∃ x : Bool, x = true ∧ x = false) := by
  refine ⟨⟨true, rfl⟩, ⟨false, rfl⟩, ?_⟩
  intro ⟨x, ht, hf⟩
  cases ht
  cases hf

theorem converse_causal_direction :
    ∃ C D : Prop, (C → D) ∧ D ∧ ¬ C :=
  ⟨False, True, fun h => h.elim, trivial, id⟩

def localLaw (f : Nat → Bool) := ∀ n, f (n+1) = f n

theorem infinite_local_law_underdetermines_assignment :
    ∃ f g : Nat → Bool, localLaw f ∧ localLaw g ∧ f 0 ≠ g 0 :=
  ⟨fun _ => false, fun _ => true, fun _ => rfl, fun _ => rfl, by decide⟩

inductive Side where
  | thought
  | extension
  deriving DecidableEq

def orderedState (s : Side) (n : Nat) := (s,n)
theorem corresponding_positions_not_identity :
    ∀ n, (orderedState Side.thought n).2 = (orderedState Side.extension n).2 ∧
      orderedState Side.thought n ≠ orderedState Side.extension n := by
  intro n
  refine ⟨rfl, ?_⟩
  intro h
  have q := congrArg Prod.fst h
  cases q

theorem same_carrier_not_same_mode :
    ∃ x y : Bool × Bool, x.1 = y.1 ∧ x ≠ y :=
  ⟨(true,false), (true,true), rfl, by decide⟩

theorem true_knowledge_implies_assurance_not_converse :
    ∃ T A : Prop, (T → A) ∧ A ∧ ¬ T :=
  ⟨False, True, fun h => h.elim, trivial, id⟩

theorem preserved_concept_different_existence_predications :
    ∃ x y : Bool × Bool, x.1 = y.1 ∧ x.2 = true ∧ y.2 = false :=
  ⟨(true,true),(true,false),rfl,rfl,rfl⟩

theorem active_without_directed_preservation :
    ∃ active harmful preserve : Prop, active ∧ ¬ harmful ∧ ¬ preserve :=
  ⟨True, False, False, trivial, id, id⟩

theorem shared_precondition_does_not_identify_aim :
    ∃ a b : Bool × Bool, a.1 = true ∧ b.1 = true ∧ a.2 ≠ b.2 :=
  ⟨(true,false),(true,true),rfl,rfl,by decide⟩

theorem ability_not_norm :
    ∃ ability norm : Prop, ability ∧ ¬ norm :=
  ⟨True, False, trivial, id⟩

theorem nonrival_good_not_actual_desire :
    ∃ availableA availableB desireAforB : Prop,
      availableA ∧ availableB ∧ ¬ desireAforB :=
  ⟨True, True, False, trivial, trivial, id⟩

theorem truth_not_practical_satisfaction :
    ∃ t s : Bool, t = true ∧ s = false :=
  ⟨true,false,rfl,rfl⟩

theorem eternal_description_not_personal_duration :
    ∃ x y : Bool × Bool, x.1 = y.1 ∧ x.2 = true ∧ y.2 = false :=
  ⟨(true,true),(true,false),rfl,rfl,rfl⟩

#print axioms shared_property_no_identity
#print axioms empty_subject_no_existential_import
#print axioms no_external_producer_no_existence
#print axioms separate_consistency_not_joint
#print axioms converse_causal_direction
#print axioms infinite_local_law_underdetermines_assignment
#print axioms corresponding_positions_not_identity
#print axioms same_carrier_not_same_mode
#print axioms true_knowledge_implies_assurance_not_converse
#print axioms preserved_concept_different_existence_predications
#print axioms active_without_directed_preservation
#print axioms shared_precondition_does_not_identify_aim
#print axioms ability_not_norm
#print axioms nonrival_good_not_actual_desire
#print axioms truth_not_practical_satisfaction
#print axioms eternal_description_not_personal_duration
