import BookProofs

namespace WaslFasl.W315FullPremiseRepair

/-- The three irreducible roles named by W31.5.
The types are deliberately separated because the manuscript distinguishes
their functions and respects: external correction mental formation and
prior generalizability. -/
structure ExternalUniversal (Source Act Norm Universal : Type) where
  universal : Universal
  source : Source
  act : Act
  norm : Norm

  externallyCorrected : Source → Universal → Prop
  mentallyFormed : Act → Universal → Prop
  generalizableBy : Norm → Universal → Prop

  sourceCorrects : externallyCorrected source universal
  actForms : mentallyFormed act universal
  normGeneralizes : generalizableBy norm universal

def HasExternalSource {Source Act Norm Universal : Type}
    (u : ExternalUniversal Source Act Norm Universal) : Prop :=
  ∃ s, u.externallyCorrected s u.universal

def HasMentalFormation {Source Act Norm Universal : Type}
    (u : ExternalUniversal Source Act Norm Universal) : Prop :=
  ∃ a, u.mentallyFormed a u.universal

def HasPriorGeneralizationNorm {Source Act Norm Universal : Type}
    (u : ExternalUniversal Source Act Norm Universal) : Prop :=
  ∃ n, u.generalizableBy n u.universal

theorem externally_abstracted_universal_has_external_source
    {Source Act Norm Universal : Type}
    (u : ExternalUniversal Source Act Norm Universal) :
    HasExternalSource u :=
  ⟨u.source, u.sourceCorrects⟩

theorem externally_abstracted_universal_has_mental_formation
    {Source Act Norm Universal : Type}
    (u : ExternalUniversal Source Act Norm Universal) :
    HasMentalFormation u :=
  ⟨u.act, u.actForms⟩

theorem externally_abstracted_universal_has_prior_generalization_norm
    {Source Act Norm Universal : Type}
    (u : ExternalUniversal Source Act Norm Universal) :
    HasPriorGeneralizationNorm u :=
  ⟨u.norm, u.normGeneralizes⟩

/-- The external source supplies correction but does not by itself manufacture
the mental universal.  This model witnesses the distinction of roles. -/
theorem external_source_role_does_not_collapse_into_mental_act :
    ∃ (Source Act Universal : Type)
      (corrects : Source → Universal → Prop)
      (forms : Act → Universal → Prop)
      (s : Source) (u : Universal),
      corrects s u ∧ ¬ (∃ a, forms a u) := by
  exact ⟨Unit, Empty, Unit, fun _ _ => True, fun _ _ => False,
    (), (), True.intro, by
      rintro ⟨a, _⟩
      exact nomatch a⟩

/-- Mental formation alone does not supply an external correction source. -/
theorem mental_act_role_does_not_collapse_into_external_source :
    ∃ (Source Act Universal : Type)
      (corrects : Source → Universal → Prop)
      (forms : Act → Universal → Prop)
      (a : Act) (u : Universal),
      forms a u ∧ ¬ (∃ s, corrects s u) := by
  exact ⟨Empty, Unit, Unit, fun _ _ => False, fun _ _ => True,
    (), (), True.intro, by
      rintro ⟨s, _⟩
      exact nomatch s⟩

/-- A prior generalization norm is a formal suitability condition and need not
be either the external source or the later cognitive act. -/
theorem generalization_norm_role_is_independent_of_source_and_act :
    ∃ (Source Act Norm Universal : Type)
      (corrects : Source → Universal → Prop)
      (forms : Act → Universal → Prop)
      (generalizes : Norm → Universal → Prop)
      (n : Norm) (u : Universal),
      generalizes n u ∧
      ¬ (∃ s, corrects s u) ∧
      ¬ (∃ a, forms a u) := by
  refine ⟨Empty, Empty, Unit, Unit,
    fun _ _ => False, fun _ _ => False, fun _ _ => True,
    (), (), True.intro, ?_, ?_⟩
  · rintro ⟨s, _⟩
    exact nomatch s
  · rintro ⟨a, _⟩
    exact nomatch a

/-- The three roles can be ordered by different dependency respects without
forming a cycle in one and the same relation. -/
inductive Role
  | externalSource | priorNorm | cognitiveAct | universal
  deriving DecidableEq

def RolePrior : Role → Role → Prop
  | .externalSource, .universal => True
  | .priorNorm, .cognitiveAct => True
  | .cognitiveAct, .universal => True
  | _, _ => False

theorem role_prior_irreflexive : ∀ r, ¬ RolePrior r r := by
  intro r
  cases r <;> intro h <;> exact h

theorem role_prior_has_no_two_cycle :
    ∀ a b, RolePrior a b → ¬ RolePrior b a := by
  intro a b hab hba
  cases a <;> cases b <;> contradiction

/-- W31.5 title: every externally abstracted universal in the stated sense
carries a local external source a cognitive formative act and a prior formal
generalization norm while those roles remain functionally distinct. -/
theorem w315_full_title
    {Source Act Norm Universal : Type}
    (u : ExternalUniversal Source Act Norm Universal) :
    HasExternalSource u ∧
    HasMentalFormation u ∧
    HasPriorGeneralizationNorm u := by
  exact ⟨externally_abstracted_universal_has_external_source u,
    externally_abstracted_universal_has_mental_formation u,
    externally_abstracted_universal_has_prior_generalization_norm u⟩

#print axioms externally_abstracted_universal_has_external_source
#print axioms externally_abstracted_universal_has_mental_formation
#print axioms externally_abstracted_universal_has_prior_generalization_norm
#print axioms external_source_role_does_not_collapse_into_mental_act
#print axioms mental_act_role_does_not_collapse_into_external_source
#print axioms generalization_norm_role_is_independent_of_source_and_act
#print axioms role_prior_irreflexive
#print axioms role_prior_has_no_two_cycle
#print axioms w315_full_title

end WaslFasl.W315FullPremiseRepair
