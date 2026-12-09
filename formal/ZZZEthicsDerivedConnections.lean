import ZEthicsIntegration
import W0FullPremiseRepair
import W28W32W35StrictClosure

set_option warningAsError true

namespace WaslFasl.EthicsDerivedConnections

namespace C47

def TransferValid {W : Type} (materials conclusion : W → Prop) : Prop :=
  ∀ w, materials w → conclusion w

def Counterexample {W : Type} (materials conclusion : W → Prop) : Prop :=
  ∃ w, materials w ∧ ¬ conclusion w

inductive TransferClass
  | identity
  | validExtension
  | invalidExtension
  deriving DecidableEq

def ClassifiesTransfer (same valid : Prop) : TransferClass → Prop
  | .identity => same
  | .validExtension => ¬ same ∧ valid
  | .invalidExtension => ¬ same ∧ ¬ valid

theorem transfer_class_exhaustive
    (same valid : Prop)
    (sameCut : same ∨ ¬ same)
    (validCut : valid ∨ ¬ valid) :
    ∃ c, ClassifiesTransfer same valid c := by
  cases sameCut with
  | inl hs =>
      exact ⟨.identity, hs⟩
  | inr hns =>
      cases validCut with
      | inl hv =>
          exact ⟨.validExtension, hns, hv⟩
      | inr hnv =>
          exact ⟨.invalidExtension, hns, hnv⟩

theorem valid_transfer_has_no_counterexample
    {W : Type} (materials conclusion : W → Prop)
    (h : TransferValid materials conclusion) :
    ¬ Counterexample materials conclusion := by
  rintro ⟨w, hm, hn⟩
  exact hn (h w hm)

theorem counterexample_refutes_transfer
    {W : Type} (materials conclusion : W → Prop)
    (h : Counterexample materials conclusion) :
    ¬ TransferValid materials conclusion := by
  intro valid
  obtain ⟨w, hm, hn⟩ := h
  exact hn (valid w hm)

theorem identity_transfer
    {W : Type} (claim : W → Prop) :
    TransferValid claim claim := by
  intro w h
  exact h

theorem strengthened_material_can_close_transfer
    {W : Type} (materials added conclusion : W → Prop)
    (h : ∀ w, materials w → added w → conclusion w) :
    TransferValid (fun w => materials w ∧ added w) conclusion := by
  intro w hm
  exact h w hm.1 hm.2

theorem added_material_must_exclude_counterexample
    {W : Type} (materials added conclusion : W → Prop)
    (valid : TransferValid (fun w => materials w ∧ added w) conclusion)
    {w : W} (hm : materials w) (hn : ¬ conclusion w) :
    ¬ added w := by
  intro ha
  exact hn (valid w ⟨hm, ha⟩)

end C47

namespace C48

def BareAppearanceEntailsNaturalExternality : Prop :=
  ∀ (appears naturalExternal : Bool → Prop),
    appears false → naturalExternal false

theorem bare_appearance_does_not_entail_natural_externality :
    ¬ BareAppearanceEntailsNaturalExternality := by
  intro h
  obtain ⟨appears, naturalExternal, ha, hne⟩ :=
    WaslFasl.W0FullPremiseRepair.bare_appearance_does_not_assert_natural_externality
  exact hne (h appears naturalExternal ha)

theorem true_appearance_external_reference_uses_prior_criterion
    {A : Type} (t : WaslFasl.W0FullPremiseRepair.TrueAppearanceJudgment A) :
    ∃ reference,
      t.prior reference t.judgment ∧
      ¬ t.prior t.judgment reference :=
  WaslFasl.W0FullPremiseRepair.true_appearance_judgment_indicates_probative_external t

theorem sensory_role_is_not_intellectual_appearance :
    WaslFasl.W32FullPremiseRepair.CognitiveRole.sensoryPreparation ≠
      WaslFasl.W32FullPremiseRepair.CognitiveRole.intellectualAppearance :=
  WaslFasl.W32FullPremiseRepair.sensory_role_is_not_intellectual_appearance

theorem sensory_role_is_not_intellectual_alert :
    WaslFasl.W32FullPremiseRepair.CognitiveRole.sensoryPreparation ≠
      WaslFasl.W32FullPremiseRepair.CognitiveRole.intellectualAlert :=
  WaslFasl.W32FullPremiseRepair.sensory_role_is_not_intellectual_alert

theorem sensory_occurrence_alone_does_not_entail_discrimination :
    ∃ (sensePresent discriminatedMeaning : Bool → Prop),
      sensePresent true ∧ ¬ discriminatedMeaning true :=
  WaslFasl.W28W32W35StrictClosure.W32.sensory_occurrence_alone_does_not_entail_intellectual_discrimination

theorem practical_use_does_not_entail_justification :
    ¬ WaslFasl.W35FullPremiseRepair.PracticalEntailsJustification :=
  WaslFasl.W35FullPremiseRepair.practical_use_does_not_entail_epistemic_justification

theorem practical_success_does_not_entail_truth :
    ¬ WaslFasl.W35FullPremiseRepair.SuccessEntailsTruth :=
  WaslFasl.W35FullPremiseRepair.practical_success_does_not_entail_theoretical_truth

inductive SensoryRouteClass
  | dependent
  | nondependent
  deriving DecidableEq

def ClassifiesSensoryRoute (fullyDetermined : Prop) : SensoryRouteClass → Prop
  | .dependent => fullyDetermined
  | .nondependent => ¬ fullyDetermined

theorem sensory_route_class_exhaustive
    (fullyDetermined : Prop)
    (cut : fullyDetermined ∨ ¬ fullyDetermined) :
    ∃ c, ClassifiesSensoryRoute fullyDetermined c := by
  cases cut with
  | inl h => exact ⟨.dependent, h⟩
  | inr h => exact ⟨.nondependent, h⟩

def DeterminedBy {W S A : Type} (sense : W → S) (added : W → A) : Prop :=
  ∀ x y, sense x = sense y → added x = added y

theorem dependent_processing_preserves_equal_input
    {W S P : Type} (sense : W → S) (process : S → P)
    {x y : W} (same : sense x = sense y) :
    process (sense x) = process (sense y) :=
  congrArg process same

theorem independent_material_refutes_determination
    {W S A : Type} (sense : W → S) (added : W → A)
    {x y : W} (sameSense : sense x = sense y)
    (differentAdded : added x ≠ added y) :
    ¬ DeterminedBy sense added := by
  intro h
  exact differentAdded (h x y sameSense)

end C48

namespace C49

inductive EvidenceRoute
  | direct
  | sensory
  | nonSensory
  | mixed
  deriving DecidableEq

def ClassifiesEvidenceRoute
    (mediated allSensory allNonSensory : Prop) : EvidenceRoute → Prop
  | .direct => ¬ mediated
  | .sensory => mediated ∧ allSensory
  | .nonSensory => mediated ∧ ¬ allSensory ∧ allNonSensory
  | .mixed => mediated ∧ ¬ allSensory ∧ ¬ allNonSensory

theorem evidence_route_exhaustive_from_cuts
    (mediated allSensory allNonSensory : Prop)
    (mediatedCut : mediated ∨ ¬ mediated)
    (sensoryCut : allSensory ∨ ¬ allSensory)
    (nonSensoryCut : allNonSensory ∨ ¬ allNonSensory) :
    ∃ r, ClassifiesEvidenceRoute mediated allSensory allNonSensory r := by
  cases mediatedCut with
  | inr hnm =>
      exact ⟨.direct, hnm⟩
  | inl hm =>
      cases sensoryCut with
      | inl hs =>
          exact ⟨.sensory, hm, hs⟩
      | inr hns =>
          cases nonSensoryCut with
          | inl hn =>
              exact ⟨.nonSensory, hm, hns, hn⟩
          | inr hnn =>
              exact ⟨.mixed, hm, hns, hnn⟩

theorem mind_concept_alone_does_not_force_plurality :
    ∃ (Mind : Type), Nonempty Mind ∧ ¬ ∃ a b : Mind, a ≠ b := by
  refine ⟨Unit, ⟨()⟩, ?_⟩
  rintro ⟨a, b, different⟩
  exact different (Subsingleton.elim a b)

end C49

namespace C50

def CompleteCriterion {Center Mark : Type} (key : Center → Mark) : Prop :=
  ∀ ⦃a b : Center⦄, key a = key b → a = b

def PureAtBy {Center Mark : Type}
    (key : Center → Mark) (canonical candidate : Center) : Prop :=
  key candidate = key canonical

theorem distinct_centers_require_key_difference
    {Center Mark : Type}
    {key : Center → Mark}
    (complete : CompleteCriterion key)
    {a b : Center} (different : a ≠ b) :
    key a ≠ key b := by
  intro same
  exact different (complete same)

theorem pure_centers_are_identical_by_complete_criterion
    {Center Mark : Type}
    {key : Center → Mark}
    (complete : CompleteCriterion key)
    {canonical a b : Center}
    (ha : PureAtBy key canonical a)
    (hb : PureAtBy key canonical b) :
    a = b := by
  apply complete
  exact ha.trans hb.symm

theorem no_second_pure_center_by_complete_criterion
    {Center Mark : Type}
    {key : Center → Mark}
    (complete : CompleteCriterion key)
    (canonical : Center) :
    ¬ ∃ b : Center, PureAtBy key canonical b ∧ b ≠ canonical := by
  rintro ⟨b, hb, different⟩
  exact different (complete hb)

theorem complete_criterion_scope_is_conditional
    {Center Mark : Type}
    (key : Center → Mark) :
    CompleteCriterion key →
      ∀ canonical : Center,
        ¬ ∃ b : Center, PureAtBy key canonical b ∧ b ≠ canonical :=
  fun complete canonical =>
    no_second_pure_center_by_complete_criterion complete canonical

theorem external_reality_compatible_with_conditional_singularity :
    ∃ (Center External : Type),
      Nonempty Center ∧ Nonempty External ∧
      (∃ key : Center → Unit,
        CompleteCriterion key ∧
        ∀ canonical : Center,
          ¬ ∃ b : Center, PureAtBy key canonical b ∧ b ≠ canonical) := by
  refine ⟨Unit, Bool, ⟨()⟩, ⟨true⟩, ?_⟩
  refine ⟨fun _ => (), ?_, ?_⟩
  · intro a b _
    exact Subsingleton.elim a b
  · intro canonical
    exact no_second_pure_center_by_complete_criterion
      (key := fun _ : Unit => ())
      (fun a b _ => Subsingleton.elim a b)
      canonical

structure CenterProfile (Judgment Criterion Actuality : Type) where
  judgment : Judgment
  criterion : Criterion
  actuality : Actuality

def CompleteProfile {Judgment Criterion Actuality : Type}
    (x : CenterProfile Judgment Criterion Actuality) :
    Judgment × Criterion × Actuality :=
  (x.judgment, x.criterion, x.actuality)

theorem complete_profile_is_injective
    {Judgment Criterion Actuality : Type} :
    CompleteCriterion
      (CompleteProfile :
        CenterProfile Judgment Criterion Actuality →
          Judgment × Criterion × Actuality) := by
  intro a b same
  have hj : a.judgment = b.judgment :=
    congrArg (fun x : Judgment × Criterion × Actuality => x.1) same
  have hc : a.criterion = b.criterion :=
    congrArg (fun x : Judgment × Criterion × Actuality => x.2.1) same
  have ha : a.actuality = b.actuality :=
    congrArg (fun x : Judgment × Criterion × Actuality => x.2.2) same
  cases a with
  | mk aj ac aa =>
      cases b with
      | mk bj bc ba =>
          cases hj
          cases hc
          cases ha
          rfl

def ConstitutiveDifferentiator
    {Judgment Criterion Actuality : Type}
    (a b : CenterProfile Judgment Criterion Actuality) : Prop :=
  CompleteProfile a ≠ CompleteProfile b

theorem distinct_centers_have_internal_differentiator
    {Judgment Criterion Actuality : Type}
    {a b : CenterProfile Judgment Criterion Actuality}
    (different : a ≠ b) :
    ConstitutiveDifferentiator a b :=
  distinct_centers_require_key_difference
    complete_profile_is_injective different

def PureAt
    {Judgment Criterion Actuality : Type}
    (canonical candidate : CenterProfile Judgment Criterion Actuality) : Prop :=
  PureAtBy CompleteProfile canonical candidate

theorem pure_centers_are_identical
    {Judgment Criterion Actuality : Type}
    {canonical a b : CenterProfile Judgment Criterion Actuality}
    (ha : PureAt canonical a)
    (hb : PureAt canonical b) :
    a = b :=
  pure_centers_are_identical_by_complete_criterion
    complete_profile_is_injective ha hb

theorem no_second_actual_pure_center
    {Judgment Criterion Actuality : Type}
    (canonical : CenterProfile Judgment Criterion Actuality) :
    ¬ ∃ b : CenterProfile Judgment Criterion Actuality,
      PureAt canonical b ∧ b ≠ canonical :=
  no_second_pure_center_by_complete_criterion
    complete_profile_is_injective canonical

theorem external_reality_compatible_with_one_pure_center
    {Judgment Criterion Actuality : Type}
    (canonical : CenterProfile Judgment Criterion Actuality) :
    ∃ (External : Bool → Prop),
      External true ∧ ¬ External false ∧
      ¬ ∃ b : CenterProfile Judgment Criterion Actuality,
        PureAt canonical b ∧ b ≠ canonical := by
  refine ⟨fun x => x = true, rfl, ?_,
    no_second_actual_pure_center canonical⟩
  intro h
  cases h

end C50

namespace C51

theorem empirical_practical_boundary :
    (¬ WaslFasl.W35FullPremiseRepair.PracticalEntailsJustification) ∧
    (¬ WaslFasl.W35FullPremiseRepair.SuccessEntailsTruth) :=
  WaslFasl.W35FullPremiseRepair.w35_full_title

theorem pure_psychological_subject_excluded_under_complete_criterion
    {Center Mark : Type}
    (key : Center → Mark)
    (complete : C50.CompleteCriterion key)
    (canonical : Center) :
    ¬ ∃ other : Center,
      C50.PureAtBy key canonical other ∧ other ≠ canonical :=
  C50.no_second_pure_center_by_complete_criterion complete canonical

theorem key_difference_is_not_purity
    {Center Mark : Type}
    (key : Center → Mark)
    {canonical other : Center}
    (different : key other ≠ key canonical) :
    ¬ C50.PureAtBy key canonical other := by
  intro pure
  exact different pure

theorem empirical_and_psychology_boundary
    {Center Mark : Type}
    (key : Center → Mark)
    (complete : C50.CompleteCriterion key)
    (canonical : Center) :
    (¬ WaslFasl.W35FullPremiseRepair.PracticalEntailsJustification) ∧
    (¬ WaslFasl.W35FullPremiseRepair.SuccessEntailsTruth) ∧
    (¬ ∃ other : Center,
      C50.PureAtBy key canonical other ∧ other ≠ canonical) := by
  exact ⟨empirical_practical_boundary.1,
    empirical_practical_boundary.2,
    pure_psychological_subject_excluded_under_complete_criterion
      key complete canonical⟩

theorem subject_boundary_compatible_with_external_reality :
    ∃ (Center External : Type),
      Nonempty Center ∧ Nonempty External ∧
      (∃ key : Center → Unit,
        C50.CompleteCriterion key ∧
        ∀ canonical : Center,
          ¬ ∃ other : Center,
            C50.PureAtBy key canonical other ∧ other ≠ canonical) :=
  C50.external_reality_compatible_with_conditional_singularity

end C51

namespace C52

inductive Formula (Ground : Type)
  | atom (value : Ground)
  | objectiveOught
  | conjunction (left right : Formula Ground)
  | implication (antecedent consequent : Formula Ground)

def Neutral {Ground : Type}
    (neutralAtom : Ground → Prop) : Formula Ground → Prop
  | .atom a => neutralAtom a
  | .objectiveOught => False
  | .conjunction a b => Neutral neutralAtom a ∧ Neutral neutralAtom b
  | .implication a b => Neutral neutralAtom a ∧ Neutral neutralAtom b

theorem objective_ought_not_neutral
    {Ground : Type} (neutralAtom : Ground → Prop) :
    ¬ Neutral neutralAtom (Formula.objectiveOught : Formula Ground) := by
  intro h
  exact h

theorem formula_neutrality_exhaustive
    {Ground : Type}
    (neutralAtom : Ground → Prop)
    (atomCut : ∀ a, neutralAtom a ∨ ¬ neutralAtom a)
    (f : Formula Ground) :
    Neutral neutralAtom f ∨ ¬ Neutral neutralAtom f := by
  induction f with
  | atom a =>
      exact atomCut a
  | objectiveOught =>
      exact Or.inr (objective_ought_not_neutral neutralAtom)
  | conjunction a b ihA ihB =>
      cases ihA with
      | inl ha =>
          cases ihB with
          | inl hb =>
              exact Or.inl ⟨ha, hb⟩
          | inr hnb =>
              exact Or.inr (fun h => hnb h.2)
      | inr hna =>
          exact Or.inr (fun h => hna h.1)
  | implication a b ihA ihB =>
      cases ihA with
      | inl ha =>
          cases ihB with
          | inl hb =>
              exact Or.inl ⟨ha, hb⟩
          | inr hnb =>
              exact Or.inr (fun h => hnb h.2)
      | inr hna =>
          exact Or.inr (fun h => hna h.1)

inductive Derivation {Ground : Type}
    (Premise : Formula Ground → Prop)
    (Step : Formula Ground → Formula Ground → Prop) :
    Formula Ground → Prop
  | premise {f : Formula Ground} :
      Premise f → Derivation Premise Step f
  | infer {a b : Formula Ground} :
      Derivation Premise Step a →
      Step a b →
      Derivation Premise Step b

def PremisesNeutral {Ground : Type}
    (neutralAtom : Ground → Prop)
    (Premise : Formula Ground → Prop) : Prop :=
  ∀ {f}, Premise f → Neutral neutralAtom f

def RulesNeutral {Ground : Type}
    (neutralAtom : Ground → Prop)
    (Step : Formula Ground → Formula Ground → Prop) : Prop :=
  ∀ {a b}, Step a b → Neutral neutralAtom a → Neutral neutralAtom b

def PremiseBreak {Ground : Type}
    (neutralAtom : Ground → Prop)
    (Premise : Formula Ground → Prop) : Prop :=
  ∃ f, Premise f ∧ ¬ Neutral neutralAtom f

def RuleBreak {Ground : Type}
    (neutralAtom : Ground → Prop)
    (Step : Formula Ground → Formula Ground → Prop) : Prop :=
  ∃ a b, Neutral neutralAtom a ∧ Step a b ∧ ¬ Neutral neutralAtom b

theorem derivation_preserves_neutrality
    {Ground : Type}
    {neutralAtom : Ground → Prop}
    {Premise : Formula Ground → Prop}
    {Step : Formula Ground → Formula Ground → Prop}
    (premisesNeutral : PremisesNeutral neutralAtom Premise)
    (rulesNeutral : RulesNeutral neutralAtom Step)
    {f : Formula Ground}
    (h : Derivation Premise Step f) :
    Neutral neutralAtom f := by
  induction h with
  | premise hp =>
      exact premisesNeutral hp
  | infer _ hstep ih =>
      exact rulesNeutral hstep ih

theorem no_objective_ought_from_neutral_system
    {Ground : Type}
    {neutralAtom : Ground → Prop}
    {Premise : Formula Ground → Prop}
    {Step : Formula Ground → Formula Ground → Prop}
    (premisesNeutral : PremisesNeutral neutralAtom Premise)
    (rulesNeutral : RulesNeutral neutralAtom Step) :
    ¬ Derivation Premise Step
      (Formula.objectiveOught : Formula Ground) := by
  intro h
  exact objective_ought_not_neutral neutralAtom
    (derivation_preserves_neutrality premisesNeutral rulesNeutral h)

theorem nonneutral_derivation_has_break
    {Ground : Type}
    (neutralAtom : Ground → Prop)
    (atomCut : ∀ a, neutralAtom a ∨ ¬ neutralAtom a)
    {Premise : Formula Ground → Prop}
    {Step : Formula Ground → Formula Ground → Prop}
    {f : Formula Ground}
    (h : Derivation Premise Step f)
    (nonneutral : ¬ Neutral neutralAtom f) :
    PremiseBreak neutralAtom Premise ∨ RuleBreak neutralAtom Step := by
  induction h with
  | premise hp =>
      exact Or.inl ⟨_, hp, nonneutral⟩
  | @infer a b hprev hstep ih =>
      cases formula_neutrality_exhaustive neutralAtom atomCut a with
      | inl ha =>
          exact Or.inr ⟨a, b, ha, hstep, nonneutral⟩
      | inr hna =>
          exact ih hna

theorem objective_ought_derivation_has_bridge
    {Ground : Type}
    (neutralAtom : Ground → Prop)
    (atomCut : ∀ a, neutralAtom a ∨ ¬ neutralAtom a)
    {Premise : Formula Ground → Prop}
    {Step : Formula Ground → Formula Ground → Prop}
    (h : Derivation Premise Step
      (Formula.objectiveOught : Formula Ground)) :
    PremiseBreak neutralAtom Premise ∨ RuleBreak neutralAtom Step :=
  nonneutral_derivation_has_break neutralAtom atomCut h
    (objective_ought_not_neutral neutralAtom)

theorem explicit_rule_break_is_not_neutral_preserving
    {Ground : Type}
    {neutralAtom : Ground → Prop}
    {Step : Formula Ground → Formula Ground → Prop}
    (bridge : RuleBreak neutralAtom Step) :
    ¬ RulesNeutral neutralAtom Step := by
  intro preserves
  obtain ⟨a, b, ha, hstep, hnb⟩ := bridge
  exact hnb (preserves hstep ha)

abbrev AllAtomsNeutral {Ground : Type} : Ground → Prop :=
  fun _ => True

inductive SystemProof {Ground : Type} : Formula Ground → Prop
  | premise {f : Formula Ground} :
      Neutral (AllAtomsNeutral : Ground → Prop) f → SystemProof f
  | conjunctionIntro {a b : Formula Ground} :
      SystemProof a → SystemProof b → SystemProof (.conjunction a b)
  | conjunctionLeft {a b : Formula Ground} :
      SystemProof (.conjunction a b) → SystemProof a
  | conjunctionRight {a b : Formula Ground} :
      SystemProof (.conjunction a b) → SystemProof b
  | modusPonens {a b : Formula Ground} :
      SystemProof (.implication a b) → SystemProof a → SystemProof b

theorem system_proof_preserves_norm_free
    {Ground : Type} {f : Formula Ground}
    (h : SystemProof f) :
    Neutral (AllAtomsNeutral : Ground → Prop) f := by
  induction h with
  | premise hNeutral =>
      exact hNeutral
  | conjunctionIntro _ _ ihA ihB =>
      exact ⟨ihA, ihB⟩
  | conjunctionLeft _ ih =>
      exact ih.1
  | conjunctionRight _ ih =>
      exact ih.2
  | modusPonens _ _ ihImp _ =>
      exact ihImp.2

theorem no_objective_ought_in_neutral_system
    {Ground : Type} :
    ¬ SystemProof (Formula.objectiveOught : Formula Ground) := by
  intro h
  exact objective_ought_not_neutral
    (AllAtomsNeutral : Ground → Prop)
    (system_proof_preserves_norm_free h)

end C52

namespace C53

def InstrumentalLE {Action Outcome : Type}
    (outcome : Action → Outcome)
    (atLeastAsGood : Outcome → Outcome → Prop)
    (x y : Action) : Prop :=
  atLeastAsGood (outcome x) (outcome y)

theorem instrumental_preference_transitive
    {Action Outcome : Type}
    (outcome : Action → Outcome)
    (atLeastAsGood : Outcome → Outcome → Prop)
    (transitive :
      ∀ {a b c : Outcome},
        atLeastAsGood a b →
        atLeastAsGood b c →
        atLeastAsGood a c)
    {x y z : Action}
    (xy : InstrumentalLE outcome atLeastAsGood x y)
    (yz : InstrumentalLE outcome atLeastAsGood y z) :
    InstrumentalLE outcome atLeastAsGood x z :=
  transitive xy yz

theorem instrumental_preference_reflexive
    {Action Outcome : Type}
    (outcome : Action → Outcome)
    (atLeastAsGood : Outcome → Outcome → Prop)
    (reflexive : ∀ a : Outcome, atLeastAsGood a a)
    (x : Action) :
    InstrumentalLE outcome atLeastAsGood x x :=
  reflexive (outcome x)

def OperationalUse
    (policy : Bool → Bool)
    (input : Bool) : Prop :=
  policy input = input

theorem operational_use_without_assent :
    ∃ (policy : Bool → Bool) (input : Bool) (assent : Prop),
      OperationalUse policy input ∧ ¬ assent :=
  ⟨id, false, False, rfl, fun h => h⟩

theorem operational_use_does_not_entail_assent :
    ¬ (∀ (policy : Bool → Bool) (input : Bool) (assent : Prop),
      OperationalUse policy input → assent) := by
  intro h
  exact h id false False rfl

theorem neutral_instrumental_derivation_cannot_yield_ought
    {Ground : Type}
    {neutralAtom : Ground → Prop}
    {Premise : C52.Formula Ground → Prop}
    {Step : C52.Formula Ground → C52.Formula Ground → Prop}
    (premisesNeutral : C52.PremisesNeutral neutralAtom Premise)
    (rulesNeutral : C52.RulesNeutral neutralAtom Step) :
    ¬ C52.Derivation Premise Step
      (C52.Formula.objectiveOught : C52.Formula Ground) :=
  C52.no_objective_ought_from_neutral_system
    premisesNeutral rulesNeutral

theorem instrumental_ought_requires_bridge
    {Ground : Type}
    (neutralAtom : Ground → Prop)
    (atomCut : ∀ a, neutralAtom a ∨ ¬ neutralAtom a)
    {Premise : C52.Formula Ground → Prop}
    {Step : C52.Formula Ground → C52.Formula Ground → Prop}
    (h : C52.Derivation Premise Step
      (C52.Formula.objectiveOught : C52.Formula Ground)) :
    C52.PremiseBreak neutralAtom Premise ∨
      C52.RuleBreak neutralAtom Step :=
  C52.objective_ought_derivation_has_bridge
    neutralAtom atomCut h

theorem instrumental_policy_does_not_entail_moral_duty :
    ¬ (∀ policy moralDuty : Prop, policy → moralDuty) := by
  intro h
  exact h True False True.intro

theorem instrumental_policy_does_not_create_moral_duty :
    ∃ (policy moralDuty : Prop), policy ∧ ¬ moralDuty :=
  ⟨True, False, True.intro, fun h => h⟩

end C53

namespace C54

structure PracticalFactors
    (Law Custom Others Self : Type) where
  law : Law
  custom : Custom
  others : Others
  self : Self

def PracticalLE
    {Law Custom Others Self Outcome : Type}
    (aggregate : PracticalFactors Law Custom Others Self → Outcome)
    (atLeastAsGood : Outcome → Outcome → Prop)
    (x y : PracticalFactors Law Custom Others Self) : Prop :=
  C53.InstrumentalLE aggregate atLeastAsGood x y

theorem practical_preference_transitive
    {Law Custom Others Self Outcome : Type}
    (aggregate : PracticalFactors Law Custom Others Self → Outcome)
    (atLeastAsGood : Outcome → Outcome → Prop)
    (transitive :
      ∀ {a b c : Outcome},
        atLeastAsGood a b →
        atLeastAsGood b c →
        atLeastAsGood a c)
    {x y z : PracticalFactors Law Custom Others Self}
    (xy : PracticalLE aggregate atLeastAsGood x y)
    (yz : PracticalLE aggregate atLeastAsGood y z) :
    PracticalLE aggregate atLeastAsGood x z :=
  C53.instrumental_preference_transitive
    aggregate atLeastAsGood transitive xy yz

theorem practical_preference_reflexive
    {Law Custom Others Self Outcome : Type}
    (aggregate : PracticalFactors Law Custom Others Self → Outcome)
    (atLeastAsGood : Outcome → Outcome → Prop)
    (reflexive : ∀ a : Outcome, atLeastAsGood a a)
    (x : PracticalFactors Law Custom Others Self) :
    PracticalLE aggregate atLeastAsGood x x :=
  C53.instrumental_preference_reflexive
    aggregate atLeastAsGood reflexive x

def FactorPremise
    {Law Custom Others Self Ground : Type}
    (encode :
      PracticalFactors Law Custom Others Self →
        C52.Formula Ground)
    (f : C52.Formula Ground) : Prop :=
  ∃ profile, f = encode profile

theorem factor_premises_neutral
    {Law Custom Others Self Ground : Type}
    {neutralAtom : Ground → Prop}
    {encode :
      PracticalFactors Law Custom Others Self →
        C52.Formula Ground}
    (encodeNeutral :
      ∀ profile, C52.Neutral neutralAtom (encode profile)) :
    C52.PremisesNeutral neutralAtom (FactorPremise encode) := by
  intro f hf
  obtain ⟨profile, rfl⟩ := hf
  exact encodeNeutral profile

theorem neutral_practical_factors_cannot_yield_objective_ought
    {Law Custom Others Self Ground : Type}
    {neutralAtom : Ground → Prop}
    {encode :
      PracticalFactors Law Custom Others Self →
        C52.Formula Ground}
    {Step : C52.Formula Ground → C52.Formula Ground → Prop}
    (encodeNeutral :
      ∀ profile, C52.Neutral neutralAtom (encode profile))
    (rulesNeutral : C52.RulesNeutral neutralAtom Step) :
    ¬ C52.Derivation (FactorPremise encode) Step
      (C52.Formula.objectiveOught : C52.Formula Ground) :=
  C52.no_objective_ought_from_neutral_system
    (factor_premises_neutral encodeNeutral)
    rulesNeutral

theorem objective_ought_from_neutral_factors_requires_rule_break
    {Law Custom Others Self Ground : Type}
    (neutralAtom : Ground → Prop)
    (atomCut : ∀ a, neutralAtom a ∨ ¬ neutralAtom a)
    {encode :
      PracticalFactors Law Custom Others Self →
        C52.Formula Ground}
    {Step : C52.Formula Ground → C52.Formula Ground → Prop}
    (encodeNeutral :
      ∀ profile, C52.Neutral neutralAtom (encode profile))
    (h : C52.Derivation (FactorPremise encode) Step
      (C52.Formula.objectiveOught : C52.Formula Ground)) :
    C52.RuleBreak neutralAtom Step := by
  have bridge :=
    C52.objective_ought_derivation_has_bridge
      neutralAtom atomCut h
  cases bridge with
  | inl premiseBreak =>
      obtain ⟨f, hf, hnon⟩ := premiseBreak
      obtain ⟨profile, rfl⟩ := hf
      exact False.elim (hnon (encodeNeutral profile))
  | inr ruleBreak =>
      exact ruleBreak

theorem decision_can_remain_operational_under_suspended_assent :
    ∃ (policy : Bool → Bool) (input : Bool) (assent : Prop),
      C53.OperationalUse policy input ∧ ¬ assent :=
  C53.operational_use_without_assent

end C54

#print axioms C47.transfer_class_exhaustive
#print axioms C47.valid_transfer_has_no_counterexample
#print axioms C47.counterexample_refutes_transfer
#print axioms C47.identity_transfer
#print axioms C47.strengthened_material_can_close_transfer
#print axioms C47.added_material_must_exclude_counterexample
#print axioms C48.bare_appearance_does_not_entail_natural_externality
#print axioms C48.true_appearance_external_reference_uses_prior_criterion
#print axioms C48.sensory_role_is_not_intellectual_appearance
#print axioms C48.sensory_role_is_not_intellectual_alert
#print axioms C48.sensory_occurrence_alone_does_not_entail_discrimination
#print axioms C48.practical_use_does_not_entail_justification
#print axioms C48.practical_success_does_not_entail_truth
#print axioms C48.sensory_route_class_exhaustive
#print axioms C48.dependent_processing_preserves_equal_input
#print axioms C48.independent_material_refutes_determination
#print axioms C49.evidence_route_exhaustive_from_cuts
#print axioms C49.mind_concept_alone_does_not_force_plurality

#print axioms C50.distinct_centers_require_key_difference
#print axioms C50.pure_centers_are_identical_by_complete_criterion
#print axioms C50.no_second_pure_center_by_complete_criterion
#print axioms C50.complete_criterion_scope_is_conditional
#print axioms C50.external_reality_compatible_with_conditional_singularity
#print axioms C50.complete_profile_is_injective
#print axioms C50.distinct_centers_have_internal_differentiator
#print axioms C50.pure_centers_are_identical
#print axioms C50.no_second_actual_pure_center
#print axioms C50.external_reality_compatible_with_one_pure_center

#print axioms C51.empirical_practical_boundary
#print axioms C51.pure_psychological_subject_excluded_under_complete_criterion
#print axioms C51.key_difference_is_not_purity
#print axioms C51.empirical_and_psychology_boundary
#print axioms C51.subject_boundary_compatible_with_external_reality

#print axioms C52.objective_ought_not_neutral
#print axioms C52.formula_neutrality_exhaustive
#print axioms C52.derivation_preserves_neutrality
#print axioms C52.no_objective_ought_from_neutral_system
#print axioms C52.nonneutral_derivation_has_break
#print axioms C52.objective_ought_derivation_has_bridge
#print axioms C52.explicit_rule_break_is_not_neutral_preserving
#print axioms C52.system_proof_preserves_norm_free
#print axioms C52.no_objective_ought_in_neutral_system

#print axioms C53.instrumental_preference_transitive
#print axioms C53.instrumental_preference_reflexive
#print axioms C53.operational_use_without_assent
#print axioms C53.operational_use_does_not_entail_assent
#print axioms C53.neutral_instrumental_derivation_cannot_yield_ought
#print axioms C53.instrumental_ought_requires_bridge
#print axioms C53.instrumental_policy_does_not_entail_moral_duty
#print axioms C53.instrumental_policy_does_not_create_moral_duty

#print axioms C54.practical_preference_transitive
#print axioms C54.practical_preference_reflexive
#print axioms C54.factor_premises_neutral
#print axioms C54.neutral_practical_factors_cannot_yield_objective_ought
#print axioms C54.objective_ought_from_neutral_factors_requires_rule_break
#print axioms C54.decision_can_remain_operational_under_suspended_assent

end WaslFasl.EthicsDerivedConnections
