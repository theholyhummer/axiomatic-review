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

/-- The route taxonomy by itself does not exclude a distinct object of
direct presentation.  A substantive bridge is still required to identify
what direct presentation can contain. -/
def DirectPresentation {Center : Type} (_subject _object : Center) : Prop := True

theorem route_taxonomy_alone_allows_direct_presentation_of_a_distinct_center :
    ∃ subject other : Bool,
      DirectPresentation subject other ∧ subject ≠ other := by
  exact ⟨false, true, True.intro, by decide⟩

/-- A mixed route can succeed once an independently justified premise already
supplies the other-center claim.  Therefore classification as mixed is not
itself a refutation of every mixed argument. -/
theorem independently_supplied_other_center_can_make_a_mixed_route_succeed :
    ∃ (canonical other : Bool), canonical ≠ other := by
  exact ⟨false, true, by decide⟩

/-- Mere direct presentation has no numerical-distinctness content by its
logical form.  A one-center model satisfies a direct-presentation relation, so
direct presence alone cannot establish a second center. -/
theorem direct_presentation_alone_does_not_entail_numerical_otherness :
    ¬ (∀ (Center : Type) (direct : Center → Center → Prop)
      (subject object : Center), direct subject object → subject ≠ object) := by
  intro entails
  have different : (():Unit) ≠ () :=
    entails Unit (fun _ _ => True) () () True.intro
  exact different rfl

/-- Bare sensory material likewise has no cardinality consequence for the
center type.  This closes only the purely sensory branch; adding independent
non-sensory material changes the premise set and must be audited separately. -/
theorem sensory_material_alone_does_not_entail_another_center :
    ¬ (∀ (Center Sensory : Type) (canonical : Center),
      Nonempty Sensory → ∃ other : Center, other ≠ canonical) := by
  intro entails
  obtain ⟨other, different⟩ := entails Unit Unit () ⟨()⟩
  exact different (Subsingleton.elim other ())

end C49

namespace C50

/-- Diagnostic for the current prior basis: the source partition still admits
two numerical centers through an individual constitutive differentiator.
These declarations isolate the missing premise.  They do not count any local
bridge or conditional theorem as a proof of the unconditional C50 claim. -/

inductive DifferenceKind
  | constitutive
  | external
  | primitive

def BareCenter (_ : Bool) : Prop := True

theorem shared_center_kind_allows_two_numerical_bearers :
    ∃ a b : Bool, BareCenter a ∧ BareCenter b ∧ a ≠ b := by
  exact ⟨false, true, True.intro, True.intro, by decide⟩

def SampleDifferentiates :
    DifferenceKind → Bool → Bool → Prop
  | .constitutive, a, b => a ≠ b
  | .external, _, _ => False
  | .primitive, _, _ => False

theorem source_partition_allows_individual_constitutive_difference :
    (∀ {a b : Bool}, a ≠ b →
      ∃ k, SampleDifferentiates k a b) ∧
    (∃ a b : Bool,
      a ≠ b ∧ SampleDifferentiates .constitutive a b) := by
  constructor
  · intro a b different
    exact ⟨.constitutive, different⟩
  · refine ⟨false, true, by decide, ?_⟩
    change false ≠ true
    decide

theorem no_constitutive_source_is_not_forced :
    ¬ (∀ {a b : Bool},
      ¬ SampleDifferentiates .constitutive a b) := by
  intro h
  have source : SampleDifferentiates .constitutive false true := by
    change false ≠ true
    decide
  exact h source

structure SourceTheory (Center : Type) where
  differentiates : DifferenceKind → Center → Center → Prop
  equality_cut :
    ∀ a b : Center, a = b ∨ a ≠ b
  distinct_has_source :
    ∀ {a b : Center}, a ≠ b → ∃ k, differentiates k a b
  no_external_source :
    ∀ {a b : Center}, ¬ differentiates .external a b
  no_primitive_source :
    ∀ {a b : Center}, ¬ differentiates .primitive a b

def ConstitutiveEliminated
    {Center : Type} (theory : SourceTheory Center) : Prop :=
  ∀ {a b : Center}, ¬ theory.differentiates .constitutive a b

theorem distinct_centers_force_constitutive_source_after_other_eliminations
    {Center : Type}
    (theory : SourceTheory Center)
    {a b : Center}
    (different : a ≠ b) :
    theory.differentiates .constitutive a b := by
  obtain ⟨kind, source⟩ := theory.distinct_has_source different
  cases kind with
  | constitutive =>
      exact source
  | external =>
      exact False.elim (theory.no_external_source source)
  | primitive =>
      exact False.elim (theory.no_primitive_source source)

def SampleSourceTheory : SourceTheory Bool := {
  differentiates := SampleDifferentiates
  equality_cut := by
    intro a b
    cases a <;> cases b
    · exact Or.inl rfl
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inl rfl
  distinct_has_source := by
    intro a b different
    exact ⟨.constitutive, different⟩
  no_external_source := by
    intro a b source
    exact source
  no_primitive_source := by
    intro a b source
    exact source
}

/-- The former C50 witness is identity-loaded: its alleged constitutive
differentiator has exactly the same extension as bare numerical difference.
This is a diagnostic statement and is not used as a new premise for C50. -/
def IdentityLoadedConstitutive
    {Center : Type} (theory : SourceTheory Center) : Prop :=
  ∀ a b : Center,
    theory.differentiates .constitutive a b ↔ a ≠ b

theorem sample_constitutive_source_is_identity_loaded :
    IdentityLoadedConstitutive SampleSourceTheory := by
  intro a b
  rfl

def NonIdentityLoadedConstitutive
    {Center : Type} (theory : SourceTheory Center) : Prop :=
  ¬ IdentityLoadedConstitutive theory

theorem sample_source_theory_fails_nonidentity_loaded_source :
    ¬ NonIdentityLoadedConstitutive SampleSourceTheory := by
  intro h
  exact h sample_constitutive_source_is_identity_loaded

/-- A separate positive ground type repairs the representational defect of the
old witness.  The ground is data in the model and is not the proposition
a ≠ b itself. -/
inductive IndividualConstitutiveGround
  | left
  | right

def IndividualGroundMarks :
    IndividualConstitutiveGround → Bool → Prop
  | .left, false => True
  | .left, true => False
  | .right, false => False
  | .right, true => True

def GroundedConstitutiveDifference (a b : Bool) : Prop :=
  ∃ g : IndividualConstitutiveGround,
    IndividualGroundMarks g a ∧
    ¬ IndividualGroundMarks g b

theorem distinct_sample_centers_have_grounded_constitutive_difference
    {a b : Bool} (different : a ≠ b) :
    GroundedConstitutiveDifference a b := by
  cases a <;> cases b
  · exact False.elim (different rfl)
  · exact ⟨.left, True.intro, by intro h; exact h⟩
  · exact ⟨.right, True.intro, by intro h; exact h⟩
  · exact False.elim (different rfl)

def GroundedSampleDifferentiates :
    DifferenceKind → Bool → Bool → Prop
  | .constitutive, a, b => GroundedConstitutiveDifference a b
  | .external, _, _ => False
  | .primitive, _, _ => False

def GroundedSampleSourceTheory : SourceTheory Bool := {
  differentiates := GroundedSampleDifferentiates
  equality_cut := by
    intro a b
    cases a <;> cases b
    · exact Or.inl rfl
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inl rfl
  distinct_has_source := by
    intro a b different
    exact ⟨.constitutive,
      distinct_sample_centers_have_grounded_constitutive_difference different⟩
  no_external_source := by
    intro a b source
    exact source
  no_primitive_source := by
    intro a b source
    exact source
}

theorem separate_constitutive_ground_distinguishes_sample_centers :
    ∃ g : IndividualConstitutiveGround,
      IndividualGroundMarks g false ∧
      ¬ IndividualGroundMarks g true := by
  exact ⟨.left, True.intro, by intro h; exact h⟩

/-- A nonvacuous realization of the C50 countermodel.  Both numerical
centers actually bear judgment acts; the constitutive source therefore acts on
centers satisfying the judgment-bearer role rather than on an empty carrier
type. -/
inductive SampleJudgment
  | atFalse
  | atTrue

def SampleJudgmentActual (_ : SampleJudgment) : Prop := True

def SampleJudgmentBearer : SampleJudgment → Bool
  | .atFalse => false
  | .atTrue => true

def SampleActuallyJudges (center : Bool) : Prop :=
  ∃ judgment : SampleJudgment,
    SampleJudgmentActual judgment ∧ SampleJudgmentBearer judgment = center

theorem every_sample_center_bears_an_actual_judgment :
    ∀ center : Bool, SampleActuallyJudges center := by
  intro center
  cases center with
  | false =>
      exact ⟨.atFalse, True.intro, rfl⟩
  | true =>
      exact ⟨.atTrue, True.intro, rfl⟩

theorem sample_actual_judgments_have_distinct_bearers :
    SampleJudgmentBearer .atFalse ≠ SampleJudgmentBearer .atTrue := by
  decide

theorem active_source_partition_allows_two_actual_judgment_centers :
    SampleActuallyJudges false ∧
    SampleActuallyJudges true ∧
    false ≠ true ∧
    SampleSourceTheory.differentiates .constitutive false true := by
  refine ⟨every_sample_center_bears_an_actual_judgment false,
    every_sample_center_bears_an_actual_judgment true, by decide, ?_⟩
  change false ≠ true
  decide

/-- The C50 witness is also realized inside the exact Proposition Zero
judgment semantics, so the residual constitutive difference survives actual
truth reports, intellectual exercise, mental presence, appearance, and the
judging relation themselves. -/
def SamplePriorClaim (tag : SampleJudgment) :
    WaslFasl.ChapterOne.PropositionZero.Claim SampleJudgment := {
  meaning := tag
  form := .mentalComposite
}

def SamplePriorReport (tag : SampleJudgment) :
    WaslFasl.ChapterOne.PropositionZero.Report SampleJudgment Unit := {
  subject := SamplePriorClaim tag
  content := .truth
  respect := ()
  polarity := .affirmation
}

def SamplePriorGrounds :
    WaslFasl.ChapterOne.PropositionZero.Grounds SampleJudgment Unit := {
  occurs := fun _ => True
  taken := fun _ _ => True
  present := fun _ _ => True
  aptForJudgment := fun _ _ => True
  conceivable := fun _ _ => True
  takesSubject := by
    intro j _
    exact True.intro
  disclosesSubject := by
    intro q r _
    exact ⟨True.intro, True.intro, True.intro⟩
}

def FullyRealizedPriorJudgment (tag : SampleJudgment) : Prop :=
  let j := SamplePriorReport tag
  WaslFasl.ChapterOne.PropositionZero.TruthJudgment SamplePriorGrounds j ∧
  WaslFasl.ChapterOne.PropositionZero.UsesIntellect SamplePriorGrounds j ∧
  WaslFasl.ChapterOne.PropositionZero.MentalPresence
    SamplePriorGrounds j.subject j.respect ∧
  WaslFasl.ChapterOne.PropositionZero.Appears
    SamplePriorGrounds j.subject j.respect ∧
  WaslFasl.ChapterOne.PropositionZero.JudgingRelation
    SamplePriorGrounds j.subject j.content j.respect

def SamplePriorReportBearer
    (j : WaslFasl.ChapterOne.PropositionZero.Report SampleJudgment Unit) : Bool :=
  SampleJudgmentBearer j.subject.meaning

theorem each_sample_prior_report_realizes_full_judgment_semantics
    (tag : SampleJudgment) :
    FullyRealizedPriorJudgment tag := by
  let j := SamplePriorReport tag
  have truth :
      WaslFasl.ChapterOne.PropositionZero.TruthJudgment SamplePriorGrounds j := by
    exact ⟨True.intro, rfl⟩
  have package :=
    WaslFasl.ChapterOne.PropositionZero.truth_report_requires_rational_act_and_mental_presence
      SamplePriorGrounds j truth
  have relation :=
    (WaslFasl.ChapterOne.PropositionZero.actual_judging_relation
      SamplePriorGrounds j truth.1).2
  exact ⟨truth, package.1, package.2.1, package.2.2, relation⟩

theorem sample_prior_reports_have_distinct_actual_bearers :
    SamplePriorReportBearer (SamplePriorReport .atFalse) ≠
      SamplePriorReportBearer (SamplePriorReport .atTrue) := by
  decide

theorem full_prior_judgment_semantics_allows_active_constitutive_difference :
    FullyRealizedPriorJudgment .atFalse ∧
    FullyRealizedPriorJudgment .atTrue ∧
    SamplePriorReportBearer (SamplePriorReport .atFalse) ≠
      SamplePriorReportBearer (SamplePriorReport .atTrue) ∧
    SampleSourceTheory.differentiates .constitutive false true := by
  refine ⟨each_sample_prior_report_realizes_full_judgment_semantics .atFalse,
    each_sample_prior_report_realizes_full_judgment_semantics .atTrue,
    sample_prior_reports_have_distinct_actual_bearers, ?_⟩
  change false ≠ true
  decide

/-- The full prior judgment semantics is compatible with a separately
represented positive constitutive ground, not merely with bare inequality. -/
theorem full_prior_judgment_semantics_allows_grounded_constitutive_difference :
    FullyRealizedPriorJudgment .atFalse ∧
    FullyRealizedPriorJudgment .atTrue ∧
    SamplePriorReportBearer (SamplePriorReport .atFalse) ≠
      SamplePriorReportBearer (SamplePriorReport .atTrue) ∧
    GroundedSampleSourceTheory.differentiates
      .constitutive false true := by
  refine ⟨each_sample_prior_report_realizes_full_judgment_semantics .atFalse,
    each_sample_prior_report_realizes_full_judgment_semantics .atTrue,
    sample_prior_reports_have_distinct_actual_bearers, ?_⟩
  exact distinct_sample_centers_have_grounded_constitutive_difference
    (by decide)

theorem source_partition_with_external_and_primitive_eliminated_allows_two_centers :
    ∃ theory : SourceTheory Bool,
      ∃ a b : Bool,
        a ≠ b ∧ theory.differentiates .constitutive a b := by
  refine ⟨SampleSourceTheory, false, true, by decide, ?_⟩
  change false ≠ true
  decide

theorem constitutive_elimination_is_not_derivable_from_source_partition :
    ¬ ConstitutiveEliminated SampleSourceTheory := by
  intro eliminated
  have source :
      SampleSourceTheory.differentiates .constitutive false true := by
    change false ≠ true
    decide
  exact eliminated source


theorem conditional_all_centers_identical
    {Center : Type}
    (theory : SourceTheory Center)
    (noConstitutive : ConstitutiveEliminated theory)
    (a b : Center) :
    a = b := by
  cases theory.equality_cut a b with
  | inl same =>
      exact same
  | inr different =>
      exact False.elim
        (noConstitutive
          (distinct_centers_force_constitutive_source_after_other_eliminations
            theory different))

/-- Exact C50 closure frontier.  Once a constitutive source is required to
really distinguish its two bearers, eliminating every constitutive source is
equivalent to numerical identity of all centers.  This theorem does not
supply the elimination premise; it makes explicit that importing universal
identity in order to prove that premise would be circular. -/
def ConstitutiveSourceFaithful
    {Center : Type} (theory : SourceTheory Center) : Prop :=
  ∀ {a b : Center},
    theory.differentiates .constitutive a b → a ≠ b

theorem constitutive_elimination_iff_universal_center_identity
    {Center : Type}
    (theory : SourceTheory Center)
    (faithful : ConstitutiveSourceFaithful theory) :
    ConstitutiveEliminated theory ↔ ∀ a b : Center, a = b := by
  constructor
  · intro eliminated a b
    exact conditional_all_centers_identical theory eliminated a b
  · intro allSame a b source
    exact (faithful source) (allSame a b)

theorem conditional_no_other_mind
    {Center : Type}
    (theory : SourceTheory Center)
    (noConstitutive : ConstitutiveEliminated theory)
    (canonical : Center) :
    ¬ ∃ other : Center, other ≠ canonical := by
  rintro ⟨other, different⟩
  exact different
    (conditional_all_centers_identical
      theory noConstitutive other canonical)

theorem conditional_no_two_distinct_minds
    {Center : Type}
    (theory : SourceTheory Center)
    (noConstitutive : ConstitutiveEliminated theory) :
    ¬ ∃ a b : Center, a ≠ b := by
  rintro ⟨a, b, different⟩
  exact different
    (conditional_all_centers_identical theory noConstitutive a b)

theorem external_reality_compatible_with_a_single_center_model :
    ∃ (Center External : Type),
      Nonempty Center ∧ Nonempty External ∧
      (∀ a b : Center, a = b) := by
  exact ⟨Unit, Bool, ⟨()⟩, ⟨true⟩,
    fun a b => Subsingleton.elim a b⟩


end C50

namespace C51

theorem empirical_practical_boundary :
    (¬ WaslFasl.W35FullPremiseRepair.PracticalEntailsJustification) ∧
    (¬ WaslFasl.W35FullPremiseRepair.SuccessEntailsTruth) :=
  WaslFasl.W35FullPremiseRepair.w35_full_title

def OtherSubjectClaim {Center : Type} (canonical : Center) : Prop :=
  ∃ other : Center, other ≠ canonical

def NoOtherSubject {Center : Type} (canonical : Center) : Prop :=
  ¬ OtherSubjectClaim canonical

def DescriptiveUse (Model : Type) : Prop :=
  Nonempty Model

theorem descriptive_use_does_not_entail_other_subject :
    ¬ (∀ (Center Model : Type) (canonical : Center),
      DescriptiveUse Model → OtherSubjectClaim canonical) := by
  intro entails
  have other : OtherSubjectClaim (Center := Unit) () :=
    entails Unit Unit () ⟨()⟩
  obtain ⟨x, different⟩ := other
  exact different (Subsingleton.elim x ())

theorem descriptive_use_does_not_entail_no_other_subject :
    ¬ (∀ (Center Model : Type) (canonical : Center),
      DescriptiveUse Model → NoOtherSubject canonical) := by
  intro entails
  have none : NoOtherSubject (Center := Bool) false :=
    entails Bool Unit false ⟨()⟩
  exact none ⟨true, by decide⟩

theorem descriptive_use_is_ontologically_underdetermining :
    (¬ (∀ (Center Model : Type) (canonical : Center),
      DescriptiveUse Model → OtherSubjectClaim canonical)) ∧
    (¬ (∀ (Center Model : Type) (canonical : Center),
      DescriptiveUse Model → NoOtherSubject canonical)) :=
  ⟨descriptive_use_does_not_entail_other_subject,
    descriptive_use_does_not_entail_no_other_subject⟩

theorem empirical_and_descriptive_boundary :
    (¬ WaslFasl.W35FullPremiseRepair.PracticalEntailsJustification) ∧
    (¬ WaslFasl.W35FullPremiseRepair.SuccessEntailsTruth) ∧
    (¬ (∀ (Center Model : Type) (canonical : Center),
      DescriptiveUse Model → OtherSubjectClaim canonical)) := by
  exact ⟨empirical_practical_boundary.1,
    empirical_practical_boundary.2,
    descriptive_use_does_not_entail_other_subject⟩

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

/-- The neutrality theorem is intentionally scoped.  If objective ought is
itself admitted as a premise, a derivation of objective ought exists.  Thus
the unrestricted thesis requires an independent proof that the governing
premise set contains no such normative primitive. -/
theorem explicit_normative_premise_can_yield_objective_ought :
    ∃ (Premise : Formula Unit → Prop)
      (Step : Formula Unit → Formula Unit → Prop),
      Derivation Premise Step
        (Formula.objectiveOught : Formula Unit) := by
  refine ⟨fun f => f = Formula.objectiveOught, fun _ _ => False, ?_⟩
  exact Derivation.premise rfl

/-- The six named source families are represented only as bare source
facts here.  The theorem does not claim that the list is exhaustive; it shows
that no named source acquires objective ought merely from belonging to its
descriptive family. -/
inductive CandidateSource
  | reality
  | naturalEnd
  | rationalForm
  | authority
  | otherInterest
  | selfInterest
  deriving DecidableEq

/-- Exact material inventory of connection 52.  The first six constructors
represent M1-M6 and namedSource represents each of the six source families as
a bare source fact. -/
inductive CurrentMaterial
  | transferSafety
  | empiricalBoundary
  | criterionIndependence
  | noncontradiction
  | fullBundle
  | probabilisticTransfer
  | namedSource (source : CandidateSource)
  deriving DecidableEq

abbrev CurrentFormula := Formula CurrentMaterial

/-- The current C52 system starts from the inventoried materials and closes
them under conjunction operations and rules carrying their own neutrality
preservation certificate. -/
inductive CurrentSystemProof : CurrentFormula → Prop
  | material (m : CurrentMaterial) :
      CurrentSystemProof (.atom m)
  | conjunctionIntro {a b : CurrentFormula} :
      CurrentSystemProof a →
      CurrentSystemProof b →
      CurrentSystemProof (.conjunction a b)
  | conjunctionLeft {a b : CurrentFormula} :
      CurrentSystemProof (.conjunction a b) →
      CurrentSystemProof a
  | conjunctionRight {a b : CurrentFormula} :
      CurrentSystemProof (.conjunction a b) →
      CurrentSystemProof b
  | neutralStep {a b : CurrentFormula} :
      CurrentSystemProof a →
      (Neutral (AllAtomsNeutral : CurrentMaterial → Prop) a →
        Neutral (AllAtomsNeutral : CurrentMaterial → Prop) b) →
      CurrentSystemProof b

theorem current_c52_system_preserves_neutrality
    {f : CurrentFormula}
    (h : CurrentSystemProof f) :
    Neutral (AllAtomsNeutral : CurrentMaterial → Prop) f := by
  induction h with
  | material _ =>
      exact True.intro
  | conjunctionIntro _ _ ihA ihB =>
      exact ⟨ihA, ihB⟩
  | conjunctionLeft _ ih =>
      exact ih.1
  | conjunctionRight _ ih =>
      exact ih.2
  | neutralStep _ preserves ih =>
      exact preserves ih

theorem no_objective_ought_in_current_c52_system :
    ¬ CurrentSystemProof
      (Formula.objectiveOught : CurrentFormula) := by
  intro h
  exact objective_ought_not_neutral
    (AllAtomsNeutral : CurrentMaterial → Prop)
    (current_c52_system_preserves_neutrality h)

theorem every_named_source_is_a_current_material
    (source : CandidateSource) :
    CurrentSystemProof
      (Formula.atom (.namedSource source) : CurrentFormula) :=
  CurrentSystemProof.material (.namedSource source)

theorem each_bare_candidate_source_can_hold_without_objective_ought
    (source : CandidateSource) :
    ∃ sourceFact objectiveOught : Prop,
      sourceFact ∧ ¬ objectiveOught := by
  cases source <;> exact ⟨True, False, True.intro, fun h => h⟩

/-- Even simultaneous truth of all six bare source facts does not by logical
form generate objective ought.  Any successful derivation therefore needs
normative content in a premise or a non-neutral bridge, exactly as the earlier
bridge-extraction theorem states. -/
theorem all_bare_candidate_sources_can_coexist_without_objective_ought :
    ∃ (sourceFact : CandidateSource → Prop) (objectiveOught : Prop),
      (∀ source, sourceFact source) ∧ ¬ objectiveOught :=
  ⟨fun _ => True, False, fun _ => True.intro, fun h => h⟩

/-- Enumeration of the six named families does not by itself establish source
exhaustiveness.  An independent normative primitive remains a coherent source
shape until an earlier theorem classifies it into the named partition. -/
inductive ArbitraryNormativeSource
  | named (source : CandidateSource)
  | independentNormativePrimitive

def CoveredByNamedSix : ArbitraryNormativeSource → Prop
  | .named _ => True
  | .independentNormativePrimitive => False

theorem six_named_families_do_not_exhaust_arbitrary_source_space :
    ¬ ∀ source : ArbitraryNormativeSource, CoveredByNamedSix source := by
  intro exhausts
  exact exhausts .independentNormativePrimitive


/-- A structurally active source-space countermodel.  Every named source
realizes a neutral atomic premise, while the independent normative primitive
realizes objective ought itself.  Thus the extra source is not a merely named
constructor or an empty field: it has an actual derivational effect. -/
def ActiveSourceRealizes :
    ArbitraryNormativeSource → Formula CandidateSource → Prop
  | .named source, formula => formula = .atom source
  | .independentNormativePrimitive, formula => formula = .objectiveOught

def ActiveSourcePremise (formula : Formula CandidateSource) : Prop :=
  ∃ source : ArbitraryNormativeSource, ActiveSourceRealizes source formula

def NoActiveSourceStep
    (_ _ : Formula CandidateSource) : Prop := False

theorem every_named_source_realizes_a_neutral_premise
    (source : CandidateSource) :
    ActiveSourcePremise (.atom source) := by
  exact ⟨.named source, rfl⟩

theorem independent_normative_source_is_uncovered_and_derivationally_active :
    (¬ CoveredByNamedSix .independentNormativePrimitive) ∧
    Derivation ActiveSourcePremise NoActiveSourceStep
      (Formula.objectiveOught : Formula CandidateSource) := by
  constructor
  · intro covered
    exact covered
  · exact Derivation.premise
      ⟨.independentNormativePrimitive, rfl⟩

/-- Syntactic derivational activity does not itself supply independent
objective validity for the source that was inserted as a premise. -/
theorem active_derivation_does_not_supply_source_validity :
    ∃ valid : ArbitraryNormativeSource → Prop,
      Derivation ActiveSourcePremise NoActiveSourceStep
        (Formula.objectiveOught : Formula CandidateSource) ∧
      ¬ valid .independentNormativePrimitive := by
  refine ⟨fun _ => False,
    independent_normative_source_is_uncovered_and_derivationally_active.2,
    ?_⟩
  intro h
  exact h

/-- A stronger independence model for claim 67: objective validity is supplied
by a separate ground and therefore is not inferred from the target ought
judgment or from the fact that a derivation exists. -/
inductive SourceValidityGround
  | independentGround

def GroundsSourceValidity :
    SourceValidityGround → ArbitraryNormativeSource → Prop
  | .independentGround, .independentNormativePrimitive => True
  | _, _ => False

def ObjectivelyValidatedSource
    (source : ArbitraryNormativeSource) : Prop :=
  ∃ g : SourceValidityGround, GroundsSourceValidity g source

theorem independent_source_has_separate_validity_ground :
    ObjectivelyValidatedSource .independentNormativePrimitive := by
  exact ⟨.independentGround, True.intro⟩

theorem validated_independent_source_is_uncovered_and_active :
    ObjectivelyValidatedSource .independentNormativePrimitive ∧
    (¬ CoveredByNamedSix .independentNormativePrimitive) ∧
    Derivation ActiveSourcePremise NoActiveSourceStep
      (Formula.objectiveOught : Formula CandidateSource) := by
  exact ⟨independent_source_has_separate_validity_ground,
    independent_normative_source_is_uncovered_and_derivationally_active.1,
    independent_normative_source_is_uncovered_and_derivationally_active.2⟩

/-- The governing system of this connection contains only norm-free premises
and the neutral-preserving proof constructors declared by SystemProof.  Hence
the unrestricted claim "no objective ought is established in the system" is
a theorem about this system itself.  Adding a normative primitive changes the
premise set and is therefore an extension rather than a counterexample. -/
theorem no_objective_ought_in_current_system
    {Ground : Type} :
    ¬ SystemProof (Formula.objectiveOught : Formula Ground) :=
  no_objective_ought_in_neutral_system

/-- Exact C52 system-completeness frontier.  A claim about the actual book
system follows from the neutral calculus only after every actual proof object
is shown to embed into SystemProof.  Coverage is therefore an independent
certificate rather than a consequence of the definition of SystemProof. -/
def SystemCoverage {Ground : Type}
    (ActualProof : Formula Ground → Prop) : Prop :=
  ∀ {f : Formula Ground}, ActualProof f → SystemProof f

theorem objective_ought_absent_from_any_covered_actual_system
    {Ground : Type}
    {ActualProof : Formula Ground → Prop}
    (coverage : SystemCoverage ActualProof) :
    ¬ ActualProof (Formula.objectiveOught : Formula Ground) := by
  intro actual
  exact no_objective_ought_in_current_system (coverage actual)

/-- The active independent normative extension witnesses why the coverage
certificate cannot be obtained merely from the neutral-calculus definition. -/
theorem active_normative_extension_is_not_covered_by_current_system :
    ¬ SystemCoverage
      (fun f : Formula CandidateSource =>
        Derivation ActiveSourcePremise NoActiveSourceStep f) := by
  intro coverage
  have active :
      Derivation ActiveSourcePremise NoActiveSourceStep
        (Formula.objectiveOught : Formula CandidateSource) :=
    independent_normative_source_is_uncovered_and_derivationally_active.2
  exact no_objective_ought_in_current_system (coverage active)

/-- The neutral calculus does not, from its own definition, cover arbitrary
normative extensions.  A larger premise relation can admit objective ought
while SystemProof continues to exclude it. -/
theorem neutral_system_does_not_cover_arbitrary_normative_extensions :
    (∃ (Premise : Formula Unit → Prop)
      (Step : Formula Unit → Formula Unit → Prop),
      Derivation Premise Step
        (Formula.objectiveOught : Formula Unit)) ∧
    ¬ SystemProof (Formula.objectiveOught : Formula Unit) := by
  exact ⟨explicit_normative_premise_can_yield_objective_ought,
    no_objective_ought_in_neutral_system⟩


/-- The six named families used by the chapter, with arbitrary finite
combinations. -/
inductive CandidateSourceBundle
  | single (source : CandidateSource)
  | combine (left right : CandidateSourceBundle)

def NamedSourcesExhaustEstablishedOught
    {Ground : Type}
    (sourceOf :
      CandidateSourceBundle →
      SystemProof (Formula.objectiveOught : Formula Ground) → Prop) : Prop :=
  ∀ proof, ∃ bundle, sourceOf bundle proof

/-- Source exhaustiveness is proved after the current-system nonderivability
theorem, not used as a premise for it.  Since the current system has no proof
of objective ought, every actual proof-object in that system is covered by
the six-family bundle classification for any attribution relation.  This is
the exact conditional required by the source-exhaustion claim inside the
current system; it does not classify normative extensions of that system. -/
theorem six_source_bundles_exhaust_established_ought_in_current_system
    {Ground : Type}
    (sourceOf :
      CandidateSourceBundle →
      SystemProof (Formula.objectiveOught : Formula Ground) → Prop) :
    NamedSourcesExhaustEstablishedOught sourceOf := by
  intro proof
  exact (no_objective_ought_in_current_system proof).elim

/-- Local religious-source analysis.  The type R is arbitrary religious
content.  No enumeration of religious forms and no theorem from another
connection is used in the proofs below. -/
abbrev ReligiousAtomNeutral {R : Type} : R → Prop :=
  fun _ => True

def ReligiousBare {R : Type} : Formula R → Prop :=
  Neutral (ReligiousAtomNeutral : R → Prop)

def ReligiousBarePremises {R : Type}
    (Premise : Formula R → Prop) : Prop :=
  ∀ {f}, Premise f → ReligiousBare f

def ReligiousNeutralRules {R : Type}
    (Step : Formula R → Formula R → Prop) : Prop :=
  ∀ {a b}, Step a b → ReligiousBare a → ReligiousBare b

def ReligiousPremiseBreak {R : Type}
    (Premise : Formula R → Prop) : Prop :=
  ∃ f, Premise f ∧ ¬ ReligiousBare f

def ReligiousRuleBreak {R : Type}
    (Step : Formula R → Formula R → Prop) : Prop :=
  ∃ a b, ReligiousBare a ∧ Step a b ∧ ¬ ReligiousBare b

def ReligiousAutonomousSource {R : Type}
    (Premise : Formula R → Prop)
    (Step : Formula R → Formula R → Prop) : Prop :=
  ReligiousBarePremises Premise ∧
  ReligiousNeutralRules Step ∧
  Derivation Premise Step (Formula.objectiveOught : Formula R)

theorem religious_atom_is_bare
    {R : Type} (r : R) :
    ReligiousBare (Formula.atom r : Formula R) := by
  exact True.intro

theorem religious_objective_ought_is_not_bare
    {R : Type} :
    ¬ ReligiousBare (Formula.objectiveOught : Formula R) := by
  intro h
  exact h

theorem religious_conjunction_preserves_bare
    {R : Type} {a b : Formula R}
    (ha : ReligiousBare a) (hb : ReligiousBare b) :
    ReligiousBare (.conjunction a b) := by
  exact ⟨ha, hb⟩

theorem religious_implication_preserves_bare
    {R : Type} {a b : Formula R}
    (ha : ReligiousBare a) (hb : ReligiousBare b) :
    ReligiousBare (.implication a b) := by
  exact ⟨ha, hb⟩

theorem religious_derivation_preserves_bare
    {R : Type}
    {Premise : Formula R → Prop}
    {Step : Formula R → Formula R → Prop}
    (premisesBare : ReligiousBarePremises Premise)
    (rulesNeutral : ReligiousNeutralRules Step)
    {f : Formula R}
    (h : Derivation Premise Step f) :
    ReligiousBare f := by
  induction h with
  | premise hp =>
      exact premisesBare hp
  | infer _ hstep ih =>
      exact rulesNeutral hstep ih

theorem religious_formula_bare_or_not
    {R : Type} (f : Formula R) :
    ReligiousBare f ∨ ¬ ReligiousBare f := by
  induction f with
  | atom r =>
      exact Or.inl (religious_atom_is_bare r)
  | objectiveOught =>
      exact Or.inr religious_objective_ought_is_not_bare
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

theorem religious_nonbare_derivation_has_break
    {R : Type}
    {Premise : Formula R → Prop}
    {Step : Formula R → Formula R → Prop}
    {f : Formula R}
    (h : Derivation Premise Step f)
    (nonbare : ¬ ReligiousBare f) :
    ReligiousPremiseBreak Premise ∨ ReligiousRuleBreak Step := by
  induction h with
  | premise hp =>
      exact Or.inl ⟨_, hp, nonbare⟩
  | @infer a b hprev hstep ih =>
      cases religious_formula_bare_or_not a with
      | inl ha =>
          exact Or.inr ⟨a, b, ha, hstep, nonbare⟩
      | inr hna =>
          exact ih hna

theorem religious_bare_success_requires_rule_break
    {R : Type}
    {Premise : Formula R → Prop}
    {Step : Formula R → Formula R → Prop}
    (premisesBare : ReligiousBarePremises Premise)
    (h : Derivation Premise Step
      (Formula.objectiveOught : Formula R)) :
    ReligiousRuleBreak Step := by
  have split :=
    religious_nonbare_derivation_has_break h
      (religious_objective_ought_is_not_bare : ¬
        ReligiousBare (Formula.objectiveOught : Formula R))
  rcases split with premiseBreak | ruleBreak
  · obtain ⟨f, hp, hnb⟩ := premiseBreak
    exact False.elim (hnb (premisesBare hp))
  · exact ruleBreak

theorem religious_rule_break_refutes_neutral_rules
    {R : Type}
    {Step : Formula R → Formula R → Prop}
    (bridge : ReligiousRuleBreak Step) :
    ¬ ReligiousNeutralRules Step := by
  intro neutral
  obtain ⟨a, b, ha, hs, hnb⟩ := bridge
  exact hnb (neutral hs ha)

theorem religion_as_religion_is_not_autonomous_source
    {R : Type} :
    ¬ ∃ (Premise : Formula R → Prop)
        (Step : Formula R → Formula R → Prop),
        ReligiousAutonomousSource Premise Step := by
  intro h
  obtain ⟨Premise, Step, hPremises, hRules, hDerivation⟩ := h
  have hBare :
      ReligiousBare (Formula.objectiveOught : Formula R) :=
    religious_derivation_preserves_bare hPremises hRules hDerivation
  exact religious_objective_ought_is_not_bare hBare

#print axioms religious_atom_is_bare
#print axioms religious_objective_ought_is_not_bare
#print axioms religious_derivation_preserves_bare
#print axioms religious_formula_bare_or_not
#print axioms religious_nonbare_derivation_has_break
#print axioms religious_bare_success_requires_rule_break
#print axioms religion_as_religion_is_not_autonomous_source
#print axioms no_objective_ought_in_current_system
#print axioms six_named_families_do_not_exhaust_arbitrary_source_space
#print axioms neutral_system_does_not_cover_arbitrary_normative_extensions
#print axioms six_source_bundles_exhaust_established_ought_in_current_system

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

/-- The final practical connection specializes the already proved
instrumental ordering of C53 to the agent's selected ends.  It adds no
ontological premise about other minds. -/
def SelfInterestLE {Action Outcome : Type}
    (outcome : Action → Outcome)
    (atLeastAsGood : Outcome → Outcome → Prop)
    (x y : Action) : Prop :=
  C53.InstrumentalLE outcome atLeastAsGood x y

theorem self_interest_is_instrumental_specialization
    {Action Outcome : Type}
    (outcome : Action → Outcome)
    (atLeastAsGood : Outcome → Outcome → Prop)
    (x y : Action) :
    SelfInterestLE outcome atLeastAsGood x y ↔
      C53.InstrumentalLE outcome atLeastAsGood x y := by
  rfl

/-- A law, custom, social signal, or other external factor cannot change the
instrumental comparison merely by being renamed as a factor.  If the two
action outcomes remain the same under the two states, the comparison remains
the same. -/
def StateSelfInterestLE {State Action Outcome : Type}
    (outcome : State → Action → Outcome)
    (atLeastAsGood : Outcome → Outcome → Prop)
    (state : State) (x y : Action) : Prop :=
  atLeastAsGood (outcome state x) (outcome state y)

theorem external_factor_is_irrelevant_when_outcomes_are_unchanged
    {State Action Outcome : Type}
    (outcome : State → Action → Outcome)
    (atLeastAsGood : Outcome → Outcome → Prop)
    {s t : State} {x y : Action}
    (sameX : outcome s x = outcome t x)
    (sameY : outcome s y = outcome t y) :
    StateSelfInterestLE outcome atLeastAsGood s x y ↔
      StateSelfInterestLE outcome atLeastAsGood t x y := by
  constructor
  · intro h
    unfold StateSelfInterestLE at h ⊢
    rw [← sameX, ← sameY]
    exact h
  · intro h
    unfold StateSelfInterestLE at h ⊢
    rw [sameX, sameY]
    exact h

/-- "No stronger instrumental blocker" is represented separately from the
ordering itself, so the practical permission does not acquire a moral
predicate by definition. -/
def PracticallyPreferred {Action Outcome Blocker : Type}
    (outcome : Action → Outcome)
    (atLeastAsGood : Outcome → Outcome → Prop)
    (blocks : Blocker → Action → Action → Prop)
    (availableBlockers : Blocker → Prop)
    (x y : Action) : Prop :=
  SelfInterestLE outcome atLeastAsGood x y ∧
    ∀ b, availableBlockers b → ¬ blocks b x y

theorem instrumentally_preferred_violation_remains_preferred_without_stronger_blocker
    {Action Outcome Blocker : Type}
    (outcome : Action → Outcome)
    (atLeastAsGood : Outcome → Outcome → Prop)
    (blocks : Blocker → Action → Action → Prop)
    (availableBlockers : Blocker → Prop)
    {violate comply : Action}
    (preferred : SelfInterestLE outcome atLeastAsGood violate comply)
    (noStronger :
      ∀ b, availableBlockers b → ¬ blocks b violate comply) :
    PracticallyPreferred outcome atLeastAsGood
      blocks availableBlockers violate comply :=
  ⟨preferred, noStronger⟩

theorem instrumental_self_interest_does_not_entail_objective_ought :
    ¬ (∀ policy moralDuty : Prop, policy → moralDuty) :=
  C53.instrumental_policy_does_not_entail_moral_duty

theorem neutral_self_interest_cannot_yield_objective_ought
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

theorem objective_ought_added_to_self_interest_requires_bridge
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
#print axioms C49.direct_presentation_alone_does_not_entail_numerical_otherness
#print axioms C49.sensory_material_alone_does_not_entail_another_center
#print axioms C49.route_taxonomy_alone_allows_direct_presentation_of_a_distinct_center
#print axioms C49.independently_supplied_other_center_can_make_a_mixed_route_succeed



#print axioms C50.every_sample_center_bears_an_actual_judgment
#print axioms C50.sample_actual_judgments_have_distinct_bearers
#print axioms C50.active_source_partition_allows_two_actual_judgment_centers
#print axioms C50.each_sample_prior_report_realizes_full_judgment_semantics
#print axioms C50.sample_prior_reports_have_distinct_actual_bearers
#print axioms C50.full_prior_judgment_semantics_allows_active_constitutive_difference
#print axioms C50.distinct_sample_centers_have_grounded_constitutive_difference
#print axioms C50.separate_constitutive_ground_distinguishes_sample_centers
#print axioms C50.full_prior_judgment_semantics_allows_grounded_constitutive_difference
#print axioms C50.shared_center_kind_allows_two_numerical_bearers
#print axioms C50.source_partition_allows_individual_constitutive_difference
#print axioms C50.no_constitutive_source_is_not_forced
#print axioms C50.sample_constitutive_source_is_identity_loaded
#print axioms C50.sample_source_theory_fails_nonidentity_loaded_source
#print axioms C50.distinct_centers_force_constitutive_source_after_other_eliminations
#print axioms C50.source_partition_with_external_and_primitive_eliminated_allows_two_centers
#print axioms C50.constitutive_elimination_is_not_derivable_from_source_partition
#print axioms C50.constitutive_elimination_iff_universal_center_identity
#print axioms C50.conditional_all_centers_identical
#print axioms C50.conditional_no_other_mind
#print axioms C50.conditional_no_two_distinct_minds
#print axioms C50.external_reality_compatible_with_a_single_center_model
#print axioms C51.empirical_practical_boundary
#print axioms C51.descriptive_use_does_not_entail_other_subject
#print axioms C51.descriptive_use_does_not_entail_no_other_subject
#print axioms C51.descriptive_use_is_ontologically_underdetermining
#print axioms C51.empirical_and_descriptive_boundary

#print axioms C52.every_named_source_realizes_a_neutral_premise
#print axioms C52.independent_normative_source_is_uncovered_and_derivationally_active
#print axioms C52.objective_ought_not_neutral
#print axioms C52.formula_neutrality_exhaustive
#print axioms C52.derivation_preserves_neutrality
#print axioms C52.no_objective_ought_from_neutral_system
#print axioms C52.nonneutral_derivation_has_break
#print axioms C52.objective_ought_derivation_has_bridge
#print axioms C52.explicit_rule_break_is_not_neutral_preserving
#print axioms C52.system_proof_preserves_norm_free
#print axioms C52.no_objective_ought_in_neutral_system
#print axioms C52.explicit_normative_premise_can_yield_objective_ought
#print axioms C52.each_bare_candidate_source_can_hold_without_objective_ought
#print axioms C52.all_bare_candidate_sources_can_coexist_without_objective_ought
#print axioms C52.current_c52_system_preserves_neutrality
#print axioms C52.no_objective_ought_in_current_c52_system
#print axioms C52.every_named_source_is_a_current_material
#print axioms C52.six_named_families_do_not_exhaust_arbitrary_source_space
#print axioms C52.active_derivation_does_not_supply_source_validity
#print axioms C52.independent_source_has_separate_validity_ground
#print axioms C52.validated_independent_source_is_uncovered_and_active
#print axioms C52.neutral_system_does_not_cover_arbitrary_normative_extensions
#print axioms C52.objective_ought_absent_from_any_covered_actual_system
#print axioms C52.active_normative_extension_is_not_covered_by_current_system
#print axioms C52.no_objective_ought_in_current_system
#print axioms C52.six_source_bundles_exhaust_established_ought_in_current_system

#print axioms C53.instrumental_preference_transitive
#print axioms C53.instrumental_preference_reflexive
#print axioms C53.operational_use_without_assent
#print axioms C53.operational_use_does_not_entail_assent
#print axioms C53.neutral_instrumental_derivation_cannot_yield_ought
#print axioms C53.instrumental_ought_requires_bridge
#print axioms C53.instrumental_policy_does_not_entail_moral_duty
#print axioms C53.instrumental_policy_does_not_create_moral_duty




#print axioms C54.self_interest_is_instrumental_specialization
#print axioms C54.external_factor_is_irrelevant_when_outcomes_are_unchanged
#print axioms C54.instrumentally_preferred_violation_remains_preferred_without_stronger_blocker
#print axioms C54.instrumental_self_interest_does_not_entail_objective_ought
#print axioms C54.neutral_self_interest_cannot_yield_objective_ought
#print axioms C54.objective_ought_added_to_self_interest_requires_bridge

end WaslFasl.EthicsDerivedConnections
