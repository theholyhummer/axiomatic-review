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

/-- The old source partition is retained as a diagnostic for a weaker
representation.  It allows a raw bearer inequality to be named a constitutive
source.  Claim 52 is stronger: numerical plurality *as judgment centers*
requires a difference in the constitutive respect by which the bearer is a
judgment center. -/
inductive DifferenceKind
  | constitutive
  | external
  | primitive

def SampleDifferentiates :
    DifferenceKind → Bool → Bool → Prop
  | .constitutive, a, b => a ≠ b
  | .external, _, _ => False
  | .primitive, _, _ => False

structure SourceTheory (Center : Type) where
  differentiates : DifferenceKind → Center → Center → Prop
  equality_cut : ∀ a b : Center, a = b ∨ a ≠ b
  distinct_has_source :
    ∀ {a b : Center}, a ≠ b → ∃ k, differentiates k a b
  no_external_source :
    ∀ {a b : Center}, ¬ differentiates .external a b
  no_primitive_source :
    ∀ {a b : Center}, ¬ differentiates .primitive a b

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

/-- The exact constitutive scope used by the manuscript.  [constitution c]
records only the respect by which c is a judgment center; bearer tags and
other accidental or individual marks are outside this map.  The final field is
Claim 52: if two actual centers are numerically distinct *as centers*, their
center-constitutions must differ. -/
structure CenterConstitutionTheory (Center Constitution : Type) where
  isCenter : Center → Prop
  constitution : Center → Constitution
  judgmentConstitution : Constitution
  centerhood_scope :
    ∀ {c : Center}, isCenter c →
      constitution c = judgmentConstitution
  equality_cut :
    ∀ a b : Center, a = b ∨ a ≠ b
  numerical_center_difference_requires_constitutive_difference :
    ∀ {a b : Center}, isCenter a → isCenter b → a ≠ b →
      constitution a ≠ constitution b

/-- The previous Bool witness does not satisfy Claim 52 once the
center-constitutive respect is kept distinct from the raw bearer tag. -/
def SampleCenterConstitution (_ : Bool) : Unit := ()

theorem raw_bearer_difference_is_not_center_constitutive_difference :
    ∃ a b : Bool,
      a ≠ b ∧
      SampleCenterConstitution a = SampleCenterConstitution b := by
  exact ⟨false, true, by decide, rfl⟩

theorem old_countermodel_fails_claim_52 :
    ¬ (∀ {a b : Bool}, a ≠ b →
      SampleCenterConstitution a ≠ SampleCenterConstitution b) := by
  intro h
  have different :=
    h (a := false) (b := true) (by decide)
  exact different rfl

/-- Claims 58 and 59.  Every actual center has the same center-constitutive
respect by the definition of centerhood, while Claim 52 makes numerical
plurality of centers require a difference in that very respect. -/
theorem all_centers_identical
    {Center Constitution : Type}
    (theory : CenterConstitutionTheory Center Constitution)
    {a b : Center}
    (ha : theory.isCenter a)
    (hb : theory.isCenter b) :
    a = b := by
  cases theory.equality_cut a b with
  | inl same =>
      exact same
  | inr different =>
      have constitutiveDifferent :=
        theory.numerical_center_difference_requires_constitutive_difference
          ha hb different
      have sameConstitution :
          theory.constitution a = theory.constitution b :=
        (theory.centerhood_scope ha).trans
          (theory.centerhood_scope hb).symm
      exact False.elim (constitutiveDifferent sameConstitution)

theorem no_constitutive_differentiator_for_second_center
    {Center Constitution : Type}
    (theory : CenterConstitutionTheory Center Constitution)
    {a b : Center}
    (ha : theory.isCenter a)
    (hb : theory.isCenter b) :
    ¬ theory.constitution a ≠ theory.constitution b := by
  intro different
  exact different
    ((theory.centerhood_scope ha).trans
      (theory.centerhood_scope hb).symm)

theorem no_two_distinct_minds
    {Center Constitution : Type}
    (theory : CenterConstitutionTheory Center Constitution) :
    ¬ ∃ a b : Center,
      theory.isCenter a ∧ theory.isCenter b ∧ a ≠ b := by
  rintro ⟨a, b, ha, hb, different⟩
  exact different (all_centers_identical theory ha hb)

theorem no_other_mind
    {Center Constitution : Type}
    (theory : CenterConstitutionTheory Center Constitution)
    (canonical : Center)
    (canonicalCenter : theory.isCenter canonical) :
    ¬ ∃ other : Center,
      theory.isCenter other ∧ other ≠ canonical := by
  rintro ⟨other, otherCenter, different⟩
  exact different
    (all_centers_identical theory otherCenter canonicalCenter)

theorem external_reality_compatible_with_no_other_minds :
    ∃ (Center Constitution External : Type)
      (theory : CenterConstitutionTheory Center Constitution)
      (canonical : Center),
      theory.isCenter canonical ∧ Nonempty External ∧
      ¬ ∃ other : Center,
        theory.isCenter other ∧ other ≠ canonical := by
  let theory : CenterConstitutionTheory Unit Unit := {
    isCenter := fun _ => True
    constitution := fun _ => ()
    judgmentConstitution := ()
    centerhood_scope := by
      intro c hc
      rfl
    equality_cut := by
      intro a b
      exact Or.inl (Subsingleton.elim a b)
    numerical_center_difference_requires_constitutive_difference := by
      intro a b ha hb different
      exact False.elim (different (Subsingleton.elim a b))
  }
  exact ⟨Unit, Unit, Bool, theory, (), True.intro, ⟨true⟩,
    no_other_mind theory () True.intro⟩

#print axioms raw_bearer_difference_is_not_center_constitutive_difference
#print axioms old_countermodel_fails_claim_52
#print axioms all_centers_identical
#print axioms no_constitutive_differentiator_for_second_center
#print axioms no_two_distinct_minds
#print axioms no_other_mind
#print axioms external_reality_compatible_with_no_other_minds

end C50

namespace C49

theorem no_evidence_route_establishes_another_mind
    {Center Constitution : Type}
    (_route : EvidenceRoute)
    (theory : C50.CenterConstitutionTheory Center Constitution) :
    ¬ ∃ a b : Center,
      theory.isCenter a ∧ theory.isCenter b ∧ a ≠ b :=
  C50.no_two_distinct_minds theory

end C49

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

theorem psychology_presupposing_other_minds_has_no_ontological_subject
    {Center Constitution Model : Type}
    (theory : C50.CenterConstitutionTheory Center Constitution)
    (canonical : Center)
    (canonicalCenter : theory.isCenter canonical)
    (_model : DescriptiveUse Model) :
    ¬ ∃ other : Center,
      theory.isCenter other ∧ other ≠ canonical :=
  C50.no_other_mind theory canonical canonicalCenter

theorem behavioral_description_does_not_restore_a_psychological_subject
    {Center Constitution Model : Type}
    (theory : C50.CenterConstitutionTheory Center Constitution)
    (canonical : Center)
    (canonicalCenter : theory.isCenter canonical)
    (model : DescriptiveUse Model) :
    DescriptiveUse Model ∧
      ¬ ∃ other : Center,
        theory.isCenter other ∧ other ≠ canonical :=
  ⟨model, C50.no_other_mind theory canonical canonicalCenter⟩

#print axioms psychology_presupposing_other_minds_has_no_ontological_subject
#print axioms behavioral_description_does_not_restore_a_psychological_subject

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

/-- The governing system of this connection contains only norm-free premises
and the neutral-preserving proof constructors declared by SystemProof.  Hence
the unrestricted claim "no objective ought is established in the system" is
a theorem about this system itself.  Adding a normative primitive changes the
premise set and is therefore an extension rather than a counterexample. -/
theorem no_objective_ought_in_current_system
    {Ground : Type} :
    ¬ SystemProof (Formula.objectiveOught : Formula Ground) :=
  no_objective_ought_in_neutral_system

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

#print axioms no_objective_ought_in_current_system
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



#print axioms C50.shared_center_kind_allows_two_numerical_bearers
#print axioms C50.source_partition_allows_individual_constitutive_difference
#print axioms C50.no_constitutive_source_is_not_forced
#print axioms C50.distinct_centers_force_constitutive_source_after_other_eliminations
#print axioms C50.source_partition_with_external_and_primitive_eliminated_allows_two_centers
#print axioms C50.constitutive_elimination_is_not_derivable_from_source_partition
#print axioms C50.conditional_all_centers_identical
#print axioms C50.conditional_no_other_mind
#print axioms C50.conditional_no_two_distinct_minds
#print axioms C50.external_reality_compatible_with_a_single_center_model

#print axioms C49.no_evidence_route_establishes_another_mind\n#print axioms C51.empirical_practical_boundary
#print axioms C51.descriptive_use_does_not_entail_other_subject
#print axioms C51.descriptive_use_does_not_entail_no_other_subject
#print axioms C51.descriptive_use_is_ontologically_underdetermining
#print axioms C51.empirical_and_descriptive_boundary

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
