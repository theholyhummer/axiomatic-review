import ZZZEthicsDerivedConnections
import ConnectionsElevenThirteenRepair

set_option warningAsError true

namespace WaslFasl.ChapterFour47To55

namespace C47

inductive JudgmentRank
  | warrant
  | actuality
  | action
  deriving DecidableEq

theorem judgment_ranks_are_pairwise_distinct :
    JudgmentRank.warrant ≠ JudgmentRank.actuality ∧
    JudgmentRank.warrant ≠ JudgmentRank.action ∧
    JudgmentRank.actuality ≠ JudgmentRank.action := by
  decide

theorem counterexample_refutes_unlicensed_transfer
    {W : Type} (materials conclusion : W → Prop)
    (h : WaslFasl.EthicsDerivedConnections.C47.Counterexample materials conclusion) :
    ¬ WaslFasl.EthicsDerivedConnections.C47.TransferValid materials conclusion :=
  WaslFasl.EthicsDerivedConnections.C47.counterexample_refutes_transfer
    materials conclusion h

theorem hidden_transfer_requires_added_material
    {W : Type} (materials added conclusion : W → Prop)
    (valid : WaslFasl.EthicsDerivedConnections.C47.TransferValid
      (fun w => materials w ∧ added w) conclusion)
    {w : W} (hm : materials w) (hn : ¬ conclusion w) :
    ¬ added w :=
  WaslFasl.EthicsDerivedConnections.C47.added_material_must_exclude_counterexample
    materials added conclusion valid hm hn

end C47

namespace C48

theorem bare_sensory_occurrence_does_not_supply_external_warrant :
    ¬ WaslFasl.EthicsDerivedConnections.C48.BareAppearanceEntailsNaturalExternality :=
  WaslFasl.EthicsDerivedConnections.C48.bare_appearance_does_not_entail_natural_externality

theorem sensory_role_is_distinct_from_intellectual_appearance :
    WaslFasl.W32FullPremiseRepair.CognitiveRole.sensoryPreparation ≠
      WaslFasl.W32FullPremiseRepair.CognitiveRole.intellectualAppearance :=
  WaslFasl.EthicsDerivedConnections.C48.sensory_role_is_not_intellectual_appearance

theorem sensory_role_is_distinct_from_intellectual_alert :
    WaslFasl.W32FullPremiseRepair.CognitiveRole.sensoryPreparation ≠
      WaslFasl.W32FullPremiseRepair.CognitiveRole.intellectualAlert :=
  WaslFasl.EthicsDerivedConnections.C48.sensory_role_is_not_intellectual_alert

theorem sensory_occurrence_can_lack_discriminated_content :
    ∃ (sensePresent discriminatedMeaning : Bool → Prop),
      sensePresent true ∧ ¬ discriminatedMeaning true :=
  WaslFasl.EthicsDerivedConnections.C48.sensory_occurrence_alone_does_not_entail_discrimination

theorem sense_as_sense_has_no_complete_intellectual_source_role :
    (¬ WaslFasl.W32FullPremiseRepair.SenseConstitutesIntellectualAppearance) ∧
    (¬ WaslFasl.W32FullPremiseRepair.SenseAlertsIntellect) :=
  WaslFasl.W32FullPremiseRepair.w32_full_title

theorem justified_true_appearance_uses_a_prior_probative_reference
    {A : Type}
    (t : WaslFasl.W0FullPremiseRepair.TrueAppearanceJudgment A) :
    ∃ reference,
      t.prior reference t.judgment ∧
      ¬ t.prior t.judgment reference :=
  WaslFasl.EthicsDerivedConnections.C48.true_appearance_external_reference_uses_prior_criterion t

end C48

namespace C49

theorem bare_sensory_datum_does_not_entail_external_referent :
    ¬ WaslFasl.EthicsDerivedConnections.C48.BareAppearanceEntailsNaturalExternality :=
  WaslFasl.EthicsDerivedConnections.C48.bare_appearance_does_not_entail_natural_externality

theorem independent_material_changes_the_premise_set
    {W S A : Type} (sense : W → S) (added : W → A)
    {x y : W} (sameSense : sense x = sense y)
    (differentAdded : added x ≠ added y) :
    ¬ WaslFasl.EthicsDerivedConnections.C48.DeterminedBy sense added :=
  WaslFasl.EthicsDerivedConnections.C48.independent_material_refutes_determination
    sense added sameSense differentAdded

end C49

namespace C50

theorem operational_use_without_assent :
    ∃ m : WaslFasl.W35FullPremiseRepair.EmpiricalModel,
      m.practicallyUsable ∧ ¬ m.epistemicallyJustified :=
  WaslFasl.W35FullPremiseRepair.usable_model_with_suspended_justification

theorem practical_use_does_not_entail_warrant :
    ¬ WaslFasl.W35FullPremiseRepair.PracticalEntailsJustification :=
  WaslFasl.W35FullPremiseRepair.practical_use_does_not_entail_epistemic_justification

theorem practical_success_does_not_entail_truth :
    ¬ WaslFasl.W35FullPremiseRepair.SuccessEntailsTruth :=
  WaslFasl.W35FullPremiseRepair.practical_success_does_not_entail_theoretical_truth

theorem practical_sensory_use_boundary :
    (∃ m : WaslFasl.W35FullPremiseRepair.EmpiricalModel,
      m.practicallyUsable ∧ ¬ m.epistemicallyJustified) ∧
    (¬ WaslFasl.W35FullPremiseRepair.SuccessEntailsTruth) :=
  ⟨operational_use_without_assent, practical_success_does_not_entail_truth⟩

end C50

namespace C51

theorem empirical_model_can_be_usable_without_epistemic_justification :
    ∃ m : WaslFasl.W35FullPremiseRepair.EmpiricalModel,
      m.practicallyUsable ∧ ¬ m.epistemicallyJustified :=
  WaslFasl.W35FullPremiseRepair.usable_model_with_suspended_justification

theorem empirical_success_does_not_entail_theoretical_truth :
    ¬ WaslFasl.W35FullPremiseRepair.SuccessEntailsTruth :=
  WaslFasl.W35FullPremiseRepair.practical_success_does_not_entail_theoretical_truth

theorem empirical_science_instrumental_boundary :
    (∃ m : WaslFasl.W35FullPremiseRepair.EmpiricalModel,
      m.practicallyUsable ∧ ¬ m.epistemicallyJustified) ∧
    (¬ WaslFasl.W35FullPremiseRepair.SuccessEntailsTruth) :=
  ⟨empirical_model_can_be_usable_without_epistemic_justification,
    empirical_success_does_not_entail_theoretical_truth⟩

end C51

namespace C52

/-- A constitutive distinguisher in this connection is a predicate whose
subject is the judgment center itself and which discriminates the two centers
in that same subject-domain.  This is an individuation condition and does not
assert a prior causal ground. -/
def CenterConstitutiveDistinguisher
    {Center : Type} (P : Center → Prop) (a b : Center) : Prop :=
  P a ∧ ¬ P b

theorem numerical_distinction_requires_center_constitutive_distinguisher
    {Center : Type} {a b : Center} (different : a ≠ b) :
    ∃ P : Center → Prop, CenterConstitutiveDistinguisher P a b := by
  have absent : ¬ (fun x : Center => x = a) b := by
    intro same
    exact different same.symm
  exact WaslFasl.ConnectionsElevenThirteenRepair.specialization_supplies_a_distinguisher
    (fun x : Center => x = a) rfl absent

def PullbackMarker
    {Center External : Type}
    (bridge : Center → External) (marker : External → Prop) :
    Center → Prop :=
  fun center => marker (bridge center)

theorem external_marker_distinguishes_centers_only_through_center_predicate
    {Center External : Type}
    (bridge : Center → External) (marker : External → Prop)
    {a b : Center}
    (present : marker (bridge a))
    (absent : ¬ marker (bridge b)) :
    CenterConstitutiveDistinguisher
      (PullbackMarker bridge marker) a b :=
  ⟨present, absent⟩

theorem same_center_has_no_constitutive_distinguisher
    {Center : Type} {a b : Center} (same : a = b) :
    ¬ ∃ P : Center → Prop, CenterConstitutiveDistinguisher P a b := by
  rintro ⟨P, present, absent⟩
  exact absent (same ▸ present)

end C52

namespace C53

inductive EvidenceRoute
  | direct
  | rational
  | sensory
  | mixed
  deriving DecidableEq

inductive EvidenceMaterialKind
  | sensory
  | nonSensory
  deriving DecidableEq

structure MediatedEvidence where
  first : EvidenceMaterialKind
  rest : List EvidenceMaterialKind

def HasSensory (e : MediatedEvidence) : Prop :=
  e.first = .sensory ∨ .sensory ∈ e.rest

def HasNonSensory (e : MediatedEvidence) : Prop :=
  e.first = .nonSensory ∨ .nonSensory ∈ e.rest

inductive EvidenceInput
  | direct
  | mediated (evidence : MediatedEvidence)

def Classifies : EvidenceInput → EvidenceRoute → Prop
  | .direct, .direct => True
  | .direct, _ => False
  | .mediated _, .direct => False
  | .mediated e, .rational => ¬ HasSensory e ∧ HasNonSensory e
  | .mediated e, .sensory => HasSensory e ∧ ¬ HasNonSensory e
  | .mediated e, .mixed => HasSensory e ∧ HasNonSensory e

theorem mediated_evidence_has_a_material_kind
    (e : MediatedEvidence) :
    HasSensory e ∨ HasNonSensory e := by
  cases h : e.first with
  | sensory =>
      exact Or.inl (Or.inl h)
  | nonSensory =>
      exact Or.inr (Or.inl h)

theorem mediated_route_is_exhaustively_classified
    (e : MediatedEvidence) :
    ∃ r, Classifies (.mediated e) r := by
  by_cases hs : HasSensory e
  · by_cases hn : HasNonSensory e
    · exact ⟨.mixed, hs, hn⟩
    · exact ⟨.sensory, hs, hn⟩
  · have hn : HasNonSensory e := by
      rcases mediated_evidence_has_a_material_kind e with hs' | hn'
      · exact False.elim (hs hs')
      · exact hn'
    exact ⟨.rational, hs, hn⟩

theorem evidence_routes_are_exhaustive
    (input : EvidenceInput) :
    ∃ r, Classifies input r := by
  cases input with
  | direct =>
      exact ⟨.direct, True.intro⟩
  | mediated evidence =>
      exact mediated_route_is_exhaustively_classified evidence

theorem no_fifth_route (r : EvidenceRoute) :
    r = .direct ∨ r = .rational ∨ r = .sensory ∨ r = .mixed := by
  cases r with
  | direct =>
      exact Or.inl rfl
  | rational =>
      exact Or.inr (Or.inl rfl)
  | sensory =>
      exact Or.inr (Or.inr (Or.inl rfl))
  | mixed =>
      exact Or.inr (Or.inr (Or.inr rfl))

end C53

namespace C54

theorem direct_presence_does_not_entail_distinct_center :
    ¬ (∀ (Center : Type) (direct : Center → Center → Prop)
      (subject object : Center), direct subject object → subject ≠ object) :=
  WaslFasl.EthicsDerivedConnections.C49.direct_presentation_alone_does_not_entail_numerical_otherness

theorem one_center_model_realizes_direct_presence :
    ∃ (Center : Type) (direct : Center → Center → Prop) (subject object : Center),
      direct subject object ∧ subject = object := by
  exact ⟨Unit, fun _ _ => True, (), (), True.intro, rfl⟩

end C54

namespace C55

theorem mind_concept_does_not_entail_plurality :
    ∃ (Mind : Type), Nonempty Mind ∧ ¬ ∃ a b : Mind, a ≠ b :=
  WaslFasl.EthicsDerivedConnections.C49.mind_concept_alone_does_not_force_plurality

theorem single_center_model_satisfies_mind_concept :
    ∃ (Mind : Type), Nonempty Mind ∧ ∀ a b : Mind, a = b := by
  exact ⟨Unit, ⟨()⟩, fun _ _ => Subsingleton.elim _ _⟩

theorem one_instantiated_mind_concept_does_not_force_second_instance :
    ¬ (∀ (Mind : Type), Nonempty Mind → ∃ a b : Mind, a ≠ b) := by
  intro forces
  obtain ⟨a, b, different⟩ := forces Unit ⟨()⟩
  exact different (Subsingleton.elim a b)

end C55

#print axioms C47.judgment_ranks_are_pairwise_distinct
#print axioms C47.counterexample_refutes_unlicensed_transfer
#print axioms C47.hidden_transfer_requires_added_material
#print axioms C48.bare_sensory_occurrence_does_not_supply_external_warrant
#print axioms C48.sensory_occurrence_can_lack_discriminated_content
#print axioms C48.sense_as_sense_has_no_complete_intellectual_source_role
#print axioms C48.justified_true_appearance_uses_a_prior_probative_reference
#print axioms C49.bare_sensory_datum_does_not_entail_external_referent
#print axioms C49.independent_material_changes_the_premise_set
#print axioms C50.operational_use_without_assent
#print axioms C50.practical_use_does_not_entail_warrant
#print axioms C50.practical_success_does_not_entail_truth
#print axioms C50.practical_sensory_use_boundary
#print axioms C51.empirical_model_can_be_usable_without_epistemic_justification
#print axioms C51.empirical_success_does_not_entail_theoretical_truth
#print axioms C51.empirical_science_instrumental_boundary
#print axioms C52.numerical_distinction_requires_center_constitutive_distinguisher
#print axioms C52.external_marker_distinguishes_centers_only_through_center_predicate
#print axioms C52.same_center_has_no_constitutive_distinguisher
#print axioms C53.mediated_evidence_has_a_material_kind
#print axioms C53.mediated_route_is_exhaustively_classified
#print axioms C53.evidence_routes_are_exhaustive
#print axioms C53.no_fifth_route
#print axioms C54.direct_presence_does_not_entail_distinct_center
#print axioms C54.one_center_model_realizes_direct_presence
#print axioms C55.mind_concept_does_not_entail_plurality
#print axioms C55.single_center_model_satisfies_mind_concept
#print axioms C55.one_instantiated_mind_concept_does_not_force_second_instance

end WaslFasl.ChapterFour47To55
