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

structure SensoryEpistemicFrame (World Judgment : Type) where
  sensory : World → Prop
  discriminates : World → Judgment → Prop
  warrants : World → Judgment → Prop
  warrantNeedsDiscrimination :
    ∀ world judgment, warrants world judgment → discriminates world judgment

def SensoryAloneSuffices
    {World Judgment : Type}
    (frame : SensoryEpistemicFrame World Judgment) : Prop :=
  ∀ world judgment, frame.sensory world → frame.warrants world judgment

theorem sensory_alone_is_not_a_sufficient_source_of_warrant
    {World Judgment : Type}
    (frame : SensoryEpistemicFrame World Judgment)
    (world : World) (judgment : Judgment)
    (sensePresent : frame.sensory world)
    (notDiscriminated : ¬ frame.discriminates world judgment) :
    ¬ SensoryAloneSuffices frame := by
  intro sufficient
  exact notDiscriminated
    (frame.warrantNeedsDiscrimination world judgment
      (sufficient world judgment sensePresent))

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

theorem justified_true_appearance_uses_a_prior_probative_reference
    {A : Type}
    (t : WaslFasl.W0FullPremiseRepair.TrueAppearanceJudgment A) :
    ∃ reference,
      t.prior reference t.judgment ∧
      ¬ t.prior t.judgment reference :=
  WaslFasl.EthicsDerivedConnections.C48.true_appearance_external_reference_uses_prior_criterion t

theorem sense_as_sense_has_no_complete_intellectual_source_role :
    (¬ WaslFasl.W32FullPremiseRepair.SenseConstitutesIntellectualAppearance) ∧
    (¬ WaslFasl.W32FullPremiseRepair.SenseAlertsIntellect) :=
  WaslFasl.W32FullPremiseRepair.w32_full_title

theorem sense_as_sense_is_not_sufficient_for_warrant
    {World Judgment : Type}
    (frame : SensoryEpistemicFrame World Judgment)
    (world : World) (judgment : Judgment)
    (sensePresent : frame.sensory world)
    (notDiscriminated : ¬ frame.discriminates world judgment) :
    ¬ SensoryAloneSuffices frame :=
  sensory_alone_is_not_a_sufficient_source_of_warrant
    frame world judgment sensePresent notDiscriminated


def BareSensoryAt
    {World Judgment : Type}
    (frame : SensoryEpistemicFrame World Judgment)
    (world : World) : Prop :=
  frame.sensory world ∧
  ∀ judgment : Judgment, ¬ frame.discriminates world judgment

theorem bare_sense_grants_no_warrant
    {World Judgment : Type}
    (frame : SensoryEpistemicFrame World Judgment)
    (world : World)
    (bare : BareSensoryAt frame world) :
    ∀ judgment : Judgment, ¬ frame.warrants world judgment := by
  intro judgment warrant
  exact (bare.2 judgment)
    (frame.warrantNeedsDiscrimination world judgment warrant)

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

theorem sensory_material_and_success_are_not_sufficient_for_disclosive_status :
    (¬ WaslFasl.W35FullPremiseRepair.PracticalEntailsJustification) ∧
    (¬ WaslFasl.W35FullPremiseRepair.SuccessEntailsTruth) :=
  ⟨WaslFasl.W35FullPremiseRepair.practical_use_does_not_entail_epistemic_justification,
    empirical_success_does_not_entail_theoretical_truth⟩


theorem usable_successful_model_can_lack_disclosive_status :
    ∃ m : WaslFasl.W35FullPremiseRepair.EmpiricalModel,
      m.practicallyUsable ∧
      m.practicallySuccessful ∧
      ¬ m.epistemicallyJustified ∧
      ¬ m.theoreticallyTrue := by
  exact ⟨⟨True, False, True, False⟩,
    True.intro, True.intro, id, id⟩

end C51

namespace C52

def CenterDistinguisher
    {Center : Type} (P : Center → Prop) (a b : Center) : Prop :=
  P a ∧ ¬ P b

theorem center_distinction_supplies_same_domain_distinguisher
    {Center : Type} (occurs : Center → Prop) {a b : Center}
    (present : occurs a) (absent : ¬ occurs b) :
    ∃ P : Center → Prop, CenterDistinguisher P a b := by
  obtain ⟨P, hPa, hPb⟩ :=
    WaslFasl.ConnectionsElevenThirteenRepair.specialization_supplies_a_distinguisher
      occurs present absent
  exact ⟨P, hPa, hPb⟩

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
    CenterDistinguisher (PullbackMarker bridge marker) a b :=
  ⟨present, absent⟩

theorem same_center_has_no_center_distinguisher
    {Center : Type} {a b : Center}
    (same : a = b) :
    ¬ ∃ P : Center → Prop, CenterDistinguisher P a b := by
  rintro ⟨P, present, absent⟩
  exact absent (same ▸ present)


abbrev CenterConstitutiveDistinguisher
    {Center : Type} (P : Center → Prop) (a b : Center) : Prop :=
  CenterDistinguisher P a b

theorem numerical_distinction_requires_center_constitutive_distinguisher
    {Center : Type} {a b : Center}
    (different : a ≠ b) :
    ∃ P : Center → Prop,
      CenterConstitutiveDistinguisher P a b := by
  have absent : ¬ (fun x : Center => x = a) b := by
    intro same
    exact different same.symm
  exact center_distinction_supplies_same_domain_distinguisher
    (fun x : Center => x = a) rfl absent

end C52

namespace C53

inductive EvidenceRoute
  | direct
  | rational
  | sensory
  | mixed
  deriving DecidableEq

structure EvidenceProfile where
  hasSensory : Bool
  hasNonSensory : Bool

def Classifies (p : EvidenceProfile) : EvidenceRoute → Prop
  | .direct => p.hasSensory = false ∧ p.hasNonSensory = false
  | .rational => p.hasSensory = false ∧ p.hasNonSensory = true
  | .sensory => p.hasSensory = true ∧ p.hasNonSensory = false
  | .mixed => p.hasSensory = true ∧ p.hasNonSensory = true

theorem evidence_routes_are_exhaustive
    (p : EvidenceProfile) :
    ∃ r, Classifies p r := by
  cases hs : p.hasSensory with
  | false =>
      cases hn : p.hasNonSensory with
      | false =>
          exact ⟨.direct, hs, hn⟩
      | true =>
          exact ⟨.rational, hs, hn⟩
  | true =>
      cases hn : p.hasNonSensory with
      | false =>
          exact ⟨.sensory, hs, hn⟩
      | true =>
          exact ⟨.mixed, hs, hn⟩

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
#print axioms C48.sensory_alone_is_not_a_sufficient_source_of_warrant
#print axioms C48.sensory_occurrence_can_lack_discriminated_content
#print axioms C48.sensory_role_is_distinct_from_intellectual_alert
#print axioms C48.justified_true_appearance_uses_a_prior_probative_reference
#print axioms C48.sense_as_sense_has_no_complete_intellectual_source_role
#print axioms C48.sense_as_sense_is_not_sufficient_for_warrant
#print axioms C48.bare_sense_grants_no_warrant
#print axioms C49.bare_sensory_datum_does_not_entail_external_referent
#print axioms C49.independent_material_changes_the_premise_set
#print axioms C50.operational_use_without_assent
#print axioms C50.practical_use_does_not_entail_warrant
#print axioms C50.practical_success_does_not_entail_truth
#print axioms C50.practical_sensory_use_boundary
#print axioms C51.empirical_model_can_be_usable_without_epistemic_justification
#print axioms C51.empirical_success_does_not_entail_theoretical_truth
#print axioms C51.empirical_science_instrumental_boundary
#print axioms C51.sensory_material_and_success_are_not_sufficient_for_disclosive_status
#print axioms C51.usable_successful_model_can_lack_disclosive_status
#print axioms C52.center_distinction_supplies_same_domain_distinguisher
#print axioms C52.external_marker_distinguishes_centers_only_through_center_predicate
#print axioms C52.same_center_has_no_center_distinguisher
#print axioms C52.numerical_distinction_requires_center_constitutive_distinguisher
#print axioms C53.evidence_routes_are_exhaustive
#print axioms C53.no_fifth_route
#print axioms C54.direct_presence_does_not_entail_distinct_center
#print axioms C54.one_center_model_realizes_direct_presence
#print axioms C55.mind_concept_does_not_entail_plurality
#print axioms C55.single_center_model_satisfies_mind_concept
#print axioms C55.one_instantiated_mind_concept_does_not_force_second_instance

end WaslFasl.ChapterFour47To55
