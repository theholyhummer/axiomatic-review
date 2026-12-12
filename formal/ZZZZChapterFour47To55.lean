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

def SensoryAloneSuffices
    {World Judgment : Type}
    (frame : SensoryEpistemicFrame World Judgment) : Prop :=
  ∀ world judgment, frame.sensory world → frame.warrants world judgment

theorem sensory_alone_is_not_a_sufficient_source_of_warrant
    {World Judgment : Type}
    (frame : SensoryEpistemicFrame World Judgment)
    (warrantNeedsDiscrimination :
      ∀ world judgment, frame.warrants world judgment →
        frame.discriminates world judgment)
    (world : World) (judgment : Judgment)
    (sensePresent : frame.sensory world)
    (notDiscriminated : ¬ frame.discriminates world judgment) :
    ¬ SensoryAloneSuffices frame := by
  intro sufficient
  exact notDiscriminated
    (warrantNeedsDiscrimination world judgment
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
    (warrantNeedsDiscrimination :
      ∀ world judgment, frame.warrants world judgment →
        frame.discriminates world judgment)
    (world : World) (judgment : Judgment)
    (sensePresent : frame.sensory world)
    (notDiscriminated : ¬ frame.discriminates world judgment) :
    ¬ SensoryAloneSuffices frame :=
  sensory_alone_is_not_a_sufficient_source_of_warrant
    frame warrantNeedsDiscrimination world judgment
    sensePresent notDiscriminated

/-- Pointwise source exclusion. The two bridges are the prior requirement
of a correcting discrimination for warrant and the prior cognitive-role
partition; neither asserts the conclusion about sensory warrant. -/
theorem no_judgment_is_warranted_by_sensory_role_alone
    {Judgment : Type}
    (warrantBy discriminatesBy :
      Judgment → WaslFasl.W32FullPremiseRepair.CognitiveRole → Prop)
    (needsDiscrimination : ∀ j r, warrantBy j r → discriminatesBy j r)
    (discriminationIsIntellectual : ∀ j r, discriminatesBy j r →
      r = .intellectualAppearance ∨ r = .intellectualAlert) :
    ∀ j, ¬ warrantBy j .sensoryPreparation := by
  intro j warrant
  have hd := needsDiscrimination j .sensoryPreparation warrant
  rcases discriminationIsIntellectual j .sensoryPreparation hd with ha | hb
  · exact sensory_role_is_distinct_from_intellectual_appearance ha
  · exact sensory_role_is_distinct_from_intellectual_alert hb

open WaslFasl.ChapterOne.PropositionZero

/-- These are actual operations, not names for possible sources of truth.
A report has its own data and occurrence conditions in Proposition Zero. -/
inductive CorrectiveOperation (Token Meaning Respect : Type)
  | preparation (datum : WaslFasl.W32FullPremiseRepair.SensoryDatum Token)
  | assessment (report : Report Meaning Respect)

def operationRole {Token Meaning Respect : Type}
    (o : CorrectiveOperation Token Meaning Respect) :
    WaslFasl.W32FullPremiseRepair.CognitiveRole :=
  match o with
  | .preparation d => WaslFasl.W32FullPremiseRepair.sensoryRole d
  | .assessment j =>
      WaslFasl.W32FullPremiseRepair.intellectualAppearanceRole
        { meaning := j.subject.meaning }

def actualCorrectiveOperation {Token Meaning Respect : Type}
    (g : Grounds Meaning Respect)
    (o : CorrectiveOperation Token Meaning Respect) : Prop :=
  match o with
  | .preparation d => WaslFasl.W32FullPremiseRepair.SensoryAsSense d
  | .assessment j => TruthJudgment g j

/-- Apply the positive prior condition for an actual attribution of truth.
The independent criterion is a separate reference, not the sensory token
or the act of attribution merely as an occurrence. -/
theorem actual_criterion_assessment_has_intellectual_operation
    {Token Meaning Respect A : Type}
    (g : Grounds Meaning Respect) (j : Report Meaning Respect)
    (actual : TruthJudgment g j)
    (t : WaslFasl.W0FullPremiseRepair.TrueAppearanceJudgment A) :
    ∃ o : CorrectiveOperation Token Meaning Respect,
      actualCorrectiveOperation g o ∧
      operationRole o = .intellectualAppearance ∧
      UsesIntellect g j ∧
      ∃ reference, t.prior reference t.judgment ∧
        ¬ t.prior t.judgment reference := by
  refine ⟨.assessment j, actual, rfl, ?_, ?_⟩
  · exact (truth_report_requires_rational_act_and_mental_presence g j actual).1
  · exact justified_true_appearance_uses_a_prior_probative_reference t

/-- No complete list of the working operations in an actual assessment can
consist wholly of sensory preparations. The assessment is required to be
present in the list; this is the coverage condition for a complete list,
not an assumption that its role is intellectual. -/
theorem bare_sensory_operations_cannot_complete_a_criterion_assessment
    {Token Meaning Respect : Type}
    (g : Grounds Meaning Respect) (j : Report Meaning Respect)
    (actual : TruthJudgment g j)
    (ops : List (CorrectiveOperation Token Meaning Respect))
    (complete : CorrectiveOperation.assessment j ∈ ops) :
    ¬ (∀ o, o ∈ ops →
      operationRole o = .sensoryPreparation) := by
  intro sensory
  have role := sensory (.assessment j) complete
  have _active := (truth_report_requires_rational_act_and_mental_presence g j actual).1
  have distinct : operationRole
      (CorrectiveOperation.assessment j : CorrectiveOperation Token Meaning Respect)
      ≠ .sensoryPreparation :=
    fun h => sensory_role_is_distinct_from_intellectual_appearance h.symm
  exact distinct role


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


/-- The operational and theoretical predicates are computed from one
scenario, rather than assigned independently as propositional fields. -/
structure SensoryOperationalScenario where
  World : Type
  Token : Type
  Action : Type
  actual : World
  observation : World → WaslFasl.W32FullPremiseRepair.SensoryDatum Token
  policy : WaslFasl.W32FullPremiseRepair.SensoryDatum Token → Action
  response : World → Action
  theoreticalReport : World → Prop

def SensoryInputIsOperationallyUsed
    (s : SensoryOperationalScenario) : Prop :=
  ∃ other : s.World,
    s.policy (s.observation s.actual) ≠ s.policy (s.observation other)

def SensoryOperationalScenario.model
    (s : SensoryOperationalScenario) :
    WaslFasl.W35FullPremiseRepair.EmpiricalModel :=
  { practicallyUsable := SensoryInputIsOperationallyUsed s
    practicallySuccessful := ∀ w, s.policy (s.observation w) = s.response w
    epistemicallyJustified := ∀ w,
      s.observation w = s.observation s.actual →
      s.response w = s.response s.actual → s.theoreticalReport w
    theoreticallyTrue := s.theoreticalReport s.actual }

def sharedObservationScenario : SensoryOperationalScenario :=
  { World := Bool × Bool
    Token := Bool
    Action := Bool
    actual := (false, false)
    observation := fun w => ⟨w.1⟩
    policy := fun d => d.token
    response := fun w => w.1
    theoreticalReport := fun w => w.2 = true }

theorem actual_sensory_input_changes_the_operational_result :
    SensoryInputIsOperationallyUsed sharedObservationScenario := by
  refine ⟨(true, false), ?_⟩
  change false ≠ true
  decide

theorem the_same_observation_rule_succeeds_on_every_world :
    sharedObservationScenario.model.practicallySuccessful := by
  intro w
  rfl

theorem actual_theoretical_report_is_not_true :
    ¬ sharedObservationScenario.model.theoreticallyTrue := by
  change ¬ (false = true)
  decide

theorem actual_observation_and_response_do_not_warrant_report :
    ¬ sharedObservationScenario.model.epistemicallyJustified := by
  intro warranted
  exact actual_theoretical_report_is_not_true
    (warranted sharedObservationScenario.actual rfl rfl)

theorem same_sensory_operation_allows_opposite_theoretical_truth :
    ∃ w : sharedObservationScenario.World,
      sharedObservationScenario.observation w =
        sharedObservationScenario.observation sharedObservationScenario.actual ∧
      sharedObservationScenario.response w =
        sharedObservationScenario.response sharedObservationScenario.actual ∧
      sharedObservationScenario.theoreticalReport w ∧
      ¬ sharedObservationScenario.theoreticalReport sharedObservationScenario.actual := by
  exact ⟨(false, true), rfl, rfl, rfl,
    actual_theoretical_report_is_not_true⟩

theorem sensory_datum_can_be_operationally_used_without_epistemic_warrant :
    ∃ s : SensoryOperationalScenario,
      SensoryInputIsOperationallyUsed s ∧
      s.model.practicallyUsable ∧
      ¬ s.model.epistemicallyJustified := by
  exact ⟨sharedObservationScenario,
    actual_sensory_input_changes_the_operational_result,
    actual_sensory_input_changes_the_operational_result,
    actual_observation_and_response_do_not_warrant_report⟩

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


theorem sensory_operation_and_practical_success_can_lack_disclosive_status :
    ∃ s : C50.SensoryOperationalScenario,
      C50.SensoryInputIsOperationallyUsed s ∧
      s.model.practicallyUsable ∧
      s.model.practicallySuccessful ∧
      ¬ s.model.epistemicallyJustified ∧
      ¬ s.model.theoreticallyTrue := by
  exact ⟨C50.sharedObservationScenario,
    C50.actual_sensory_input_changes_the_operational_result,
    C50.actual_sensory_input_changes_the_operational_result,
    C50.the_same_observation_rule_succeeds_on_every_world,
    C50.actual_observation_and_response_do_not_warrant_report,
    C50.actual_theoretical_report_is_not_true⟩

theorem same_successful_sensory_trace_does_not_decide_theoretical_truth :
    ∃ w : C50.sharedObservationScenario.World,
      C50.sharedObservationScenario.observation w =
        C50.sharedObservationScenario.observation C50.sharedObservationScenario.actual ∧
      C50.sharedObservationScenario.response w =
        C50.sharedObservationScenario.response C50.sharedObservationScenario.actual ∧
      C50.sharedObservationScenario.theoreticalReport w ∧
      ¬ C50.sharedObservationScenario.theoreticalReport C50.sharedObservationScenario.actual :=
  C50.same_sensory_operation_allows_opposite_theoretical_truth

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

def listHasSensory : List EvidenceMaterialKind → Bool
  | [] => false
  | .sensory :: _ => true
  | .nonSensory :: xs => listHasSensory xs

def listHasNonSensory : List EvidenceMaterialKind → Bool
  | [] => false
  | .nonSensory :: _ => true
  | .sensory :: xs => listHasNonSensory xs

def hasSensory (e : MediatedEvidence) : Bool :=
  match e.first with
  | .sensory => true
  | .nonSensory => listHasSensory e.rest

def hasNonSensory (e : MediatedEvidence) : Bool :=
  match e.first with
  | .nonSensory => true
  | .sensory => listHasNonSensory e.rest

inductive EvidenceInput
  | direct
  | mediated (evidence : MediatedEvidence)

def Classifies : EvidenceInput → EvidenceRoute → Prop
  | .direct, .direct => True
  | .direct, _ => False
  | .mediated _, .direct => False
  | .mediated e, .rational =>
      hasSensory e = false ∧ hasNonSensory e = true
  | .mediated e, .sensory =>
      hasSensory e = true ∧ hasNonSensory e = false
  | .mediated e, .mixed =>
      hasSensory e = true ∧ hasNonSensory e = true

theorem mediated_evidence_has_a_material_kind
    (e : MediatedEvidence) :
    hasSensory e = true ∨ hasNonSensory e = true := by
  cases hf : e.first with
  | sensory =>
      left
      unfold hasSensory
      rw [hf]
  | nonSensory =>
      right
      unfold hasNonSensory
      rw [hf]

theorem mediated_route_is_exhaustively_classified
    (e : MediatedEvidence) :
    ∃ r, Classifies (.mediated e) r := by
  cases hs : hasSensory e with
  | false =>
      have hn : hasNonSensory e = true := by
        rcases mediated_evidence_has_a_material_kind e with hst | hnt
        · exact False.elim (Bool.noConfusion (hs.symm.trans hst))
        · exact hnt
      exact ⟨.rational, hs, hn⟩
  | true =>
      cases hn : hasNonSensory e with
      | false =>
          exact ⟨.sensory, hs, hn⟩
      | true =>
          exact ⟨.mixed, hs, hn⟩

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
  | direct => exact Or.inl rfl
  | rational => exact Or.inr (Or.inl rfl)
  | sensory => exact Or.inr (Or.inr (Or.inl rfl))
  | mixed => exact Or.inr (Or.inr (Or.inr rfl))

end C53

namespace C54

open WaslFasl.ChapterOne.PropositionZero

/-- One actual judgment, with the same report and ground types used in
Proposition Zero. Meaning is a center in this realization. -/
def selfReport : Report Unit Unit :=
  { subject := { meaning := (), form := .mentalComposite }
    content := .truth
    respect := ()
    polarity := .affirmation }

def selfGrounds : Grounds Unit Unit :=
  { occurs := fun j => j = selfReport
    taken := fun q r => q = selfReport.subject ∧ r = selfReport.respect
    present := fun q r => q = selfReport.subject ∧ r = selfReport.respect
    aptForJudgment := fun q r => q = selfReport.subject ∧ r = selfReport.respect
    conceivable := fun q r => q = selfReport.subject ∧ r = selfReport.respect
    takesSubject := by
      intro j h
      change j = selfReport at h
      cases h
      exact ⟨rfl, rfl⟩
    disclosesSubject := by
      intro q r h
      exact ⟨h, h, h⟩ }

def selfBearer (_ : Report Unit Unit) : Unit := ()

theorem self_report_realizes_prior_judgment_semantics :
    TruthJudgment selfGrounds selfReport ∧
    UsesIntellect selfGrounds selfReport ∧
    MentalPresence selfGrounds selfReport.subject selfReport.respect ∧
    Appears selfGrounds selfReport.subject selfReport.respect ∧
    JudgingRelation selfGrounds selfReport.subject selfReport.content selfReport.respect := by
  have h : TruthJudgment selfGrounds selfReport := ⟨rfl, rfl⟩
  have sem := truth_report_requires_rational_act_and_mental_presence
    selfGrounds selfReport h
  exact ⟨h, sem.1, sem.2.1, sem.2.2,
    (actual_judging_relation selfGrounds selfReport h.1).2⟩

/-- A realization of presence in the same act and respect as the prior
judgment. Directness is separately given as a positive relation; the
judgment theorems do not infer directness from conceptual presence. -/
def RealizedPresence {Center : Type}
    (g : Grounds Center Unit) (bearer : Report Center Unit → Center)
    (direct : Center → Center → Prop) (a b : Center) : Prop :=
  ∃ j : Report Center Unit,
    TruthJudgment g j ∧ UsesIntellect g j ∧
    MentalPresence g j.subject j.respect ∧
    Appears g j.subject j.respect ∧
    JudgingRelation g j.subject j.content j.respect ∧
    bearer j = a ∧ j.subject.meaning = b ∧ direct a b

def selfDirect (a b : Unit) : Prop :=
  a = selfBearer selfReport ∧ b = selfReport.subject.meaning

theorem one_center_realizes_presence_with_prior_judgment :
    RealizedPresence selfGrounds selfBearer selfDirect () () := by
  have h := self_report_realizes_prior_judgment_semantics
  exact ⟨selfReport, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
    rfl, rfl, rfl, rfl⟩

theorem realized_presence_does_not_force_numerical_otherness :
    ¬ (∀ (Center : Type) (g : Grounds Center Unit)
      (bearer : Report Center Unit → Center) (direct : Center → Center → Prop)
      (a b : Center), RealizedPresence g bearer direct a b → a ≠ b) := by
  intro entails
  exact (entails Unit selfGrounds selfBearer selfDirect () ()
    one_center_realizes_presence_with_prior_judgment) rfl

theorem direct_presence_does_not_entail_distinct_center :
    ¬ (∀ (Center : Type) (direct : Center → Center → Prop)
      (subject object : Center), direct subject object → subject ≠ object) :=
  WaslFasl.EthicsDerivedConnections.C49.direct_presentation_alone_does_not_entail_numerical_otherness

theorem one_center_model_realizes_direct_presence :
    ∃ (Center : Type) (direct : Center → Center → Prop) (subject object : Center),
      direct subject object ∧ subject = object := by
  exact ⟨Unit, fun _ _ => True, (), (), True.intro, rfl⟩

open WaslFasl.MentalRelation

/-- A direct presentation registers an already realized term in one
taking, with the actual act and respect as its coordinates. The term is
not inferred from a second term by a rule. A separate positive actual
report supplies the bearer, so a bare title is insufficient. -/
def DirectlyRegisters {Act Center Respect : Type}
    (taking : Taking Act Center Respect) (c : Center) : Prop :=
  taking.presentation = .isolated c

theorem registered_term_appears_in_its_own_taking
    {Act Center Respect : Type}
    (taking : Taking Act Center Respect) (c : Center)
    (registration : DirectlyRegisters taking c) :
    AppearsInTaking taking c :=
  Or.inl registration

def actualSelfTaking : Taking (Report Unit Unit) Unit Unit :=
  { act := selfReport
    respect := selfReport.respect
    presentation := .isolated (selfBearer selfReport) }

theorem self_taking_directly_registers_its_actual_bearer :
    DirectlyRegisters actualSelfTaking (selfBearer selfReport) ∧
    AppearsInTaking actualSelfTaking (selfBearer selfReport) ∧
    TruthJudgment selfGrounds actualSelfTaking.act ∧
    UsesIntellect selfGrounds actualSelfTaking.act ∧
    MentalPresence selfGrounds actualSelfTaking.act.subject actualSelfTaking.respect ∧
    Appears selfGrounds actualSelfTaking.act.subject actualSelfTaking.respect ∧
    JudgingRelation selfGrounds actualSelfTaking.act.subject
      actualSelfTaking.act.content actualSelfTaking.respect := by
  have h := self_report_realizes_prior_judgment_semantics
  exact ⟨rfl, registered_term_appears_in_its_own_taking
    actualSelfTaking (selfBearer selfReport) rfl,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- The presented term and the bearer are linked to the same actual act,
not inferred to be externally identical from resemblance of concepts.
This witness uses Q0's actual judgment and Q0.5's positive presentation.
It refutes entailment of numerical plurality from that evidence alone. -/
def DirectCenterRegistration {Center : Type}
    (g : Grounds Center Unit) (bearer : Report Center Unit → Center)
    (taking : Taking (Report Center Unit) Center Unit) (c : Center) : Prop :=
  DirectlyRegisters taking c ∧
  AppearsInTaking taking c ∧
  TruthJudgment g taking.act ∧
  UsesIntellect g taking.act ∧
  MentalPresence g taking.act.subject taking.respect ∧
  Appears g taking.act.subject taking.respect ∧
  JudgingRelation g taking.act.subject taking.act.content taking.respect ∧
  (∃ j, TruthJudgment g j ∧ bearer j = c)

theorem direct_registration_of_actual_center_does_not_force_otherness :
    ¬ (∀ (Center : Type) (g : Grounds Center Unit)
      (bearer : Report Center Unit → Center)
      (taking : Taking (Report Center Unit) Center Unit) (c : Center),
      DirectCenterRegistration g bearer taking c →
      c ≠ bearer taking.act) := by
  intro entails
  have h := self_taking_directly_registers_its_actual_bearer
  have direct : DirectCenterRegistration selfGrounds selfBearer actualSelfTaking
      (selfBearer selfReport) :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2, selfReport,
      self_report_realizes_prior_judgment_semantics.1, rfl⟩
  exact (entails Unit selfGrounds selfBearer actualSelfTaking
    (selfBearer selfReport) direct) rfl

theorem single_actual_bearer_has_direct_positive_evidence :
    ∃ (taking : Taking (Report Unit Unit) Unit Unit),
      DirectCenterRegistration selfGrounds selfBearer taking () := by
  have h := self_taking_directly_registers_its_actual_bearer
  exact ⟨actualSelfTaking, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
    selfReport, self_report_realizes_prior_judgment_semantics.1, rfl⟩


end C54

namespace C55

open WaslFasl.ChapterOne.PropositionZero

/-- A center must actually bear a report with the prior rational and
presence requirements, rather than merely inhabit an arbitrary type. -/
def ActualJudgmentCenter {Center : Type}
    (g : Grounds Center Unit) (bearer : Report Center Unit → Center)
    (c : Center) : Prop :=
  ∃ j : Report Center Unit, bearer j = c ∧ TruthJudgment g j ∧
    UsesIntellect g j ∧ MentalPresence g j.subject j.respect ∧
    Appears g j.subject j.respect ∧
    JudgingRelation g j.subject j.content j.respect

theorem singleton_realizes_actual_judgment_center :
    ActualJudgmentCenter C54.selfGrounds C54.selfBearer () := by
  have h := C54.self_report_realizes_prior_judgment_semantics
  exact ⟨C54.selfReport, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem actual_judgment_center_concept_does_not_force_second_bearer :
    ¬ (∀ (Center : Type) (g : Grounds Center Unit)
      (bearer : Report Center Unit → Center) (c : Center),
      ActualJudgmentCenter g bearer c →
      ∃ d, ActualJudgmentCenter g bearer d ∧ d ≠ c) := by
  intro entails
  obtain ⟨d, _, different⟩ :=
    entails Unit C54.selfGrounds C54.selfBearer ()
      singleton_realizes_actual_judgment_center
  exact different (Subsingleton.elim d ())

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
#print axioms C49.bare_sensory_datum_does_not_entail_external_referent
#print axioms C49.independent_material_changes_the_premise_set
#print axioms C50.operational_use_without_assent
#print axioms C50.practical_use_does_not_entail_warrant
#print axioms C50.practical_success_does_not_entail_truth
#print axioms C50.practical_sensory_use_boundary
#print axioms C50.sensory_datum_can_be_operationally_used_without_epistemic_warrant
#print axioms C51.empirical_model_can_be_usable_without_epistemic_justification
#print axioms C51.empirical_success_does_not_entail_theoretical_truth
#print axioms C51.empirical_science_instrumental_boundary
#print axioms C51.sensory_material_and_success_are_not_sufficient_for_disclosive_status
#print axioms C52.center_distinction_supplies_same_domain_distinguisher
#print axioms C52.external_marker_distinguishes_centers_only_through_center_predicate
#print axioms C52.same_center_has_no_center_distinguisher
#print axioms C53.mediated_evidence_has_a_material_kind
#print axioms C53.mediated_route_is_exhaustively_classified
#print axioms C53.evidence_routes_are_exhaustive
#print axioms C53.no_fifth_route
#print axioms C54.direct_presence_does_not_entail_distinct_center
#print axioms C54.one_center_model_realizes_direct_presence
#print axioms C55.mind_concept_does_not_entail_plurality
#print axioms C55.single_center_model_satisfies_mind_concept
#print axioms C55.one_instantiated_mind_concept_does_not_force_second_instance

#print axioms C48.no_judgment_is_warranted_by_sensory_role_alone
#print axioms C50.actual_sensory_input_changes_the_operational_result
#print axioms C50.the_same_observation_rule_succeeds_on_every_world
#print axioms C50.actual_observation_and_response_do_not_warrant_report
#print axioms C50.same_sensory_operation_allows_opposite_theoretical_truth
#print axioms C51.same_successful_sensory_trace_does_not_decide_theoretical_truth
#print axioms C54.self_report_realizes_prior_judgment_semantics
#print axioms C54.one_center_realizes_presence_with_prior_judgment
#print axioms C54.realized_presence_does_not_force_numerical_otherness
#print axioms C55.singleton_realizes_actual_judgment_center
#print axioms C55.actual_judgment_center_concept_does_not_force_second_bearer

#print axioms C48.actual_criterion_assessment_has_intellectual_operation
#print axioms C48.bare_sensory_operations_cannot_complete_a_criterion_assessment
#print axioms C54.registered_term_appears_in_its_own_taking
#print axioms C54.self_taking_directly_registers_its_actual_bearer
#print axioms C54.direct_registration_of_actual_center_does_not_force_otherness
#print axioms C54.single_actual_bearer_has_direct_positive_evidence

end WaslFasl.ChapterFour47To55
