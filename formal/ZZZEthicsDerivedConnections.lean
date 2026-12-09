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
  | ground (atom : Ground)
  | objectiveOught
  | conjunction (left right : Formula Ground)
  | implication (antecedent consequent : Formula Ground)

inductive NormFree {Ground : Type} : Formula Ground → Prop
  | ground (atom : Ground) : NormFree (.ground atom)
  | conjunction {a b : Formula Ground} :
      NormFree a → NormFree b → NormFree (.conjunction a b)
  | implication {a b : Formula Ground} :
      NormFree a → NormFree b → NormFree (.implication a b)

inductive ContainsOught {Ground : Type} : Formula Ground → Prop
  | objectiveOught : ContainsOught .objectiveOught
  | conjunctionLeft {a b : Formula Ground} :
      ContainsOught a → ContainsOught (.conjunction a b)
  | conjunctionRight {a b : Formula Ground} :
      ContainsOught b → ContainsOught (.conjunction a b)
  | implicationLeft {a b : Formula Ground} :
      ContainsOught a → ContainsOught (.implication a b)
  | implicationRight {a b : Formula Ground} :
      ContainsOught b → ContainsOught (.implication a b)

theorem formula_status_exhaustive
    {Ground : Type} (f : Formula Ground) :
    NormFree f ∨ ContainsOught f := by
  induction f with
  | ground atom =>
      exact Or.inl (NormFree.ground atom)
  | objectiveOught =>
      exact Or.inr ContainsOught.objectiveOught
  | conjunction a b ihA ihB =>
      cases ihA with
      | inl ha =>
          cases ihB with
          | inl hb =>
              exact Or.inl (NormFree.conjunction ha hb)
          | inr hb =>
              exact Or.inr (ContainsOught.conjunctionRight hb)
      | inr ha =>
          exact Or.inr (ContainsOught.conjunctionLeft ha)
  | implication a b ihA ihB =>
      cases ihA with
      | inl ha =>
          cases ihB with
          | inl hb =>
              exact Or.inl (NormFree.implication ha hb)
          | inr hb =>
              exact Or.inr (ContainsOught.implicationRight hb)
      | inr ha =>
          exact Or.inr (ContainsOught.implicationLeft ha)

theorem norm_free_excludes_ought
    {Ground : Type} {f : Formula Ground}
    (neutral : NormFree f) :
    ¬ ContainsOught f := by
  induction neutral with
  | ground atom =>
      intro h
      cases h
  | conjunction ha hb ihA ihB =>
      intro h
      cases h with
      | conjunctionLeft hA =>
          exact ihA hA
      | conjunctionRight hB =>
          exact ihB hB
  | implication ha hb ihA ihB =>
      intro h
      cases h with
      | implicationLeft hA =>
          exact ihA hA
      | implicationRight hB =>
          exact ihB hB

inductive SystemProof {Ground : Type} : Formula Ground → Prop
  | premise {f : Formula Ground} :
      NormFree f → SystemProof f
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
    NormFree f := by
  induction h with
  | premise hNeutral =>
      exact hNeutral
  | conjunctionIntro _ _ ihA ihB =>
      exact NormFree.conjunction ihA ihB
  | conjunctionLeft _ ih =>
      cases ih with
      | conjunction hA _ =>
          exact hA
  | conjunctionRight _ ih =>
      cases ih with
      | conjunction _ hB =>
          exact hB
  | modusPonens _ _ ihImp _ =>
      cases ihImp with
      | implication _ hB =>
          exact hB

theorem no_objective_ought_in_neutral_system
    {Ground : Type} :
    ¬ SystemProof (Formula.objectiveOught : Formula Ground) := by
  intro h
  have neutral : NormFree (Formula.objectiveOught : Formula Ground) :=
    system_proof_preserves_norm_free h
  cases neutral

def NeutralPreservingRule {Ground : Type}
    (rule : Formula Ground → Formula Ground) : Prop :=
  ∀ {f : Formula Ground}, NormFree f → NormFree (rule f)

def BridgeRule {Ground : Type}
    (rule : Formula Ground → Formula Ground) : Prop :=
  ∃ f : Formula Ground, NormFree f ∧ rule f = .objectiveOught

theorem neutral_preserving_rule_is_not_bridge
    {Ground : Type}
    (rule : Formula Ground → Formula Ground)
    (preserves : NeutralPreservingRule rule) :
    ¬ BridgeRule rule := by
  rintro ⟨f, hf, hout⟩
  have neutralOut : NormFree (rule f) := preserves hf
  rw [hout] at neutralOut
  cases neutralOut

theorem bridge_breaks_neutral_preservation
    {Ground : Type}
    (rule : Formula Ground → Formula Ground)
    (bridge : BridgeRule rule) :
    ¬ NeutralPreservingRule rule := by
  intro preserves
  exact neutral_preserving_rule_is_not_bridge rule preserves bridge

theorem objective_ought_requires_non_neutral_extension
    {Ground : Type}
    (rule : Formula Ground → Formula Ground)
    (f : Formula Ground)
    (hf : NormFree f)
    (hout : rule f = .objectiveOught) :
    ¬ NeutralPreservingRule rule := by
  apply bridge_breaks_neutral_preservation rule
  exact ⟨f, hf, hout⟩

end C52

namespace C53

def InstrumentalLE {A : Type} (score : A → Nat) (x y : A) : Prop :=
  score x ≤ score y

theorem instrumental_preference_transitive
    {A : Type} (score : A → Nat)
    {x y z : A}
    (xy : InstrumentalLE score x y)
    (yz : InstrumentalLE score y z) :
    InstrumentalLE score x z :=
  Nat.le_trans xy yz

theorem operational_use_without_assent :
    ∃ (policy : Bool → Bool) (input : Bool) (assent : Prop),
      policy input = input ∧ ¬ assent :=
  ⟨id, false, False, rfl, fun h => h⟩

theorem instrumental_policy_does_not_entail_moral_duty :
    ¬ (∀ policy moralDuty : Prop, policy → moralDuty) := by
  intro h
  exact h True False True.intro

theorem instrumental_policy_does_not_create_moral_duty :
    ∃ (policy moralDuty : Prop), policy ∧ ¬ moralDuty :=
  ⟨True, False, True.intro, fun h => h⟩

end C53

namespace C54

structure PracticalFactors where
  law : Nat
  custom : Nat
  others : Nat
  self : Nat

def score (f : PracticalFactors) : Nat :=
  f.law + f.custom + f.others + f.self

theorem law_custom_and_others_are_jointly_instrumental
    (f : PracticalFactors) :
    score f = f.law + f.custom + f.others + f.self :=
  rfl

structure PracticalCase where
  factors : PracticalFactors
  moralDuty : Bool

def FactorsDetermineDuty : Prop :=
  ∀ a b : PracticalCase,
    a.factors = b.factors → a.moralDuty = b.moralDuty

theorem practical_factors_do_not_determine_moral_duty :
    ¬ FactorsDetermineDuty := by
  intro h
  let f : PracticalFactors := ⟨0, 0, 0, 0⟩
  let a : PracticalCase := ⟨f, true⟩
  let b : PracticalCase := ⟨f, false⟩
  have hd : a.moralDuty = b.moralDuty := h a b rfl
  exact Bool.noConfusion hd

theorem decision_can_remain_operational_under_suspended_assent :
    ∃ (policy : Bool → Bool) (input : Bool) (assent : Prop),
      policy input = input ∧ ¬ assent :=
  C53.operational_use_without_assent

end C54

namespace C55

theorem doctrine_core
    {Judgment Criterion Actuality : Type}
    (canonical : C50.CenterProfile Judgment Criterion Actuality) :
    (¬ ∃ b : C50.CenterProfile Judgment Criterion Actuality,
      C50.PureAt canonical b ∧ b ≠ canonical) ∧
    (¬ C52.SystemProof (C52.Formula.objectiveOught : C52.Formula Unit)) ∧
    (∃ (policy moralDuty : Prop), policy ∧ ¬ moralDuty) := by
  exact ⟨C50.no_second_actual_pure_center canonical,
    C52.no_objective_ought_in_neutral_system (Ground := Unit),
    C53.instrumental_policy_does_not_create_moral_duty⟩

end C55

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

#print axioms C52.formula_status_exhaustive
#print axioms C52.norm_free_excludes_ought
#print axioms C52.system_proof_preserves_norm_free
#print axioms C52.no_objective_ought_in_neutral_system
#print axioms C52.neutral_preserving_rule_is_not_bridge
#print axioms C52.bridge_breaks_neutral_preservation
#print axioms C52.objective_ought_requires_non_neutral_extension

#print axioms C53.instrumental_preference_transitive
#print axioms C53.operational_use_without_assent
#print axioms C53.instrumental_policy_does_not_entail_moral_duty
#print axioms C53.instrumental_policy_does_not_create_moral_duty
#print axioms C54.law_custom_and_others_are_jointly_instrumental
#print axioms C54.practical_factors_do_not_determine_moral_duty
#print axioms C54.decision_can_remain_operational_under_suspended_assent
#print axioms C55.doctrine_core

end WaslFasl.EthicsDerivedConnections
