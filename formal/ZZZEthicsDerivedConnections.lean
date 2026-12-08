import ZEthicsIntegration
import W28W32W35StrictClosure

set_option warningAsError true

namespace WaslFasl.EthicsDerivedConnections

namespace C47

def Determines {W M V : Type} (material : W → M) (verdict : W → V) : Prop :=
  ∀ x y, material x = material y → verdict x = verdict y

theorem transport_requires_distinguishing_material
    {W M V : Type} (material : W → M) (verdict : W → V)
    {x y : W} (same : material x = material y)
    (different : verdict x ≠ verdict y) :
    ¬ Determines material verdict := by
  intro h
  exact different (h x y same)


theorem successful_transfer_requires_distinguishing_material
    {W S A T : Type}
    (source : W → S) (added : W → A) (target : W → T)
    (determines : ∀ x y,
      source x = source y → added x = added y → target x = target y)
    {x y : W}
    (sameSource : source x = source y)
    (differentTarget : target x ≠ target y) :
    added x ≠ added y := by
  intro sameAdded
  exact differentTarget (determines x y sameSource sameAdded)

end C47

namespace C48

def BareSelfWarrant {A : Type} (criterion judgment : A) : Prop :=
  criterion = judgment

theorem criterion_is_not_same_judgment
    {A : Type} (prior : A → A → Prop)
    (irrefl : ∀ x, ¬ prior x x)
    {criterion judgment : A}
    (criterionPrior : prior criterion judgment) :
    ¬ BareSelfWarrant criterion judgment := by
  intro same
  change criterion = judgment at same
  subst judgment
  exact irrefl criterion criterionPrior

theorem criterion_cannot_be_reverse_grounded
    {A : Type} (prior : A → A → Prop)
    (irrefl : ∀ x, ¬ prior x x)
    (trans : ∀ x y z, prior x y → prior y z → prior x z)
    {criterion judgment : A}
    (criterionPrior : prior criterion judgment) :
    ¬ prior judgment criterion :=
  WaslFasl.ConclusiveRevisionAudit.prior_criterion_excludes_reverse_grounding
    prior irrefl trans criterionPrior

structure SensoryAssessment (A : Type) where
  judgment : A
  criterion : A

def BareSensorySource {A : Type} (s : SensoryAssessment A) : Prop :=
  s.criterion = s.judgment

theorem bare_sensory_source_cannot_self_warrant
    {A : Type} (prior : A → A → Prop)
    (irrefl : ∀ x, ¬ prior x x)
    (s : SensoryAssessment A)
    (criterionPrior : prior s.criterion s.judgment) :
    ¬ BareSensorySource s := by
  intro h
  exact (criterion_is_not_same_judgment prior irrefl criterionPrior) h

def ObservationDetermines {W O R : Type}
    (observe : W → O) (reference : W → R) : Prop :=
  ∀ x y, observe x = observe y → reference x = reference y

theorem same_observation_different_reference_refutes_determination
    {W O R : Type} (observe : W → O) (reference : W → R)
    {x y : W} (sameObservation : observe x = observe y)
    (differentReference : reference x ≠ reference y) :
    ¬ ObservationDetermines observe reference :=
  C47.transport_requires_distinguishing_material
    observe reference sameObservation differentReference

theorem deterministic_processing_preserves_reference_underdetermination
    {W O P R : Type}
    (observe : W → O) (process : O → P) (reference : W → R)
    {x y : W}
    (sameObservation : observe x = observe y)
    (differentReference : reference x ≠ reference y) :
    ¬ ObservationDetermines (fun w => process (observe w)) reference := by
  apply same_observation_different_reference_refutes_determination
  · exact congrArg process sameObservation
  · exact differentReference

theorem reference_determination_requires_added_material
    {W O A R : Type}
    (observe : W → O) (added : W → A) (reference : W → R)
    (determines : ∀ x y,
      observe x = observe y → added x = added y → reference x = reference y)
    {x y : W}
    (sameObservation : observe x = observe y)
    (differentReference : reference x ≠ reference y) :
    added x ≠ added y :=
  C47.successful_transfer_requires_distinguishing_material
    observe added reference determines sameObservation differentReference

def WarrantDetermines {W O J : Type}
    (observe : W → O) (warrant : W → J) : Prop :=
  ∀ x y, observe x = observe y → warrant x = warrant y

theorem same_observation_different_warrant_refutes_bare_warrant
    {W O J : Type}
    (observe : W → O) (warrant : W → J)
    {x y : W}
    (sameObservation : observe x = observe y)
    (differentWarrant : warrant x ≠ warrant y) :
    ¬ WarrantDetermines observe warrant :=
  C47.transport_requires_distinguishing_material
    observe warrant sameObservation differentWarrant

theorem deterministic_processing_preserves_warrant_underdetermination
    {W O P J : Type}
    (observe : W → O) (process : O → P) (warrant : W → J)
    {x y : W}
    (sameObservation : observe x = observe y)
    (differentWarrant : warrant x ≠ warrant y) :
    ¬ WarrantDetermines (fun w => process (observe w)) warrant := by
  apply same_observation_different_warrant_refutes_bare_warrant
  · exact congrArg process sameObservation
  · exact differentWarrant

theorem warrant_determination_requires_added_material
    {W O A J : Type}
    (observe : W → O) (added : W → A) (warrant : W → J)
    (determines : ∀ x y,
      observe x = observe y → added x = added y → warrant x = warrant y)
    {x y : W}
    (sameObservation : observe x = observe y)
    (differentWarrant : warrant x ≠ warrant y) :
    added x ≠ added y :=
  C47.successful_transfer_requires_distinguishing_material
    observe added warrant determines sameObservation differentWarrant

theorem sensory_role_separation :
    WaslFasl.W32FullPremiseRepair.CognitiveRole.sensoryPreparation ≠
      WaslFasl.W32FullPremiseRepair.CognitiveRole.intellectualAppearance ∧
    WaslFasl.W32FullPremiseRepair.CognitiveRole.sensoryPreparation ≠
      WaslFasl.W32FullPremiseRepair.CognitiveRole.intellectualAlert :=
  ⟨WaslFasl.W32FullPremiseRepair.sensory_role_is_not_intellectual_appearance,
   WaslFasl.W32FullPremiseRepair.sensory_role_is_not_intellectual_alert⟩

theorem sensory_occurrence_alone_is_underdetermining :
    ∃ (sensePresent discriminatedMeaning : Bool → Prop),
      sensePresent true ∧ ¬ discriminatedMeaning true :=
  WaslFasl.W28W32W35StrictClosure.W32.sensory_occurrence_alone_does_not_entail_intellectual_discrimination

theorem practical_use_does_not_supply_justification :
    ¬ WaslFasl.W35FullPremiseRepair.PracticalEntailsJustification :=
  WaslFasl.W35FullPremiseRepair.practical_use_does_not_entail_epistemic_justification

theorem practical_success_does_not_supply_truth :
    ∃ (practicallySuccessful theoreticallyTrue : Bool → Prop),
      practicallySuccessful true ∧ ¬ theoreticallyTrue true :=
  WaslFasl.W28W32W35StrictClosure.W35.practical_success_does_not_entail_theoretical_truth

end C48

namespace C49

inductive EvidenceRoute
  | direct
  | pureReason
  | sensory
  | mixed
  deriving DecidableEq

theorem route_exhaustive (r : EvidenceRoute) :
    r = .direct ∨ r = .pureReason ∨ r = .sensory ∨ r = .mixed := by
  cases r with
  | direct => exact Or.inl rfl
  | pureReason => exact Or.inr (Or.inl rfl)
  | sensory => exact Or.inr (Or.inr (Or.inl rfl))
  | mixed => exact Or.inr (Or.inr (Or.inr rfl))

structure MediationProfile where
  mediated : Bool
  rationalMaterial : Bool
  sensoryMaterial : Bool
  materialWhenMediated :
    mediated = true → rationalMaterial = true ∨ sensoryMaterial = true
  noMaterialWhenDirect :
    mediated = false → rationalMaterial = false ∧ sensoryMaterial = false

def routeOf (p : MediationProfile) : EvidenceRoute :=
  if p.mediated then
    if p.rationalMaterial then
      if p.sensoryMaterial then .mixed else .pureReason
    else .sensory
  else .direct

theorem mediated_profile_has_material
    (p : MediationProfile) (h : p.mediated = true) :
    p.rationalMaterial = true ∨ p.sensoryMaterial = true :=
  p.materialWhenMediated h

theorem direct_profile_has_no_material
    (p : MediationProfile) (h : p.mediated = false) :
    p.rationalMaterial = false ∧ p.sensoryMaterial = false :=
  p.noMaterialWhenDirect h

theorem route_of_profile_exhaustive (p : MediationProfile) :
    routeOf p = .direct ∨ routeOf p = .pureReason ∨
    routeOf p = .sensory ∨ routeOf p = .mixed :=
  route_exhaustive (routeOf p)

theorem mind_concept_alone_does_not_force_plurality :
    ∃ (Mind : Type), Nonempty Mind ∧ ¬ ∃ a b : Mind, a ≠ b := by
  refine ⟨Unit, ⟨()⟩, ?_⟩
  rintro ⟨a, b, different⟩
  exact different (Subsingleton.elim a b)

end C49

namespace C50

structure CenterProfile (Judgment Criterion Actuality : Type) where
  judgment : Judgment
  criterion : Criterion
  actuality : Actuality

def CompleteProfile {Judgment Criterion Actuality : Type}
    (x : CenterProfile Judgment Criterion Actuality) :
    Judgment × Criterion × Actuality :=
  (x.judgment, x.criterion, x.actuality)

theorem complete_profile_is_injective
    {Judgment Criterion Actuality : Type}
    {a b : CenterProfile Judgment Criterion Actuality}
    (same : CompleteProfile a = CompleteProfile b) :
    a = b := by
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
    ConstitutiveDifferentiator a b := by
  intro same
  exact different (complete_profile_is_injective same)

structure CenterPresentation
    (Judgment Criterion Actuality Label : Type) where
  center : CenterProfile Judgment Criterion Actuality
  label : Label

theorem presentation_difference_preserves_center
    {Judgment Criterion Actuality Label : Type}
    (center : CenterProfile Judgment Criterion Actuality)
    (left right : Label) :
    (CenterPresentation.mk center left).center =
      (CenterPresentation.mk center right).center :=
  rfl

def PureAt
    {Judgment Criterion Actuality : Type}
    (canonical candidate : CenterProfile Judgment Criterion Actuality) : Prop :=
  CompleteProfile candidate = CompleteProfile canonical

theorem pure_centers_are_identical
    {Judgment Criterion Actuality : Type}
    {canonical a b : CenterProfile Judgment Criterion Actuality}
    (ha : PureAt canonical a)
    (hb : PureAt canonical b) :
    a = b := by
  apply complete_profile_is_injective
  exact ha.trans hb.symm

theorem no_second_actual_pure_center
    {Judgment Criterion Actuality : Type}
    (canonical : CenterProfile Judgment Criterion Actuality) :
    ¬ ∃ b : CenterProfile Judgment Criterion Actuality,
      PureAt canonical b ∧ b ≠ canonical := by
  rintro ⟨b, hb, different⟩
  exact different
    (pure_centers_are_identical hb (by
      unfold PureAt
      rfl))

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

theorem empirical_and_psychology_boundary
    {Judgment Criterion Actuality : Type}
    (canonical : C50.CenterProfile Judgment Criterion Actuality) :
    (¬ WaslFasl.W35FullPremiseRepair.PracticalEntailsJustification) ∧
    (¬ ∃ b : C50.CenterProfile Judgment Criterion Actuality,
      C50.PureAt canonical b ∧ b ≠ canonical) :=
  ⟨empirical_practical_boundary.1,
    C50.no_second_actual_pure_center canonical⟩

end C51

namespace C52

inductive GroundRoute
  | fact
  | naturalEnd
  | pureReason
  | authority
  | otherInterest
  | selfInterest
  | composite
  deriving DecidableEq

theorem ground_route_exhaustive (r : GroundRoute) :
    r = .fact ∨ r = .naturalEnd ∨ r = .pureReason ∨
    r = .authority ∨ r = .otherInterest ∨
    r = .selfInterest ∨ r = .composite := by
  cases r with
  | fact => exact Or.inl rfl
  | naturalEnd => exact Or.inr (Or.inl rfl)
  | pureReason => exact Or.inr (Or.inr (Or.inl rfl))
  | authority => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | otherInterest => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | selfInterest => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | composite => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

def routePresent (_ : Bool) (_ : GroundRoute) : Prop := True
def ought (w : Bool) : Prop := w = true

def CandidateMaterialDeterminesOught : Prop :=
  ∀ a b : Bool,
    (∀ r, routePresent a r ↔ routePresent b r) →
    (ought a ↔ ought b)

theorem candidate_material_not_sufficient :
    ¬ CandidateMaterialDeterminesOught := by
  intro determines
  have equiv : ought false ↔ ought true :=
    determines false true (fun _ => Iff.rfl)
  have impossible : ought false := equiv.mpr rfl
  cases impossible

def ObjectiveJustification (independentBridge : Prop) : Prop :=
  CandidateMaterialDeterminesOught ∨ independentBridge

theorem objective_justification_requires_independent_bridge
    {independentBridge : Prop} :
    ObjectiveJustification independentBridge → independentBridge := by
  intro h
  cases h with
  | inl material =>
      exact False.elim (candidate_material_not_sufficient material)
  | inr bridge =>
      exact bridge

inductive Formula
  | ground (route : GroundRoute)
  | objectiveOught
  | conjunction (left right : Formula)
  | implication (antecedent consequent : Formula)

inductive GroundOnly : Formula → Prop
  | ground (route : GroundRoute) : GroundOnly (.ground route)
  | conjunction {a b : Formula} :
      GroundOnly a → GroundOnly b → GroundOnly (.conjunction a b)
  | implication {a b : Formula} :
      GroundOnly a → GroundOnly b → GroundOnly (.implication a b)

inductive SystemProof : Formula → Prop
  | premise {f : Formula} : GroundOnly f → SystemProof f
  | conjunctionIntro {a b : Formula} :
      SystemProof a → SystemProof b → SystemProof (.conjunction a b)
  | conjunctionLeft {a b : Formula} :
      SystemProof (.conjunction a b) → SystemProof a
  | conjunctionRight {a b : Formula} :
      SystemProof (.conjunction a b) → SystemProof b
  | modusPonens {a b : Formula} :
      SystemProof (.implication a b) → SystemProof a → SystemProof b

theorem system_proof_preserves_ground_only
    {f : Formula} (h : SystemProof f) : GroundOnly f := by
  induction h with
  | premise hGround =>
      exact hGround
  | conjunctionIntro _ _ ihA ihB =>
      exact GroundOnly.conjunction ihA ihB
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

theorem no_objective_ought_in_current_system :
    ¬ SystemProof .objectiveOught := by
  intro h
  have impossible : GroundOnly .objectiveOught :=
    system_proof_preserves_ground_only h
  cases impossible

def GroundPreservingRule (rule : Formula → Formula) : Prop :=
  ∀ {f}, GroundOnly f → GroundOnly (rule f)

def NormativeBridgeRule (rule : Formula → Formula) : Prop :=
  ∃ f, GroundOnly f ∧ rule f = .objectiveOught

theorem ground_preserving_rule_is_not_normative_bridge
    (rule : Formula → Formula)
    (preserves : GroundPreservingRule rule) :
    ¬ NormativeBridgeRule rule := by
  rintro ⟨f, hf, hout⟩
  have hground : GroundOnly (rule f) := preserves hf
  rw [hout] at hground
  cases hground

theorem any_rule_yielding_ought_breaks_ground_preservation
    (rule : Formula → Formula)
    (bridge : NormativeBridgeRule rule) :
    ¬ GroundPreservingRule rule := by
  intro preserves
  exact ground_preserving_rule_is_not_normative_bridge rule preserves bridge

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
    (¬ C52.SystemProof .objectiveOught) ∧
    (∃ (policy moralDuty : Prop), policy ∧ ¬ moralDuty) := by
  exact ⟨C50.no_second_actual_pure_center canonical,
    C52.no_objective_ought_in_current_system,
    C53.instrumental_policy_does_not_create_moral_duty⟩

end C55

#print axioms C47.transport_requires_distinguishing_material
#print axioms C47.successful_transfer_requires_distinguishing_material
#print axioms C48.criterion_is_not_same_judgment
#print axioms C48.deterministic_processing_preserves_reference_underdetermination
#print axioms C48.reference_determination_requires_added_material
#print axioms C48.same_observation_different_warrant_refutes_bare_warrant
#print axioms C48.deterministic_processing_preserves_warrant_underdetermination
#print axioms C48.warrant_determination_requires_added_material
#print axioms C48.sensory_role_separation
#print axioms C48.practical_use_does_not_supply_justification
#print axioms C48.criterion_cannot_be_reverse_grounded
#print axioms C48.bare_sensory_source_cannot_self_warrant
#print axioms C48.same_observation_different_reference_refutes_determination
#print axioms C48.sensory_occurrence_alone_is_underdetermining
#print axioms C48.practical_success_does_not_supply_truth
#print axioms C49.route_exhaustive
#print axioms C49.mediated_profile_has_material
#print axioms C49.direct_profile_has_no_material
#print axioms C49.route_of_profile_exhaustive
#print axioms C49.mind_concept_alone_does_not_force_plurality
#print axioms C50.complete_profile_is_injective
#print axioms C50.distinct_centers_have_internal_differentiator
#print axioms C50.presentation_difference_preserves_center
#print axioms C50.pure_centers_are_identical
#print axioms C50.no_second_actual_pure_center
#print axioms C50.external_reality_compatible_with_one_pure_center
#print axioms C51.empirical_practical_boundary
#print axioms C51.empirical_and_psychology_boundary
#print axioms C52.ground_route_exhaustive
#print axioms C52.candidate_material_not_sufficient
#print axioms C52.objective_justification_requires_independent_bridge
#print axioms C52.system_proof_preserves_ground_only
#print axioms C52.no_objective_ought_in_current_system
#print axioms C52.ground_preserving_rule_is_not_normative_bridge
#print axioms C52.any_rule_yielding_ought_breaks_ground_preservation
#print axioms C53.instrumental_preference_transitive
#print axioms C53.operational_use_without_assent
#print axioms C53.instrumental_policy_does_not_entail_moral_duty
#print axioms C53.instrumental_policy_does_not_create_moral_duty
#print axioms C54.law_custom_and_others_are_jointly_instrumental
#print axioms C54.practical_factors_do_not_determine_moral_duty
#print axioms C54.decision_can_remain_operational_under_suspended_assent
#print axioms C55.doctrine_core

end WaslFasl.EthicsDerivedConnections
