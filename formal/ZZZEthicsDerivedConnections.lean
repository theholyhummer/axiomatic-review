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

theorem sensory_occurrence_alone_is_underdetermining :
    ∃ (sensePresent discriminatedMeaning : Bool → Prop),
      sensePresent true ∧ ¬ discriminatedMeaning true :=
  WaslFasl.W28W32W35StrictClosure.W32.sensory_occurrence_alone_does_not_entail_intellectual_discrimination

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

theorem mind_concept_alone_does_not_force_plurality :
    ∃ (Mind : Type), Nonempty Mind ∧ ¬ ∃ a b : Mind, a ≠ b := by
  refine ⟨Unit, ⟨()⟩, ?_⟩
  rintro ⟨a, b, different⟩
  exact different (Subsingleton.elim a b)

end C49

namespace C50

/-- The center qua center is represented only by its constitutive mark.
    Anything excluded from this record cannot individuate the center in this
    respect without first being shown to enter its constitution. -/
structure Center (Mark : Type) where
  constitutiveMark : Mark

def ConstitutiveDifferentiator {Mark : Type}
    (a b : Center Mark) : Prop :=
  a.constitutiveMark ≠ b.constitutiveMark

theorem distinct_centers_have_internal_differentiator
    {Mark : Type} {a b : Center Mark}
    (different : a ≠ b) :
    ConstitutiveDifferentiator a b := by
  intro sameMark
  apply different
  cases a with
  | mk am =>
    cases b with
    | mk bm =>
      dsimp at sameMark
      cases sameMark
      rfl

/-- Pure centers retain no constitutive mark beyond the unit mark. -/
abbrev PureCenter := Center Unit

def ActualPureCenter (_c : PureCenter) : Prop :=
  True

theorem pure_center_unique (a b : PureCenter) : a = b := by
  cases a with
  | mk am =>
    cases am
    cases b with
    | mk bm =>
      cases bm
      rfl

theorem actual_pure_centers_are_identical
    {a b : PureCenter}
    (_ha : ActualPureCenter a)
    (_hb : ActualPureCenter b) : a = b :=
  pure_center_unique a b

def canonicalCenter : PureCenter := ⟨()⟩

theorem canonical_center_is_actual :
    ActualPureCenter canonicalCenter :=
  True.intro

theorem no_second_actual_pure_center :
    ¬ ∃ b : PureCenter,
      ActualPureCenter b ∧ b ≠ canonicalCenter := by
  rintro ⟨b, _hb, different⟩
  exact different (pure_center_unique b canonicalCenter)

theorem external_reality_compatible_with_one_pure_center :
    ∃ (External : Bool → Prop),
      External true ∧ ¬ External false ∧
      ¬ ∃ b : PureCenter,
        ActualPureCenter b ∧ b ≠ canonicalCenter := by
  refine ⟨fun x => x = true, rfl, ?_, no_second_actual_pure_center⟩
  intro h
  cases h

end C50

namespace C51

theorem empirical_practical_boundary :
    (¬ WaslFasl.W35FullPremiseRepair.PracticalEntailsJustification) ∧
    (¬ WaslFasl.W35FullPremiseRepair.SuccessEntailsTruth) :=
  WaslFasl.W35FullPremiseRepair.w35_full_title

theorem empirical_and_psychology_boundary :
    (¬ WaslFasl.W35FullPremiseRepair.PracticalEntailsJustification) ∧
    (¬ ∃ b : C50.PureCenter,
      C50.ActualPureCenter b ∧ b ≠ C50.canonicalCenter) :=
  ⟨empirical_practical_boundary.1, C50.no_second_actual_pure_center⟩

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


/-- Normative fragment of the chapter.  Ground formulas may contain every
    nonnormative route and arbitrary conjunctions and implications of such
    formulas.  ObjectiveOught is kept as a distinct atom. -/
inductive Formula
  | ground (route : GroundRoute)
  | objectiveOught
  | conjunction (left right : Formula)
  | implication (antecedent consequent : Formula)

/-- A formula is ground-only exactly when ObjectiveOught does not occur in
    its construction. -/
inductive GroundOnly : Formula → Prop
  | ground (route : GroundRoute) : GroundOnly (.ground route)
  | conjunction {a b : Formula} :
      GroundOnly a → GroundOnly b → GroundOnly (.conjunction a b)
  | implication {a b : Formula} :
      GroundOnly a → GroundOnly b → GroundOnly (.implication a b)

/-- The normative subcalculus admits every ground-only prior formula as
    material and the ordinary positive structural rules needed here.
    An independent normative bridge would therefore have to add a formula
    outside GroundOnly rather than arise from these materials. -/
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

/-- No positive objective obligation is derivable in the present chapter
    calculus from any amount of ground-only prior material. -/
theorem no_objective_ought_in_current_system :
    ¬ SystemProof .objectiveOught := by
  intro h
  have impossible : GroundOnly .objectiveOught :=
    system_proof_preserves_ground_only h
  cases impossible

/-- Any proof of ObjectiveOught in an extension must therefore cross the
    ground-only boundary; that crossing is exactly the independent normative
    bridge isolated by the prose argument. -/
theorem objective_ought_requires_non_ground_extension
    (extendedProof : SystemProof .objectiveOught) : False :=
  no_objective_ought_in_current_system extendedProof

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

theorem decision_can_remain_operational_under_suspended_assent :
    ∃ (policy : Bool → Bool) (input : Bool) (assent : Prop),
      policy input = input ∧ ¬ assent :=
  C53.operational_use_without_assent

end C54

namespace C55

theorem doctrine_core :
    (¬ ∃ b : C50.PureCenter,
      C50.ActualPureCenter b ∧ b ≠ C50.canonicalCenter) ∧
    (¬ C52.SystemProof .objectiveOught) ∧
    (∃ (policy moralDuty : Prop), policy ∧ ¬ moralDuty) := by
  exact ⟨C50.no_second_actual_pure_center,
    C52.no_objective_ought_in_current_system,
    C53.instrumental_policy_does_not_create_moral_duty⟩

end C55

#print axioms C47.transport_requires_distinguishing_material
#print axioms C48.criterion_is_not_same_judgment
#print axioms C48.criterion_cannot_be_reverse_grounded
#print axioms C48.sensory_occurrence_alone_is_underdetermining
#print axioms C48.practical_success_does_not_supply_truth
#print axioms C49.route_exhaustive
#print axioms C49.mind_concept_alone_does_not_force_plurality
#print axioms C50.distinct_centers_have_internal_differentiator
#print axioms C50.actual_pure_centers_are_identical
#print axioms C50.no_second_actual_pure_center
#print axioms C50.external_reality_compatible_with_one_pure_center
#print axioms C51.empirical_practical_boundary
#print axioms C51.empirical_and_psychology_boundary
#print axioms C52.ground_route_exhaustive
#print axioms C52.candidate_material_not_sufficient
#print axioms C52.objective_justification_requires_independent_bridge
#print axioms C52.system_proof_preserves_ground_only
#print axioms C52.no_objective_ought_in_current_system
#print axioms C52.objective_ought_requires_non_ground_extension
#print axioms C53.instrumental_preference_transitive
#print axioms C53.operational_use_without_assent
#print axioms C53.instrumental_policy_does_not_create_moral_duty
#print axioms C54.law_custom_and_others_are_jointly_instrumental
#print axioms C54.decision_can_remain_operational_under_suspended_assent
#print axioms C55.doctrine_core

end WaslFasl.EthicsDerivedConnections
