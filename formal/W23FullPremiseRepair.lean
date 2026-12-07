import BookProofs
import ConnectionsEightFiveToTwelveClosure
import ConnectionFourteenMotionAndThirtyFourClosure

namespace WaslFasl.W23FullPremiseRepair

open WaslFasl.ConnectionFourteenMotionAndThirtyFourClosure

/-- A standing bearer in W23 is not merely something called "fixed".  It is a
numerically distinct carrier proposed as the constitutive bearer of the same
flow occurrence. -/
def StandingBearer {Existence : Type}
    (motion : MotionOccurrence Existence) (bearer : Existence) : Prop :=
  bearer ≠ motion.existence ∧ ConstitutiveBearer bearer motion

theorem no_distinct_standing_bearer_of_flow
    {Existence : Type} (motion : MotionOccurrence Existence) :
    ∀ bearer, ¬ StandingBearer motion bearer := by
  intro bearer standing
  exact
    (a_distinct_bearer_is_not_the_constitutive_referent
      motion standing.1) standing.2

def AppearanceCondition {Matter : Type}
    (firstMatter : Matter → Prop) (matter : Matter) : Prop :=
  firstMatter matter

theorem unique_first_appearance_condition
    {Matter : Type} (firstMatter : Matter → Prop)
    (uniqueFirst :
      WaslFasl.ConnectionsEightFiveToTwelveClosure.W85.UniqueFirst firstMatter) :
    ∃ hyle, AppearanceCondition firstMatter hyle ∧
      ∀ x, AppearanceCondition firstMatter x → x = hyle := by
  obtain ⟨hyle, hh, unique⟩ := uniqueFirst
  exact ⟨hyle, hh, unique⟩

theorem same_first_matter_persists_as_appearance_condition
    {Stage Matter : Type}
    (firstMatter : Matter → Prop)
    (stageFirstMatter : Stage → Matter)
    (uniqueFirst :
      WaslFasl.ConnectionsEightFiveToTwelveClosure.W85.UniqueFirst firstMatter)
    (everyStage : ∀ s, firstMatter (stageFirstMatter s)) :
    ∃ hyle, AppearanceCondition firstMatter hyle ∧
      ∀ s, stageFirstMatter s = hyle :=
  WaslFasl.ConnectionsEightFiveToTwelveClosure.W9.one_numerical_first_matter_persists_through_all_stages
      firstMatter stageFirstMatter uniqueFirst everyStage

inductive FunctionalRole where
  | standingBearer
  | firstAppearanceCondition
  | judgmentSubject
  | truthGround
  | concept
  | word
  deriving DecidableEq

/-- W23's "fixed subject" is functionally restricted to the two roles relevant
to the flow itself: constitutive standing bearer or first appearance
condition.  Judgment-subject, truth-ground, concept and word are different
functions and do not become carriers merely by being stable in their own
respects. -/
def FlowFixedRole : FunctionalRole → Prop
  | .standingBearer => True
  | .firstAppearanceCondition => True
  | .judgmentSubject => False
  | .truthGround => False
  | .concept => False
  | .word => False

theorem functional_roles_exhaustive (r : FunctionalRole) :
    r = .standingBearer ∨ r = .firstAppearanceCondition ∨
    r = .judgmentSubject ∨ r = .truthGround ∨
    r = .concept ∨ r = .word := by
  cases r with
  | standingBearer => exact Or.inl rfl
  | firstAppearanceCondition => exact Or.inr (Or.inl rfl)
  | judgmentSubject => exact Or.inr (Or.inr (Or.inl rfl))
  | truthGround => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | concept => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | word => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- The full W23 split.  A candidate in the standing-bearer branch is
impossible by the motion-occurrence analysis.  A candidate in the first
appearance-condition branch is the unique first matter.  The four remaining
roles are not instances of the predicate asserted in W23. -/
theorem only_flow_fixed_role_is_the_unique_first_appearance_condition
    {Existence Matter : Type}
    (motion : MotionOccurrence Existence)
    (firstMatter : Matter → Prop)
    (uniqueFirst :
      WaslFasl.ConnectionsEightFiveToTwelveClosure.W85.UniqueFirst firstMatter) :
    (∀ bearer, ¬ StandingBearer motion bearer) ∧
    (∃ hyle, AppearanceCondition firstMatter hyle ∧
      ∀ x, AppearanceCondition firstMatter x → x = hyle) ∧
    (∀ r, FlowFixedRole r →
      r = .standingBearer ∨ r = .firstAppearanceCondition) := by
  refine ⟨no_distinct_standing_bearer_of_flow motion,
    unique_first_appearance_condition firstMatter uniqueFirst, ?_⟩
  intro r hr
  cases r with
  | standingBearer => exact Or.inl rfl
  | firstAppearanceCondition => exact Or.inr rfl
  | judgmentSubject => exact False.elim hr
  | truthGround => exact False.elim hr
  | concept => exact False.elim hr
  | word => exact False.elim hr

/-- The old two-fixed-items countermodel is a countermodel only to the bare
predicate "fixed".  It cannot equip both Boolean items with W23's relevant
functional role: there is no distinct standing bearer, and the first
appearance condition is unique. -/
theorem bare_fixed_countermodel_does_not_meet_w23_roles
    {Existence : Type} (motion : MotionOccurrence Existence)
    (firstMatter : Bool → Prop)
    (uniqueFirst :
      WaslFasl.ConnectionsEightFiveToTwelveClosure.W85.UniqueFirst firstMatter) :
    ¬ ((∃ bearer : Existence, StandingBearer motion bearer) ∨
       (AppearanceCondition firstMatter true ∧
        AppearanceCondition firstMatter false)) := by
  intro counter
  cases counter with
  | inl standing =>
      obtain ⟨bearer, hb⟩ := standing
      exact no_distinct_standing_bearer_of_flow motion bearer hb
  | inr both =>
      obtain ⟨hyle, hh, unique⟩ :=
        unique_first_appearance_condition firstMatter uniqueFirst
      have ht : true = hyle := unique true both.1
      have hf : false = hyle := unique false both.2
      exact Bool.noConfusion (ht.trans hf.symm)

#print axioms no_distinct_standing_bearer_of_flow
#print axioms unique_first_appearance_condition
#print axioms same_first_matter_persists_as_appearance_condition
#print axioms functional_roles_exhaustive
#print axioms only_flow_fixed_role_is_the_unique_first_appearance_condition
#print axioms bare_fixed_countermodel_does_not_meet_w23_roles

end WaslFasl.W23FullPremiseRepair
