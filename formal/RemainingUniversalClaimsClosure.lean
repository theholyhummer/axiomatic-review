import BookProofs

namespace WaslFasl.RemainingUniversalClaimsClosure

namespace W0
structure Frame (Appearance Criterion : Type) where
  appears : Appearance → Prop
  report : Appearance → Prop
  criterionFor : Criterion → Appearance → Prop
  appearanceHasTrueSelfReport : ∀ a, appears a → report a
  trueReportHasIndependentCriterion : ∀ a, report a → ∃ c, criterionFor c a

def Goal {Appearance Criterion : Type} (f : Frame Appearance Criterion) : Prop :=
  ∀ a, f.appears a → ∃ c, f.criterionFor c a

theorem universal_appearance_indicates_demonstrative_external
    {Appearance Criterion : Type} (f : Frame Appearance Criterion) : Goal f := by
  intro a ha
  exact f.trueReportHasIndependentCriterion a (f.appearanceHasTrueSelfReport a ha)

#print axioms universal_appearance_indicates_demonstrative_external
end W0

namespace W10
structure Frame (Thing Hyle : Type) where
  realized : Thing → Prop
  conceivable : Thing → Prop
  appearancePotency : Thing → Prop
  carries : Hyle → Thing → Prop
  firstHyle : Hyle → Prop
  prior : Hyle → Thing → Prop
  realizedIsConceivableThing : ∀ x, realized x → conceivable x
  conceivabilityIsAppearancePotency : ∀ x, conceivable x → appearancePotency x
  firstHyleIsUniversalFirstAcceptanceSubject :
    ∃ h, firstHyle h ∧ ∀ x, appearancePotency x → carries h x
  firstAcceptanceConditionIsPrior :
    ∀ h x, firstHyle h → carries h x → realized x → prior h x

def Goal {Thing Hyle : Type} (f : Frame Thing Hyle) : Prop :=
  ∃ h, f.firstHyle h ∧ ∀ x, f.realized x → f.carries h x ∧ f.prior h x

theorem universal_first_hyle_precedes_every_realized_thing
    {Thing Hyle : Type} (f : Frame Thing Hyle) : Goal f := by
  obtain ⟨h, hh, hAll⟩ := f.firstHyleIsUniversalFirstAcceptanceSubject
  refine ⟨h, hh, ?_⟩
  intro x hx
  have hc := f.realizedIsConceivableThing x hx
  have hp := f.conceivabilityIsAppearancePotency x hc
  have hcarry := hAll x hp
  exact ⟨hcarry, f.firstAcceptanceConditionIsPrior h x hh hcarry hx⟩

#print axioms universal_first_hyle_precedes_every_realized_thing
end W10

namespace W11
structure Frame (Thing Hyle : Type) extends W10.Frame Thing Hyle where
  appearsCompletely : Thing → Prop
  appearanceNeedsHyle : ∀ x, appearsCompletely x → ∃ h, firstHyle h ∧ carries h x

def Goal {Thing Hyle : Type} (f : Frame Thing Hyle) : Prop :=
  (∃ h, f.firstHyle h ∧ ∀ x, f.realized x → f.carries h x ∧ f.prior h x) ∧
  (∀ x, f.appearsCompletely x → ∃ h, f.firstHyle h ∧ f.carries h x)

theorem existence_and_complete_appearance_both_require_hyle
    {Thing Hyle : Type} (f : Frame Thing Hyle) : Goal f := by
  refine ⟨W10.universal_first_hyle_precedes_every_realized_thing f.toFrame, ?_⟩
  intro x hx
  exact f.appearanceNeedsHyle x hx

#print axioms existence_and_complete_appearance_both_require_hyle
end W11

namespace W14
inductive CauseKind
  | existential
  | epistemic
  | receptivity
  | emanative
  | linkingExistence
  | necessary
  | rankSpecifier
  | relationLink
  | directionless

structure Frame where
  causeClaim : CauseKind → Prop
  noExistential : ¬ causeClaim .existential
  noEpistemicAsOnticCause : ¬ causeClaim .epistemic
  noReceptivityAsEfficientCause : ¬ causeClaim .receptivity
  noEmanativeIndependentBranch : ¬ causeClaim .emanative
  noLinkingExistenceIndependentBranch : ¬ causeClaim .linkingExistence
  noNecessaryIndependentBranch : ¬ causeClaim .necessary
  noRankSpecifierAsOnticCause : ¬ causeClaim .rankSpecifier
  noRelationLinkAsOnticCause : ¬ causeClaim .relationLink
  noDirectionlessClaim : ¬ causeClaim .directionless

def Goal (f : Frame) : Prop := ∀ k, ¬ f.causeClaim k

theorem exhaustive_defined_cause_classes_are_closed (f : Frame) : Goal f := by
  intro k
  cases k with
  | existential => exact f.noExistential
  | epistemic => exact f.noEpistemicAsOnticCause
  | receptivity => exact f.noReceptivityAsEfficientCause
  | emanative => exact f.noEmanativeIndependentBranch
  | linkingExistence => exact f.noLinkingExistenceIndependentBranch
  | necessary => exact f.noNecessaryIndependentBranch
  | rankSpecifier => exact f.noRankSpecifierAsOnticCause
  | relationLink => exact f.noRelationLinkAsOnticCause
  | directionless => exact f.noDirectionlessClaim

#print axioms exhaustive_defined_cause_classes_are_closed
end W14

namespace W147
structure Frame (Thing Hyle : Type) extends W10.Frame Thing Hyle where
  necessaryByItself : Thing → Prop
  selfNecessaryHasNoPriorCondition :
    ∀ x, necessaryByItself x → realized x → ∀ h, firstHyle h → ¬ prior h x

def Goal {Thing Hyle : Type} (f : Frame Thing Hyle) : Prop :=
  ∀ x, f.realized x → ¬ f.necessaryByItself x

theorem no_realized_thing_is_necessary_by_itself
    {Thing Hyle : Type} (f : Frame Thing Hyle) : Goal f := by
  obtain ⟨h, hh, hAll⟩ := W10.universal_first_hyle_precedes_every_realized_thing f.toFrame
  intro x hx hn
  have hp := (hAll x hx).2
  exact f.selfNecessaryHasNoPriorCondition x hn hx h hh hp

#print axioms no_realized_thing_is_necessary_by_itself
end W147

namespace W15
structure Frame (Thing Hyle : Type) extends W10.Frame Thing Hyle where
  broadMotion : Thing → Prop
  specialMotion : Thing → Prop
  hasHyle : Thing → Prop
  broadMotionIsRealized : ∀ x, broadMotion x → realized x
  carriedByFirstHyleIsHyle : ∀ h x, firstHyle h → carries h x → hasHyle x
  hyleHasSpecialMotion : ∀ x, hasHyle x → specialMotion x
  specialMotionHasHyle : ∀ x, specialMotion x → hasHyle x
  specialMotionHasBroadMotion : ∀ x, specialMotion x → broadMotion x

def Goal {Thing Hyle : Type} (f : Frame Thing Hyle) : Prop :=
  (∀ x, f.broadMotion x → f.hasHyle x ∧ f.specialMotion x) ∧
  (∀ x, f.hasHyle x → f.specialMotion x ∧ f.broadMotion x) ∧
  (∀ x, f.specialMotion x → f.hasHyle x ∧ f.broadMotion x)

theorem triple_coimplication_of_broad_motion_hyle_and_special_motion
    {Thing Hyle : Type} (f : Frame Thing Hyle) : Goal f := by
  obtain ⟨h, hh, hAll⟩ := W10.universal_first_hyle_precedes_every_realized_thing f.toFrame
  refine ⟨?_, ?_, ?_⟩
  · intro x hb
    have hr := f.broadMotionIsRealized x hb
    have hc := (hAll x hr).1
    have hhx := f.carriedByFirstHyleIsHyle h x hh hc
    exact ⟨hhx, f.hyleHasSpecialMotion x hhx⟩
  · intro x hhx
    have hs := f.hyleHasSpecialMotion x hhx
    exact ⟨hs, f.specialMotionHasBroadMotion x hs⟩
  · intro x hs
    exact ⟨f.specialMotionHasHyle x hs, f.specialMotionHasBroadMotion x hs⟩

#print axioms triple_coimplication_of_broad_motion_hyle_and_special_motion
end W15

namespace W16
structure Frame where
  formExplanation : Prop
  hyleExplanation : Prop
  externalCause : W14.CauseKind → Prop
  noFormExplanation : ¬ formExplanation
  noHyleExplanation : ¬ hyleExplanation
  causeFrame : W14.Frame
  sameCauseClaim : ∀ k, externalCause k ↔ causeFrame.causeClaim k

def Goal (f : Frame) : Prop :=
  ¬ f.formExplanation ∧ ¬ f.hyleExplanation ∧ ∀ k, ¬ f.externalCause k

theorem intrinsic_and_defined_external_explanations_are_closed (f : Frame) : Goal f := by
  refine ⟨f.noFormExplanation, f.noHyleExplanation, ?_⟩
  intro k hk
  have hcause : f.causeFrame.causeClaim k := (f.sameCauseClaim k).mp hk
  exact W14.exhaustive_defined_cause_classes_are_closed f.causeFrame k hcause

#print axioms intrinsic_and_defined_external_explanations_are_closed
end W16

end WaslFasl.RemainingUniversalClaimsClosure
