import BookProofs
import ConnectionsSeventeenToNineteenFullClosure

namespace WaslFasl.ConnectionTwentyOneHalfFullClosure

def AppearancePotency {Flow : Type} (conceivable : Flow → Prop) (s : Flow) : Prop :=
  conceivable s

theorem every_thing_has_appearance_potency
    {Flow : Type} (isThing conceivable : Flow → Prop)
    (thingDefinition : ∀ s, isThing s → conceivable s) :
    ∀ s, isThing s → AppearancePotency conceivable s := by
  intro s hs
  exact thingDefinition s hs

theorem appearance_potency_does_not_assert_external_nonactuality
    {Flow : Type} (conceivable actual : Flow → Prop) {s : Flow}
    (canAppear : conceivable s) (isActual : actual s) :
    AppearancePotency conceivable s ∧ actual s :=
  ⟨canAppear, isActual⟩

open WaslFasl.ConnectionsSeventeenToNineteenFullClosure

def ExistentiallyActual {Existence : Type} (e : Existence) : Prop :=
  ∃ m : BroadMotionOccurrence Existence, m.existence = e

theorem every_broad_motion_occurrence_is_existentially_actual
    {Existence : Type} (m : BroadMotionOccurrence Existence) :
    ExistentiallyActual m.existence :=
  ⟨m, rfl⟩

theorem a_distinct_cause_does_not_remove_established_actuality
    {Existence Cause : Type}
    (m : BroadMotionOccurrence Existence)
    (cause : Cause) :
    ExistentiallyActual m.existence := by
  have _ := cause
  exact every_broad_motion_occurrence_is_existentially_actual m

theorem appearance_potency_and_existential_actuality_are_compatible
    {Existence : Type}
    (conceivable : BroadMotionOccurrence Existence → Prop)
    (m : BroadMotionOccurrence Existence)
    (canAppear : conceivable m) :
    AppearancePotency conceivable m ∧ ExistentiallyActual m.existence :=
  ⟨canAppear, every_broad_motion_occurrence_is_existentially_actual m⟩

#print axioms every_thing_has_appearance_potency
#print axioms appearance_potency_does_not_assert_external_nonactuality
#print axioms every_broad_motion_occurrence_is_existentially_actual
#print axioms a_distinct_cause_does_not_remove_established_actuality
#print axioms appearance_potency_and_existential_actuality_are_compatible

end WaslFasl.ConnectionTwentyOneHalfFullClosure
