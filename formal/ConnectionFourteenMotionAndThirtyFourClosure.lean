import BookProofs

namespace WaslFasl.ConnectionFourteenMotionAndThirtyFourClosure

structure MotionOccurrence (Existence : Type) where
  existence : Existence

def ExistentiallyActual {Existence : Type} (e : Existence) : Prop :=
  ∃ m : MotionOccurrence Existence, m.existence = e

theorem motion_occurrence_is_existentially_actual
    {Existence : Type} (m : MotionOccurrence Existence) :
    ExistentiallyActual m.existence :=
  ⟨m, rfl⟩

structure TotalState (Intrinsic Relation : Type) where
  intrinsic : Intrinsic
  relation : Relation

theorem relation_change_changes_total_state
    {Stage Intrinsic Relation : Type}
    (intrinsic : Stage → Intrinsic) (relation : Stage → Relation)
    {a b : Stage} (changed : relation a ≠ relation b) :
    TotalState.mk (intrinsic a) (relation a) ≠
      TotalState.mk (intrinsic b) (relation b) := by
  intro same
  exact changed (congrArg TotalState.relation same)

theorem distinct_instant_realizations_are_not_one_occurrence
    {Existence : Type} {a b : Existence} (different : a ≠ b) :
    MotionOccurrence.mk a ≠ MotionOccurrence.mk b := by
  intro same
  exact different (congrArg MotionOccurrence.existence same)

def ConstitutiveBearer {Existence : Type}
    (bearer : Existence) (motion : MotionOccurrence Existence) : Prop :=
  bearer = motion.existence

theorem a_distinct_bearer_is_not_the_constitutive_referent
    {Existence : Type} (motion : MotionOccurrence Existence) {bearer : Existence}
    (different : bearer ≠ motion.existence) :
    ¬ ConstitutiveBearer bearer motion := by
  intro h
  exact different h

abbrev RealTime (Flow : Type) := Flow

structure ApparentTime (Flow Appearance : Type) where
  flow : Flow
  appearance : Appearance

structure MeasuredTime (Flow Measure : Type) where
  flow : Flow
  measure : Measure

theorem real_time_is_flow {Flow : Type} (flow : Flow) :
    (flow : RealTime Flow) = flow :=
  rfl

theorem measurement_preserves_underlying_flow
    {Flow Measure : Type} (m : MeasuredTime Flow Measure) :
    ∃ flow : Flow, m.flow = flow :=
  ⟨m.flow, rfl⟩

#print axioms motion_occurrence_is_existentially_actual
#print axioms relation_change_changes_total_state
#print axioms distinct_instant_realizations_are_not_one_occurrence
#print axioms a_distinct_bearer_is_not_the_constitutive_referent
#print axioms real_time_is_flow
#print axioms measurement_preserves_underlying_flow

end WaslFasl.ConnectionFourteenMotionAndThirtyFourClosure
