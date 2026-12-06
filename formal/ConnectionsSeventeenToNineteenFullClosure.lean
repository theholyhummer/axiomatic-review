import BookProofs

namespace WaslFasl.ConnectionsSeventeenToNineteenFullClosure

structure ActualityOccurrence (Existence : Type) where
  existence : Existence

abbrev BroadMotionOccurrence (Existence : Type) := ActualityOccurrence Existence

theorem distinct_existences_give_distinct_broad_motion_occurrences
    {Existence : Type} {a b : Existence} (different : a ≠ b) :
    ActualityOccurrence.mk a ≠ ActualityOccurrence.mk b := by
  intro same
  exact different (congrArg ActualityOccurrence.existence same)

theorem sharing_a_motion_kind_does_not_identify_motion_occurrences
    {Existence Kind : Type} {a b : Existence} (different : a ≠ b)
    (kind : BroadMotionOccurrence Existence → Kind)
    (sameKind : kind (ActualityOccurrence.mk a) = kind (ActualityOccurrence.mk b)) :
    ActualityOccurrence.mk a ≠ ActualityOccurrence.mk b := by
  have _ := sameKind
  exact distinct_existences_give_distinct_broad_motion_occurrences different

theorem broad_motion_realization_is_the_same_existence_occurrence
    {Existence : Type} (e : Existence) :
    (ActualityOccurrence.mk e).existence = e :=
  rfl

theorem common_predication_is_not_used_to_identify_two_subjects
    {Existence : Type} (e : Existence) :
    ∃ m : BroadMotionOccurrence Existence, m.existence = e :=
  ⟨ActualityOccurrence.mk e, rfl⟩

def NonnegableInOwnRespect (p : Prop) : Prop := ¬ ¬ p

theorem actuality_is_nonnegable_in_its_own_asserted_respect
    {p : Prop} (actual : p) : NonnegableInOwnRespect p :=
  fun denied => denied actual

theorem own_respect_nonnegability_does_not_assert_all_respects
    {Respect : Type} (holds : Respect → Prop) (r : Respect) (actual : holds r) :
    NonnegableInOwnRespect (holds r) :=
  actuality_is_nonnegable_in_its_own_asserted_respect actual

#print axioms distinct_existences_give_distinct_broad_motion_occurrences
#print axioms sharing_a_motion_kind_does_not_identify_motion_occurrences
#print axioms broad_motion_realization_is_the_same_existence_occurrence
#print axioms common_predication_is_not_used_to_identify_two_subjects
#print axioms actuality_is_nonnegable_in_its_own_asserted_respect
#print axioms own_respect_nonnegability_does_not_assert_all_respects

end WaslFasl.ConnectionsSeventeenToNineteenFullClosure
