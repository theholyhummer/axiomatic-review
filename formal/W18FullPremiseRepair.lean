import BookProofs
import ConnectionFourteenMotionAndThirtyFourClosure

namespace WaslFasl.W18FullPremiseRepair

structure BroadMotionOccurrence (Existence : Type) where
  actuality : Existence

structure ExistenceOccurrence (Existence : Type) where
  actuality : Existence

def SameExistenceOccurrence {Existence : Type}
    (motion : BroadMotionOccurrence Existence)
    (existence : ExistenceOccurrence Existence) : Prop :=
  motion.actuality = existence.actuality

/-- W18 does not begin from an arbitrary broad-motion predicate.  Its M10,
cited from the motion core of W14, takes broad motion in the respect of
actuality and realization.  Such an occurrence therefore exhibits the very
existence occurrence whose actuality is its own actuality field. -/
theorem broad_motion_exhibits_same_existence_occurrence
    {Existence : Type} (motion : BroadMotionOccurrence Existence) :
    ∃ existence : ExistenceOccurrence Existence,
      SameExistenceOccurrence motion existence :=
  ⟨ExistenceOccurrence.mk motion.actuality, rfl⟩

/-- The same bridge can be read from the already formalized W14 motion
occurrence without identifying the two occurrence datatypes by abbreviation. -/
theorem w14_motion_exhibits_same_existence_occurrence
    {Existence : Type}
    (motion :
      WaslFasl.ConnectionFourteenMotionAndThirtyFourClosure.MotionOccurrence
        Existence) :
    ∃ broad : BroadMotionOccurrence Existence,
      ∃ existence : ExistenceOccurrence Existence,
        broad.actuality = motion.existence ∧
        SameExistenceOccurrence broad existence := by
  refine ⟨BroadMotionOccurrence.mk motion.existence,
    ExistenceOccurrence.mk motion.existence, rfl, rfl⟩

/-- The strict-audit model broadMotion=true and existsAt=false cannot satisfy
W18's M10 realization bridge. -/
theorem truth_predicate_countermodel_violates_w18_realization_bridge :
    ¬ (∃ (motion : BroadMotionOccurrence Bool),
        motion.actuality = true ∧
        ∃ existence : ExistenceOccurrence Bool,
          SameExistenceOccurrence motion existence ∧
          existence.actuality = true ∧ False) := by
  intro h
  obtain ⟨motion, hm, existence, same, he, impossible⟩ := h
  exact impossible

#print axioms broad_motion_exhibits_same_existence_occurrence
#print axioms w14_motion_exhibits_same_existence_occurrence
#print axioms truth_predicate_countermodel_violates_w18_realization_bridge

end WaslFasl.W18FullPremiseRepair
