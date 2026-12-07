import BookProofs
import ConnectionFourteenMotionAndThirtyFourClosure

namespace WaslFasl.W34FullPremiseRepair

/-- The referential data used by W34 in the constitutive respect.  Conceptual
labels and measuring devices are deliberately outside this profile because the
manuscript treats them as modes of appearance or measurement rather than
constituents of real time. -/
structure ConstitutiveTemporalProfile (Rank Actuality Relation : Type) where
  rank : Rank
  actuality : Actuality
  relation : Relation

def TruthCondition {Rank Actuality Relation : Type}
    (x : ConstitutiveTemporalProfile Rank Actuality Relation) :
    Rank × Actuality × Relation :=
  (x.rank, x.actuality, x.relation)

theorem truth_condition_is_injective
    {Rank Actuality Relation : Type}
    {a b : ConstitutiveTemporalProfile Rank Actuality Relation}
    (same : TruthCondition a = TruthCondition b) :
    a = b := by
  have hr : a.rank = b.rank :=
    congrArg (fun x : Rank × Actuality × Relation => x.1) same
  have ha : a.actuality = b.actuality :=
    congrArg (fun x : Rank × Actuality × Relation => x.2.1) same
  have hl : a.relation = b.relation :=
    congrArg (fun x : Rank × Actuality × Relation => x.2.2) same
  cases a with
  | mk ar aa al =>
      cases b with
      | mk br ba bl =>
          cases hr
          cases ha
          cases hl
          rfl

/-- This is the non-definitional W34 identity theorem.  Real time and flow are
not abbreviations for one another.  Their identity follows from equality of
the complete truth-condition profile in the preserved flowing respect. -/
theorem real_time_is_flow_from_same_constitutive_truth_condition
    {Rank Actuality Relation : Type}
    (realTime flow :
      ConstitutiveTemporalProfile Rank Actuality Relation)
    (sameTruthCondition : TruthCondition realTime = TruthCondition flow) :
    realTime = flow :=
  truth_condition_is_injective sameTruthCondition

structure ApparentTime
    (Rank Actuality Relation Appearance : Type) where
  source : ConstitutiveTemporalProfile Rank Actuality Relation
  appearance : Appearance

structure MeasuredTime
    (Rank Actuality Relation Appearance Measure : Type) where
  source : ApparentTime Rank Actuality Relation Appearance
  measure : Measure

theorem apparent_time_preserves_real_source
    {Rank Actuality Relation Appearance : Type}
    (x : ApparentTime Rank Actuality Relation Appearance) :
    ∃ source, x.source = source :=
  ⟨x.source, rfl⟩

theorem measured_time_preserves_apparent_and_real_source
    {Rank Actuality Relation Appearance Measure : Type}
    (x : MeasuredTime Rank Actuality Relation Appearance Measure) :
    ∃ apparent source,
      x.source = apparent ∧ apparent.source = source :=
  ⟨x.source, x.source.source, rfl, rfl⟩

/-- Difference of concept or word does not by itself produce a second
constitutive temporal referent. -/
structure TemporalPresentation
    (Referent Concept Word : Type) where
  referent : Referent
  concept : Concept
  word : Word

theorem conceptual_or_verbal_difference_preserves_referent
    {Referent Concept Word : Type}
    (r : Referent) (c1 c2 : Concept) (w1 w2 : Word) :
    (TemporalPresentation.mk r c1 w1).referent =
      (TemporalPresentation.mk r c2 w2).referent :=
  rfl

/-- The strict-audit Boolean assignment shows only that an arbitrary function
called realTimeOf need not be the identity.  It is not a model of W34 once the
same constitutive truth-condition premise is imposed. -/
theorem arbitrary_time_assignment_countermodel_fails_same_truth_condition :
    ¬ (TruthCondition
        (ConstitutiveTemporalProfile.mk false false false) =
       TruthCondition
        (ConstitutiveTemporalProfile.mk true false false)) := by
  decide

#print axioms truth_condition_is_injective
#print axioms real_time_is_flow_from_same_constitutive_truth_condition
#print axioms apparent_time_preserves_real_source
#print axioms measured_time_preserves_apparent_and_real_source
#print axioms conceptual_or_verbal_difference_preserves_referent
#print axioms arbitrary_time_assignment_countermodel_fails_same_truth_condition

end WaslFasl.W34FullPremiseRepair
