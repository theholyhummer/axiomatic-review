import Std
namespace SensoryCausality
inductive World | aligned | otherCause | internalOnly deriving DecidableEq
inductive Source | represented | alternative | internal deriving DecidableEq
def Present (_ : World) : Prop := True
def ExternalReferent : World → Prop
 | .aligned => True
 | .otherCause => True
 | .internalOnly => False
def CauseOf : World → Source
 | .aligned => .represented
 | .otherCause => .alternative
 | .internalOnly => .internal
def ActualCause (w : World) (s : Source) : Prop := CauseOf w = s
theorem everyWorldHasCause (w : World) : ∃ s, ActualCause w s := ⟨CauseOf w,rfl⟩
theorem presentWithRepresentedCause :
  Present .aligned ∧ ExternalReferent .aligned ∧ ActualCause .aligned .represented :=
  ⟨trivial,trivial,rfl⟩
theorem presentReferentButDifferentCause :
  Present .otherCause ∧ ExternalReferent .otherCause ∧ ¬ ActualCause .otherCause .represented := by
  refine ⟨trivial,trivial,?_⟩
  intro h; exact Source.noConfusion h
theorem absentReferentWithCause :
  Present .internalOnly ∧ ¬ ExternalReferent .internalOnly ∧ ∃ s, ActualCause .internalOnly s :=
  ⟨trivial,fun h=>h,everyWorldHasCause .internalOnly⟩
theorem presenceDoesNotEntailSpecificCause :
 ¬ ∀ w, Present w → ActualCause w .represented := by
  intro h; exact presentReferentButDifferentCause.2.2 (h .otherCause trivial)
theorem presenceDoesNotEntailReferent :
 ¬ ∀ w, Present w → ExternalReferent w := by
  intro h; exact absentReferentWithCause.2.1 (h .internalOnly trivial)
def Procedure (_ : World) : Nat := 1
theorem sameProcedureDespiteCausalDifference :
  Procedure .aligned = Procedure .otherCause ∧
  Procedure .aligned = Procedure .internalOnly ∧ CauseOf .aligned ≠ CauseOf .otherCause := by
  refine ⟨rfl,rfl,?_⟩;intro h;exact Source.noConfusion h
#print axioms everyWorldHasCause
#print axioms presentWithRepresentedCause
#print axioms presentReferentButDifferentCause
#print axioms absentReferentWithCause
#print axioms presenceDoesNotEntailSpecificCause
#print axioms presenceDoesNotEntailReferent
#print axioms sameProcedureDespiteCausalDifference
end SensoryCausality