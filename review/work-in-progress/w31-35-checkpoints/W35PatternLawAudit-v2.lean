namespace W35PatternLawAudit
inductive Output where | a | b
inductive Selector where | a | b
def HasHyle (_ : Selector) : Prop := True
def Potential (_ : Output) : Prop := True
def Appears : Selector → Output → Prop
  | .a, .a => True
  | .b, .b => True
  | _, _ => False

theorem everyAppearanceRequiresHyle :
    ∀ s p, Appears s p → HasHyle s := fun _ _ _ => True.intro
theorem sameCapacityDifferentOutputs :
    Potential Output.a ∧ Potential Output.b ∧
    HasHyle Selector.a ∧ HasHyle Selector.b ∧
    Appears Selector.a Output.a ∧ Appears Selector.b Output.b ∧
    Output.a ≠ Output.b :=
  ⟨True.intro, True.intro, True.intro, True.intro, True.intro, True.intro,
    fun h => Output.noConfusion h⟩
theorem hyleRequirementDoesNotExcludeSelector :
    (∀ s p, Appears s p → HasHyle s) ∧
    ¬ (∀ s t p, HasHyle s → HasHyle t → Appears s p → Appears t p) :=
  ⟨everyAppearanceRequiresHyle,
    fun h => h Selector.a Selector.b Output.a True.intro True.intro True.intro⟩

def CommonLegalPossibility (_ : Output) : Prop := True
def UniformDistributionWeight (_ : Output) : Nat := 1
theorem fixedLawAllowsDistinctOutcomes :
    CommonLegalPossibility Output.a ∧ CommonLegalPossibility Output.b ∧
    UniformDistributionWeight Output.a = UniformDistributionWeight Output.b ∧
    Output.a ≠ Output.b :=
  ⟨True.intro, True.intro, rfl, fun h => Output.noConfusion h⟩
theorem commonAppearanceDoesNotIdentifySubjects :
    (∃ p q, p ≠ q ∧ Potential p ∧ Potential q) :=
  ⟨Output.a, Output.b, fun h => Output.noConfusion h, True.intro, True.intro⟩
theorem identityOfRelationPreservesItsVerdict {x y : Prop}
    (same : x = y) (h : x) : y := same ▸ h
theorem potentialDoesNotEntailActualAppearance :
    ∃ s p, Potential p ∧ ¬ Appears s p :=
  ⟨Selector.a, Output.b, True.intro, fun h => h⟩
end W35PatternLawAudit
#print axioms W35PatternLawAudit.everyAppearanceRequiresHyle
#print axioms W35PatternLawAudit.sameCapacityDifferentOutputs
#print axioms W35PatternLawAudit.hyleRequirementDoesNotExcludeSelector
#print axioms W35PatternLawAudit.fixedLawAllowsDistinctOutcomes
#print axioms W35PatternLawAudit.commonAppearanceDoesNotIdentifySubjects
#print axioms W35PatternLawAudit.identityOfRelationPreservesItsVerdict
#print axioms W35PatternLawAudit.potentialDoesNotEntailActualAppearance
