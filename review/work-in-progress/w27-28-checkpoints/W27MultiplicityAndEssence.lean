namespace W27MultiplicityAndEssence
inductive Flux where | a | b deriving DecidableEq
inductive Meaning where | existence | flow | formA | formB | shared deriving DecidableEq
open Flux Meaning
def occurrence (x : Flux) : Flux := x
-- Shared predication of "exists" and "flux" is not a what-it-is constituent.
def predicates (_ : Flux) (_ : Meaning) : Prop := True
def separateEssence : Flux → Meaning → Prop
  | a, formA => True
  | b, formB => True
  | _, _ => False
def sharedEssence : Flux → Meaning → Prop
  | a, formA => True
  | b, formB => True
  | _, shared => True
  | _, _ => False
def commonIntrinsic (M : Flux → Meaning → Prop) : Prop :=
  ∃ p, M a p ∧ M b p
theorem sameNumericalDistinction : a ≠ b ∧ ∀ x y, occurrence x = occurrence y → x = y := by
  exact ⟨(fun h => Flux.noConfusion h),fun _ _ h => h⟩
theorem sameCommonPredication : ∀ x, predicates x existence ∧ predicates x flow := by
  intro x; exact ⟨trivial,trivial⟩
theorem existenceExcludedBothCases :
    ∀ x, ¬ separateEssence x existence ∧ ¬ sharedEssence x existence := by
  intro x
  cases x <;> exact ⟨id,id⟩
theorem flowPredicateNotEssenceInBothCases :
    ∀ x, ¬ separateEssence x flow ∧ ¬ sharedEssence x flow := by
  intro x
  cases x <;> exact ⟨id,id⟩
theorem separateCaseNoCommonIntrinsic : ¬ commonIntrinsic separateEssence := by
  intro ⟨p,ha,hb⟩
  cases p <;> first | exact ha | exact hb
theorem sharedCaseCommonIntrinsic : commonIntrinsic sharedEssence := by
  exact ⟨shared,trivial,trivial⟩
theorem sameDataDifferentIntrinsicOutcome :
    (a ≠ b) ∧ (∀ x, predicates x existence ∧ predicates x flow) ∧
    (∀ x, ¬ separateEssence x existence ∧ ¬ sharedEssence x existence) ∧
    (¬ commonIntrinsic separateEssence) ∧ commonIntrinsic sharedEssence := by
  exact ⟨sameNumericalDistinction.1,sameCommonPredication,existenceExcludedBothCases,
    separateCaseNoCommonIntrinsic,sharedCaseCommonIntrinsic⟩
#print axioms sameNumericalDistinction
#print axioms sameCommonPredication
#print axioms existenceExcludedBothCases
#print axioms flowPredicateNotEssenceInBothCases
#print axioms separateCaseNoCommonIntrinsic
#print axioms sharedCaseCommonIntrinsic
#print axioms sameDataDifferentIntrinsicOutcome
end W27MultiplicityAndEssence