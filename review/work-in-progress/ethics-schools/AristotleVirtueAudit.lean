import Init
namespace AristotleVirtueAudit
structure M where
  distinctiveFunction : Bool
  functionExcellence : Bool
  numericMean : Bool
  suitableMeans : Bool
  mutualDispositions : Bool
  habituated : Bool
  contemplationBestByMeasure : Bool
  anotherCenter : Bool
  moralGood : Bool
  moralOught : Bool
  deriving DecidableEq

def x : M := ⟨true,true,true,true,true,true,true,true,true,true⟩
def y : M := ⟨true,true,true,true,true,true,true,true,false,false⟩
def allDescriptive (m : M) : Prop := m.distinctiveFunction = true ∧ m.functionExcellence = true ∧ m.numericMean = true ∧ m.suitableMeans = true ∧ m.mutualDispositions = true ∧ m.habituated = true ∧ m.contemplationBestByMeasure = true ∧ m.anotherCenter = true

theorem function_rank_not_sufficient : ¬ (∀ m : M, (m.distinctiveFunction = true ∧ m.functionExcellence = true) → m.moralGood = true) := by
  intro h; have bad := h y ⟨rfl,rfl⟩; contradiction

theorem numeric_mean_not_sufficient : ¬ (∀ m : M, m.numericMean = true → m.moralGood = true) := by
  intro h; have bad := h y rfl; contradiction

theorem means_not_sufficient_for_good_end : ¬ (∀ m : M, m.suitableMeans = true → m.moralGood = true) := by
  intro h; have bad := h y rfl; contradiction

theorem mutuality_not_sufficient : ¬ (∀ m : M, m.mutualDispositions = true → m.moralGood = true) := by
  intro h; have bad := h y rfl; contradiction

theorem habituation_not_sufficient : ¬ (∀ m : M, m.habituated = true → m.moralGood = true) := by
  intro h; have bad := h y rfl; contradiction

theorem comparative_measure_not_sufficient : ¬ (∀ m : M, m.contemplationBestByMeasure = true → m.moralGood = true) := by
  intro h; have bad := h y rfl; contradiction

theorem same_combined_description_different_ought : allDescriptive x ∧ allDescriptive y ∧ x.moralOught ≠ y.moralOught := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,by decide⟩

theorem all_descriptive_not_sufficient : ¬ (∀ m : M, allDescriptive m → m.moralOught = true) := by
  intro h; have bad := h y ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩; contradiction
#print axioms function_rank_not_sufficient
#print axioms numeric_mean_not_sufficient
#print axioms means_not_sufficient_for_good_end
#print axioms mutuality_not_sufficient
#print axioms habituation_not_sufficient
#print axioms comparative_measure_not_sufficient
#print axioms same_combined_description_different_ought
#print axioms all_descriptive_not_sufficient
end AristotleVirtueAudit
