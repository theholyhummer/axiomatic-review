namespace GenericNecessityWitness
inductive Resource | first | second deriving DecidableEq
inductive Individual | a | b deriving DecidableEq
def Actual : Resource → Individual → Prop
  | .first, .a => True
  | .second, .b => True
  | _, _ => False
theorem resource_exhaustive (r : Resource) : r = .first ∨ r = .second := by
  cases r
  · exact Or.inl rfl
  · exact Or.inr rfl
theorem individual_exhaustive (x : Individual) : x = .a ∨ x = .b := by
  cases x
  · exact Or.inl rfl
  · exact Or.inr rfl
def Necessary (x : Individual) : Prop := ∀ r, Actual r x
def LocalNoNegation (r : Resource) (x : Individual) : Prop :=
  Actual r x ∧ ¬ (Actual r x ∧ ¬ Actual r x)
theorem every_resource_local_actual : ∀ r, ∃ x, LocalNoNegation r x := by
  intro r
  cases r
  · exact ⟨.a, trivial, fun h => h.2 h.1⟩
  · exact ⟨.b, trivial, fun h => h.2 h.1⟩
theorem no_individual_necessary : ¬ ∃ x, Necessary x := by
  intro ⟨x,h⟩
  cases x
  · exact h .second
  · exact h .first
theorem no_necessary_in_either_branch (bySelf byOther : Individual → Prop) :
    ¬ ∃ x, Necessary x ∧ (bySelf x ∨ byOther x) := by
  intro h
  obtain ⟨x, hx, _⟩ := h
  exact no_individual_necessary ⟨x, hx⟩
theorem refutation_of_entailment :
    (∀ r, ∃ x, LocalNoNegation r x) ∧ ¬ ∃ x, Necessary x :=
  ⟨every_resource_local_actual,no_individual_necessary⟩
#print axioms resource_exhaustive
#print axioms individual_exhaustive
#print axioms every_resource_local_actual
#print axioms no_individual_necessary
#print axioms no_necessary_in_either_branch
#print axioms refutation_of_entailment
end GenericNecessityWitness
-- Lean 4.19.0 --trust=0, observed prior to reset
-- 'GenericNecessityWitness.resource_exhaustive' does not depend on any axioms
-- 'GenericNecessityWitness.individual_exhaustive' does not depend on any axioms
-- 'GenericNecessityWitness.every_resource_local_actual' does not depend on any axioms
-- 'GenericNecessityWitness.no_individual_necessary' does not depend on any axioms
-- 'GenericNecessityWitness.no_necessary_in_either_branch' does not depend on any axioms
-- 'GenericNecessityWitness.refutation_of_entailment' does not depend on any axioms
