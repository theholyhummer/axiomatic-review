import Init
set_option autoImplicit false
namespace W38Audit
-- Opposition concerns contents, not mere occurrence of two acts.
theorem noContradictoryTrue (P : Prop) : ¬ (P ∧ ¬ P) :=
  fun h => h.2 h.1
theorem reductioLocal (P Q : Prop) (h : P → Q ∧ ¬ Q) : ¬ P :=
  fun p => noContradictoryTrue Q (h p)
-- In the author's designated bivalent case exactly the four polar pairs.
theorem fourPairs (a b : Bool) :
    (a=true ∧ b=true) ∨ (a=true ∧ b=false) ∨
    (a=false ∧ b=true) ∨ (a=false ∧ b=false) := by
  cases a <;> cases b
  · exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · exact Or.inl ⟨rfl,rfl⟩
def truePositive (v : Bool) : Prop := v = true
def trueNegative (v : Bool) : Prop := v = false
theorem noDualTruth (v : Bool) : ¬ (truePositive v ∧ trueNegative v) := by
  intro h
  have e : true = false := h.1.symm.trans h.2
  cases e
-- Believing/reporting both contents can coexist with only one true content.
theorem bothReportsNotBothTrue :
    ∃ v reportP reportN : Bool, reportP=true ∧ reportN=true ∧
    truePositive v ∧ ¬ trueNegative v := by
  exact ⟨true,true,true,rfl,rfl,rfl, Bool.noConfusion⟩
-- A condition in a role is not an ontological type judgment.
structure Role where
  determinant : Bool
  dependentAccident : Bool
def necessaryInRole (r : Role) : Prop := r.determinant=true
theorem functionalNecessityDoesNotExcludeAccident :
    ∃ r : Role, necessaryInRole r ∧ r.dependentAccident=true :=
  ⟨⟨true,true⟩,rfl,rfl⟩
-- Identity in this context is sameness of the whole specified judgment.
structure Judgment where
  subject : Nat
  predicate : Nat
  aspect : Nat
def sameContent (a b : Judgment) : Prop :=
  a.subject=b.subject ∧ a.predicate=b.predicate ∧ a.aspect=b.aspect
theorem changedAspectBreaksContent (a b : Judgment) (h : a.aspect ≠ b.aspect) :
    ¬ sameContent a b := fun hh => h hh.2.2
theorem sameSubjectNotSameContent :
    ∃ a b : Judgment, a.subject=b.subject ∧ ¬ sameContent a b :=
  ⟨⟨0,0,0⟩,⟨0,0,1⟩,rfl,by intro h; cases h.2.2⟩
#print axioms noContradictoryTrue
#print axioms reductioLocal
#print axioms fourPairs
#print axioms noDualTruth
#print axioms bothReportsNotBothTrue
#print axioms functionalNecessityDoesNotExcludeAccident
#print axioms changedAspectBreaksContent
#print axioms sameSubjectNotSameContent
end W38Audit
