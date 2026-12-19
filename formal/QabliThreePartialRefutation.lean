import Init

namespace T5CoverageCounterexample

inductive Resource where
  | cited

inductive Branch where
  | refused
  | live

def inMaterial : Resource → Prop := fun _ => False
def inBranch : Branch → Resource → Prop
  | .refused, _ => False
  | .live, _ => True

theorem allCitedResourcesCovered :
    ∀ r, inMaterial r ∨ ∃ b, inBranch b r :=
  fun _ => Or.inr ⟨Branch.live, True.intro⟩

theorem oneBranchRefused :
    ∀ r, ¬ inBranch Branch.refused r :=
  fun _ h => h

theorem otherBranchWitness :
    inBranch Branch.live Resource.cited := True.intro

theorem noMaterialAtCited :
    ¬ inMaterial Resource.cited := id

theorem partialRejectionDoesNotSuffice :
    ¬ ((∀ r, inMaterial r ∨ ∃ b, inBranch b r) →
      (∀ r, ¬ inBranch Branch.refused r) → inMaterial Resource.cited) :=
  fun h => noMaterialAtCited (h allCitedResourcesCovered oneBranchRefused)

#print axioms partialRejectionDoesNotSuffice

end T5CoverageCounterexample
