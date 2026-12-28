import Lean
namespace W12Space
inductive R where | all | left | right deriving DecidableEq
def part (a b : R) : Prop := a=b ∨ b=R.all
def occ (_ : Unit) (r : R) : Prop := r=R.all
def fill (x : Unit) (r : R) : Prop := ∃ s, occ x s ∧ part r s
def properMat (x y : Unit) : Prop := x≠y
theorem typedModel : fill () R.left ∧ fill () R.right ∧ ¬ occ () R.left ∧ ¬ occ () R.right ∧ (∀ x : Unit, ¬ properMat x ()) := by
  refine ⟨⟨R.all,rfl,Or.inr rfl⟩,⟨R.all,rfl,Or.inr rfl⟩,by change R.left ≠ R.all; decide,by change R.right ≠ R.all; decide,?_⟩
  intro x
  cases x
  intro h
  exact h rfl
def thirdPart (_ : Unit) (r : R) : Prop := r=R.left ∨ r=R.right
theorem regionDistinction : part R.left R.all ∧ part R.right R.all ∧ R.left ≠ R.right := by
  exact ⟨Or.inr rfl,Or.inr rfl,by decide⟩
-- A relation can have two distinct relata at one fixed subject without
-- multiplying its subject. This is a formal model of the local claim only.
def touch (_ : Unit) (_ : Bool) : Prop := True
theorem twoContacts : touch () false ∧ touch () true ∧ false ≠ true := by
  exact ⟨True.intro,True.intro,by decide⟩
-- One concrete integer-scaled midpoint witness; the general real argument remains in Arabic.
theorem midpointScaled : (2*1 : Int) < 1+4 ∧ (1+4 : Int) < 2*4 := by decide
#print axioms typedModel
#print axioms regionDistinction
#print axioms twoContacts
#print axioms midpointScaled
end W12Space
