namespace W27TruthSourceNotConstituent
inductive E where | a | b deriving DecidableEq
inductive R where | first | second deriving DecidableEq
inductive M where | existence | ownA | ownB deriving DecidableEq
open E R M
-- Actual subjects remain fixed across the two considered resources.
def actual (_ : E) (_ : R) : Prop := True
def essence : E → M → Prop
  | a, ownA => True
  | b, ownB => True
  | _, _ => False
def refersToSelf (x y : E) : Prop := x = y
def trueExistenceIndication (x : E) (r : R) : Prop :=
  refersToSelf x x ∧ actual x r
def commonIntrinsic : Prop := ∃ m, essence a m ∧ essence b m
theorem trueIndicationWithoutCommonIntrinsic :
    trueExistenceIndication a first ∧ trueExistenceIndication b first ∧ ¬ commonIntrinsic := by
  refine ⟨⟨rfl,trivial⟩,⟨rfl,trivial⟩,?_⟩
  intro ⟨m,h1,h2⟩
  cases m <;> first | exact h1 | exact h2
-- A true relational judgement can have its source in a changing relation
-- while the actual identities of both relata are preserved.
def related : E → E → R → Prop
  | a,b,first => True
  | _,_,_ => False
def relationSourceConstituent : Prop :=
  ∀ r, actual a r → related a b r
theorem trueRelationSourceWithBothActual :
    related a b first ∧ actual a first ∧ actual b first := by
  exact ⟨trivial,trivial,trivial⟩
theorem relationSourceRemovedWhileSubjectsRemain :
    ¬ related a b second ∧ actual a second ∧ actual b second := by
  exact ⟨id,trivial,trivial⟩
theorem relationTruthSourceNotNecessarilyConstituent :
    related a b first ∧ ¬ relationSourceConstituent := by
  refine ⟨trivial,?_⟩
  intro h; exact h second trivial
#print axioms trueIndicationWithoutCommonIntrinsic
#print axioms trueRelationSourceWithBothActual
#print axioms relationSourceRemovedWhileSubjectsRemain
#print axioms relationTruthSourceNotNecessarilyConstituent
end W27TruthSourceNotConstituent