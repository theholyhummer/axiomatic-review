import Std
namespace UniversalRenewal
inductive Thing | fixed | changing deriving DecidableEq
inductive Stage | early | late deriving DecidableEq
inductive State | fixedState | beforeState | afterState deriving DecidableEq
def Actual (_ : Thing) (_ : Stage) : Prop := True
def StateOf : Thing → Stage → State
 | .fixed, _ => .fixedState
 | .changing, .early => .beforeState
 | .changing, .late => .afterState
def RelationToOther (_ : Thing) (t : Stage) : Bool := match t with
 | .early => false
 | .late => true
def Renewal (x : Thing) : Prop := StateOf x .early ≠ StateOf x .late
theorem allActual : ∀ x t, Actual x t := by intros; exact trivial
theorem distinctThingStates : ∀ t, StateOf .fixed t ≠ StateOf .changing t := by
 intro t
 cases t <;> intro h <;> exact State.noConfusion h
theorem actualFixedDoesNotRenew : Actual .fixed .early ∧ Actual .fixed .late ∧ ¬ Renewal .fixed := by
 refine ⟨trivial,trivial,?_⟩; intro h; exact h rfl
theorem otherRelationChangesButStateFixed :
 RelationToOther .fixed .early ≠ RelationToOther .fixed .late ∧ ¬ Renewal .fixed := by
 refine ⟨?_,actualFixedDoesNotRenew.2.2⟩
 intro h; exact Bool.noConfusion h
theorem actualChange : Renewal .changing := by
 intro h; exact State.noConfusion h
theorem actualAndWorldChangeNotUniversalRenewal :
  (∀ x t, Actual x t) ∧ (∃ x, Renewal x) ∧ ¬ (∀ x, Renewal x) := by
 refine ⟨allActual,⟨.changing,actualChange⟩,?_⟩
 intro h; exact actualFixedDoesNotRenew.2.2 (h .fixed)
-- Arbitrary dense or continuous indexing does not force a nonconstant state map.
def ConstantState {T : Type} (_ : T) : State := .fixedState
theorem arbitraryTimeDomainStillConstant {T : Type} (s t : T) :
  ConstantState s = ConstantState t := rfl
-- A dynamic occurrence can be continuously selfsame in *truth of existence*.
-- Existence predication and ordered intrinsic distinction are independent data.
theorem renewalFromActualOrderedDifference
  {X T S : Type} (actual : X → T → Prop) (state : X → T → S)
  (earlier : T → T → Prop) (x : X) (a b : T)
  (h₁ : actual x a) (h₂ : actual x b) (h₃ : earlier a b)
  (hd : state x a ≠ state x b) :
  ∃ u v, actual x u ∧ actual x v ∧ earlier u v ∧ state x u ≠ state x v :=
  ⟨a,b,h₁,h₂,h₃,hd⟩
#print axioms allActual
#print axioms distinctThingStates
#print axioms actualFixedDoesNotRenew
#print axioms otherRelationChangesButStateFixed
#print axioms actualChange
#print axioms actualAndWorldChangeNotUniversalRenewal
#print axioms arbitraryTimeDomainStillConstant
#print axioms renewalFromActualOrderedDifference
end UniversalRenewal