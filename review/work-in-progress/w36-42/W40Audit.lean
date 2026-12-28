import Init
set_option autoImplicit false
namespace W40Audit
-- Two representations with a specified preservation criterion.
def order (a b : Bool) : Bool := (!a) && b
def reverseOrder (a b : Bool) : Bool := order b a
def encodeA (a : Bool) : Nat := if a then 2 else 1
def encodeB (a : Bool) : Nat := if a then 9 else 4
def orderA (a b : Bool) : Prop := encodeA a < encodeA b
def orderB (a b : Bool) : Prop := encodeB a < encodeB b
theorem preserveOrderThroughRepresentation (a b : Bool) : orderA a b ↔ orderB a b := by
  unfold orderA orderB encodeA encodeB
  cases a <;> cases b <;> decide
theorem relationPossibilityNotUniversal :
    order false true = true ∧ order true false = false := by decide
theorem orderAndReverseDistinct :
    order false true ≠ reverseOrder false true := by
  change true ≠ false
  decide
-- One actual instance or no sensory instances does not alter the represented predicate.
structure FormalState where
  left : Bool
  right : Bool
  sensoryActual : Bool
def correctForm (s : FormalState) : Prop := order s.left s.right = true
def st0 : FormalState := ⟨false,true,false⟩
def st1 : FormalState := ⟨false,true,true⟩
theorem formWithoutSensoryActual :
    correctForm st0 ∧ correctForm st1 ∧ st0.sensoryActual=false ∧ st1.sensoryActual=true :=
  ⟨rfl,rfl,rfl,rfl⟩
theorem noEntailmentFromPNCAlone :
    ∃ p q : Bool, p=true ∧ q=false ∧ ¬ (p=true ∧ p=false) ∧ ¬ (q=true ∧ q=false) := by
  refine ⟨true,false,rfl,rfl,?_,?_⟩
  · intro h; cases h.2
  · intro h; cases h.1
theorem modusPonens (P Q : Prop) (h : P → Q) (p : P) : Q := h p
theorem necessityUnderCondition (P Q : Prop) (h : P → Q) : ¬ (P ∧ ¬ Q) :=
  fun k => k.2 (h k.1)
def historyA (_ : Nat) : Bool := true
def historyB (n : Nat) : Bool := if n < 3 then true else false
theorem sameObservedDifferentUnobserved :
    historyA 0=historyB 0 ∧ historyA 1=historyB 1 ∧ historyA 2=historyB 2 ∧
    historyA 3≠historyB 3 := by decide
def commonFeature (x : Bool × Bool) : Bool := x.1
theorem commonNotNumericIdentity :
    ∃ a b : Bool × Bool, a≠b ∧ commonFeature a=commonFeature b := by
  refine ⟨(true,false),(true,true),?_,rfl⟩
  intro h
  have e := congrArg Prod.snd h
  cases e
theorem arbitraryApplication (P : Bool → Prop) (h : ∀ x, P x) (x : Bool) : P x := h x
-- A zero-place predicate can be represented as a map on the one empty tuple.
def nullaryTrue (_ : Unit) : Bool := true
theorem nullaryEvaluation : nullaryTrue () = true := rfl
theorem sameTruthNotEntailment :
    ∃ f g : Bool → Bool, f false=true ∧ g false=true ∧ f true=true ∧ g true=false :=
  ⟨fun _=>true,fun x=>!x,rfl,rfl,rfl,rfl⟩
#print axioms preserveOrderThroughRepresentation
#print axioms relationPossibilityNotUniversal
#print axioms orderAndReverseDistinct
#print axioms formWithoutSensoryActual
#print axioms noEntailmentFromPNCAlone
#print axioms modusPonens
#print axioms necessityUnderCondition
#print axioms sameObservedDifferentUnobserved
#print axioms commonNotNumericIdentity
#print axioms arbitraryApplication
#print axioms nullaryEvaluation
#print axioms sameTruthNotEntailment
end W40Audit
