import Std
namespace TerminalBridge
inductive EndPath : Nat → Prop
 | step {n : Nat} : EndPath (n+1) → EndPath n
-- No terminal constructor because all subjects in this witness are accidents.
theorem noEndpoint (n : Nat) : ¬ EndPath n := by
  intro h
  induction h with
  | step hp ih => exact ih

inductive Right | directWitness | occurrence (n : Nat) deriving DecidableEq
def Root : Right → Prop := fun x => x = .directWitness
def Input (_ : Nat) (x : Right) : Prop := x = .directWitness
def Out (n : Nat) : Right := .occurrence n
def Complete (x : Right) : Prop :=
  ∀ P : Right → Prop, (∀ q, Root q → P q) →
      (∀ n, (∀ q, Input n q → P q) → P (Out n)) → P x
theorem eachFactHasRightFromRoot (n : Nat) : Complete (.occurrence n) := by
  intro P hr hl
  apply hl n
  intro q h
  exact hr q h
def Actual (_ : Bool) (_ : Nat) : Prop := True
def Bearing (b x : Nat) : Prop := b = x+1
def Form (t : Bool) (x : Nat) : Prop := t = true ∧ x = 0
theorem actualPreserved (n : Nat) : Actual false n ∧ Actual true n := ⟨trivial,trivial⟩
theorem actualChangeSameSubject : Actual false 0 ∧ Actual true 0 ∧ ¬ Form false 0 ∧ Form true 0 := by
  refine ⟨trivial,trivial,?_,⟨rfl,rfl⟩⟩
  intro h; exact Bool.noConfusion h.1
theorem subjectHasCarrier (n : Nat) : ∃ b, Bearing b n ∧ Actual false b ∧ Actual true b :=
  ⟨n+1,rfl,trivial,trivial⟩
theorem fullyGroundedRightAndActualChangeNoBearerEndpoint :
  Complete (.occurrence 0) ∧ (Actual false 0 ∧ Actual true 0 ∧ ¬ Form false 0 ∧ Form true 0) ∧
    (∀ n, ∃ b, Bearing b n ∧ Actual false b ∧ Actual true b) ∧ ¬ EndPath 0 :=
  ⟨eachFactHasRightFromRoot 0,actualChangeSameSubject,subjectHasCarrier,noEndpoint 0⟩
#print axioms noEndpoint
#print axioms eachFactHasRightFromRoot
#print axioms actualPreserved
#print axioms actualChangeSameSubject
#print axioms subjectHasCarrier
#print axioms fullyGroundedRightAndActualChangeNoBearerEndpoint
end TerminalBridge