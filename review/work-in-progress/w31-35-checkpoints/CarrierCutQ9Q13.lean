import Std
namespace CarrierCut
universe u v
variable {X : Type u} {R : Type v}
inductive Ends (Terminal : X → Prop) (Bears : X → X → Prop) : X → Prop
 | terminal {x} : Terminal x → Ends Terminal Bears x
 | step {b x} : Bears b x → Ends Terminal Bears b → Ends Terminal Bears x
def Complete (Root : X → Prop) (Inputs : R → X → Prop)
    (Out : R → X) (x : X) : Prop :=
  ∀ P : X → Prop, (∀ y, Root y → P y) →
    (∀ r, (∀ y, Inputs r y → P y) → P (Out r)) → P x
theorem terminalFromTypedMandatoryCarrier
 (Terminal Root : X → Prop) (Bears : X → X → Prop)
 (Inputs : R → X → Prop) (Out : R → X)
 (rootTerminal : ∀ x, Root x → Terminal x)
 (ruleCarrierOrTerminal : ∀ r, Terminal (Out r) ∨
     ∃ b, Inputs r b ∧ Bears b (Out r))
 (x : X) (complete : Complete Root Inputs Out x) : Ends Terminal Bears x := by
   apply complete (Ends Terminal Bears)
   · intro y hy
     exact Ends.terminal (rootTerminal y hy)
   · intro r hy
     cases ruleCarrierOrTerminal r with
     | inl h => exact Ends.terminal h
     | inr h =>
       obtain ⟨b, hb, hc⟩ := h
       exact Ends.step hc (hy b hb)

def ChainTerminal (_ : Nat) : Prop := False
def ChainBears (b x : Nat) : Prop := b = x + 1
def Actual (_ : Nat) : Prop := True
theorem allActual : ∀ x : Nat, Actual x := by intro x; exact trivial
theorem directCarrierActual : ∀ x : Nat, ∃ b, ChainBears b x ∧ Actual b := by
  intro x; exact ⟨x+1,rfl,trivial⟩
theorem strictCarrier : ∀ b x, ChainBears b x → x < b := by
  intro b x h; subst b; exact Nat.lt_succ_self x
theorem noTerminalChain : ∀ x, ¬ Ends ChainTerminal ChainBears x := by
  intro x h; induction h with
  | terminal h => exact h
  | step hc parent ih => exact ih
def Rootless (_ : Nat) : Prop := False
def Input (r x : Nat) : Prop := x = r+1
def O (r : Nat) : Nat := r
theorem allPresentRule : ∀ r, (∀ x, Input r x → Actual x) → Actual (O r) := by
  intro r h; exact trivial
theorem absentRule : ∀ r, (∀ x, Input r x → False) → False := by
  intro r h; exact h (r+1) rfl
theorem actualNotSufficientMaterial : ∀ x, ¬ Complete (R:=Nat) Rootless Input O x := by
  intro x h
  exact h (fun _ => False) (fun _ hz => hz) absentRule

inductive Item | root | acc (n : Nat) deriving DecidableEq
def RT : Item → Prop := fun x => x = .root
def B : Item → Item → Prop
 | .acc b, .acc x => b = x + 1
 | _, _ => False
def I (_ : Nat) (x : Item) : Prop := x = .root
def O2 (n : Nat) : Item := .acc n
theorem untypedComplete (n : Nat) : Complete (R:=Nat) RT I O2 (.acc n) := by
  intro P hr hl
  apply hl n
  intro y hy
  exact hr y hy
theorem bearerAcyclicWitness (b x : Item) (h : B b x) : ∃ n m, x = .acc n ∧ b = .acc m ∧ n < m := by
 cases b with
 | root => cases x <;> cases h
 | acc m =>
   cases x with
   | root => cases h
   | acc n =>
     refine ⟨n,m,rfl,rfl,?_⟩
     change m = n+1 at h
     subst m; exact Nat.lt_succ_self n
theorem everyEndedIsRoot (x : Item) (h : Ends RT B x) : x = .root := by
  induction h with
  | terminal h => exact h
  | step hb h ih =>
    rw [ih] at hb
    cases x <;> cases hb
theorem noTypedEnd (n : Nat) : ¬ Ends RT B (.acc n) := by
  intro h
  exact Item.noConfusion (everyEndedIsRoot (.acc n) h)
theorem fullMaterialUntypedInsufficient : ∀ n, Complete (R:=Nat) RT I O2 (.acc n) ∧ ¬ Ends RT B (.acc n) :=
 fun n => ⟨untypedComplete n,noTypedEnd n⟩

#print axioms terminalFromTypedMandatoryCarrier
#print axioms allActual
#print axioms directCarrierActual
#print axioms strictCarrier
#print axioms noTerminalChain
#print axioms allPresentRule
#print axioms absentRule
#print axioms actualNotSufficientMaterial
#print axioms untypedComplete
#print axioms bearerAcyclicWitness
#print axioms everyEndedIsRoot
#print axioms noTypedEnd
#print axioms fullMaterialUntypedInsufficient
end CarrierCut