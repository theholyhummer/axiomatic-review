/- Two worlds share every antecedent fact. This is a logical countermodel to necessary→sufficient, not proof of actual libertarian freedom. Including outcome among conditions gives trivial analytic entailment, not antecedent cause. -/
namespace W20Choice
def state (_ : Bool) : Unit := ()
def chosen (w : Bool) : Prop := w = true
def antecedentNecessary (c : Unit → Prop) : Prop :=
  ∀ w, chosen w → c (state w)
def allAntecedentNecessary (w : Bool) : Prop :=
  ∀ c : Unit → Prop, antecedentNecessary c → c (state w)
theorem falseNotChosen : ¬ chosen false := by
  intro h
  cases h
theorem allPriorNecessaryArePreserved (w : Bool) :
    allAntecedentNecessary w := by
  intro c hc
  exact hc true rfl
theorem allNecessaryNotSufficient :
    (∀ w, allAntecedentNecessary w) ∧
    chosen true ∧ ¬ chosen false ∧ state true = state false :=
  ⟨allPriorNecessaryArePreserved,rfl,falseNotChosen,rfl⟩
theorem noPriorOnlySufficiency :
    ¬ (∀ w, allAntecedentNecessary w → chosen w) := by
  intro h
  exact falseNotChosen (h false (allPriorNecessaryArePreserved false))
def necessary (c : Bool → Prop) : Prop := ∀ w, chosen w → c w
def allNecessary (w : Bool) : Prop := ∀ c : Bool → Prop, necessary c → c w
theorem outcomeIncludedIsTrivial (w : Bool) :
    allNecessary w ↔ chosen w := by
  constructor
  · intro h
    exact h chosen (fun _ hc => hc)
  · intro h c hc
    exact hc w h
theorem sufficientAntecedentFixesChoice {S : Type}
    (st : Bool → S) (f : Bool → Prop) (g : S → Prop)
    (suff : ∀ w, g (st w) → f w) (same : st true = st false)
    (given : g (st true)) : f false := by
  apply suff false
  exact same ▸ given
theorem noAlternativeWithSameSufficiency {S : Type}
    (st : Bool → S) (f : Bool → Prop) (g : S → Prop)
    (suff : ∀ w, g (st w) → f w) (same : st true = st false)
    (given : g (st true)) : ¬ ¬ f false :=
  fun hn => hn (sufficientAntecedentFixesChoice st f g suff same given)
end W20Choice
#print axioms W20Choice.allPriorNecessaryArePreserved
#print axioms W20Choice.allNecessaryNotSufficient
#print axioms W20Choice.noPriorOnlySufficiency
#print axioms W20Choice.outcomeIncludedIsTrivial
#print axioms W20Choice.sufficientAntecedentFixesChoice
#print axioms W20Choice.noAlternativeWithSameSufficiency

/- actual Lean4.19 --stdin --trust=0:
'W20Choice.allPriorNecessaryArePreserved' does not depend on any axioms
'W20Choice.allNecessaryNotSufficient' does not depend on any axioms
'W20Choice.noPriorOnlySufficiency' does not depend on any axioms
'W20Choice.outcomeIncludedIsTrivial' does not depend on any axioms
'W20Choice.sufficientAntecedentFixesChoice' does not depend on any axioms
'W20Choice.noAlternativeWithSameSufficiency' does not depend on any axioms
-/
