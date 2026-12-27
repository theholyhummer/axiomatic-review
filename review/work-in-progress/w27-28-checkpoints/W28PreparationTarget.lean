namespace W28PreparationTarget
structure Readiness (Receiver Act : Type) where
  receiver : Receiver
  target : Act
  realized : Act → Prop
  beforeTarget : ¬ realized target

def readyFor {R A : Type} (x : Readiness R A) (f : A) : Prop := x.target = f
def actualTitle {R A : Type} (x : Readiness R A) (f : A) : Prop := x.realized f

theorem readinessTargetDeterminate {R A : Type} (x : Readiness R A) :
    ∃ f, readyFor x f := by exact ⟨x.target,rfl⟩
theorem noOtherTargetSameReadiness {R A : Type} (x : Readiness R A) :
    ∀ f, readyFor x f → f = x.target := by
  intro f h; exact h.symm
theorem readinessDeterminateBeforeActualTitle {R A : Type} (x : Readiness R A) :
    readyFor x x.target ∧ ¬ actualTitle x x.target := by
  exact ⟨rfl,x.beforeTarget⟩
-- Same target identity does not determine the historical source of the readiness.
structure Occasion where
  prep : Readiness Unit Bool
  efficientSource : Bool
def prep : Readiness Unit Bool := ⟨(), true, (fun _ => False), id⟩
def o1 : Occasion := ⟨prep,false⟩
def o2 : Occasion := ⟨prep,true⟩
theorem targetCanBeFixedWithDifferentSource :
    o1.prep.target = o2.prep.target ∧ o1.efficientSource ≠ o2.efficientSource := by
  exact ⟨rfl,by decide⟩
#print axioms readinessTargetDeterminate
#print axioms noOtherTargetSameReadiness
#print axioms readinessDeterminateBeforeActualTitle
#print axioms targetCanBeFixedWithDifferentSource
end W28PreparationTarget