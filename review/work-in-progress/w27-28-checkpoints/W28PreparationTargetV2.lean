namespace W28PreparationTarget
structure Readiness (Receiver Act : Type) where
  receiver : Receiver
  target : Act
  realized : Act → Prop
  beforeTarget : ¬ realized target

def readyFor {R A : Type} (x : Readiness R A) (f : A) : Prop := x.target = f
structure AgentContext (R A Agent : Type) where
  readiness : Readiness R A
  title : Agent → A → Prop
  titleRequiresActualAct : ∀ g f, title g f → readiness.realized f

theorem readinessTargetDeterminate {R A : Type} (x : Readiness R A) :
    ∃ f, readyFor x f := by exact ⟨x.target,rfl⟩
theorem noOtherTargetSameReadiness {R A : Type} (x : Readiness R A) :
    ∀ f, readyFor x f → f = x.target := by
  intro f h; exact h.symm
theorem readinessDeterminateBeforeActualTitle {R A Agent : Type}
    (c : AgentContext R A Agent) :
    readyFor c.readiness c.readiness.target ∧
    ∀ g, ¬ c.title g c.readiness.target := by
  refine ⟨rfl,?_⟩
  intro g h
  exact c.readiness.beforeTarget (c.titleRequiresActualAct g c.readiness.target h)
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