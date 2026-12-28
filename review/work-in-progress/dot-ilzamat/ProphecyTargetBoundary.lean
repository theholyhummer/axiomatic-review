namespace E9
structure World where
  event : Bool
  testimony : Bool
  context : Bool
  appointment : Bool
  message : Bool
  divineIntent : Bool
  guarantee : Bool
  deriving DecidableEq
def evidence (w : World) : Prop := w.event = true ∧ w.testimony = true ∧ w.context = true
def prophecy (w : World) : Prop := w.appointment = true ∧ w.message = true ∧ w.divineIntent = true ∧ w.guarantee = true
def wYes : World := ⟨true,true,true,true,true,true,true⟩
def wNo : World := ⟨true,true,true,false,true,false,false⟩
theorem positiveModel : evidence wYes ∧ prophecy wYes :=
  ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩
theorem negativeModel : evidence wNo ∧ ¬ prophecy wNo := by
  refine ⟨⟨rfl,rfl,rfl⟩,?_⟩
  intro h
  exact Bool.false_ne_true h.1
theorem noPositiveEntailment : ¬ ∀ w, evidence w → prophecy w := by
  intro h; exact negativeModel.2 (h wNo negativeModel.1)
theorem noNegativeEntailment : ¬ ∀ w, evidence w → ¬ prophecy w := by
  intro h; exact h wYes positiveModel.1 positiveModel.2
theorem independentDefinition : ∀ w, w.appointment = true → w.message = true →
  w.divineIntent = true → w.guarantee = true → prophecy w :=
  fun _ a m d g => ⟨a,m,d,g⟩
#print axioms positiveModel
#print axioms negativeModel
#print axioms noPositiveEntailment
#print axioms noNegativeEntailment
#print axioms independentDefinition
end E9
