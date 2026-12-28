-- A possible content can be retained while its actual instance varies.
structure Evaluation where
  possible : Prop
  instantiated : Prop
  applies : Prop
  application_condition : instantiated ↔ applies

def retained_without_instance : Evaluation := ⟨True, False, False, Iff.rfl⟩
def retained_with_instance : Evaluation := ⟨True, True, True, Iff.rfl⟩
theorem common_possible : retained_without_instance.possible ∧ retained_with_instance.possible := ⟨True.intro, True.intro⟩
theorem varying_actual_application : ¬ retained_without_instance.applies ∧ retained_with_instance.applies := ⟨id, True.intro⟩
theorem possible_not_actual : ¬ (∀ e : Evaluation, e.possible → e.applies) := fun h => h retained_without_instance True.intro
theorem actual_application_condition (e : Evaluation) (h : e.instantiated) : e.applies := e.application_condition.mp h
#print axioms common_possible
#print axioms varying_actual_application
#print axioms possible_not_actual
#print axioms actual_application_condition
