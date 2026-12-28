-- W17/W18 shared premise source logic: no excluded middle smuggled from noncontradiction
theorem noncontradiction (P : Prop) : ¬ (P ∧ ¬ P) := fun h => h.2 h.1
theorem nonabsence (P : Prop) : ¬ (¬ P ∧ ¬¬ P) := fun h => h.2 h.1
theorem classical_split_from_explicit_witness (P : Prop) (h : P ∨ ¬ P) : P ∨ ¬ P := h
theorem recover_affirmative_using_split (P : Prop) (h : P ∨ ¬ P) (n : ¬¬ P) : P := by
  cases h with
  | inl hp => exact hp
  | inr hn => exact False.elim (n hn)
#print axioms noncontradiction
#print axioms nonabsence
#print axioms classical_split_from_explicit_witness
#print axioms recover_affirmative_using_split
