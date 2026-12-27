namespace W26Audit
variable {S A : Type}
variable (actualization : S → A)
variable (earlier : A → A → Prop)
theorem same_actualization (s : S) (h e : A)
    (hrole : h = actualization s) (erole : e = actualization s) : h = e := by
  exact hrole.trans erole.symm
theorem no_second_accident_same_actualization (s : S) (h : A)
    (irreflexive : ∀ a, ¬ earlier a a)
    (sameRole : h = actualization s) :
    ¬ earlier (actualization s) h := by
  rw [sameRole]
  exact irreflexive (actualization s)
theorem own_subjecthood_of_true_self_predication {P : Type}
    (subject : P) (R : P → P → Prop)
    (predication : R subject subject)
    (negatedSubjecthood : ¬ ∃ x, R subject x) : False :=
  negatedSubjecthood ⟨subject,predication⟩
def actual : Bool → Bool := id
def prior : Bool → Bool → Prop := fun x y => x = false ∧ y = true
theorem distinct_subject_may_precede_actualization :
    ∃ s p h : Bool, s ≠ p ∧ h = actual s ∧ prior (actual p) h := by
  refine ⟨true,false,true, ?_, ?_, ?_⟩
  · decide
  · rfl
  · exact ⟨rfl,rfl⟩
theorem prior_irreflexive : ∀ x, ¬ prior x x := by
  intro x h
  unfold prior at h
  have hn : false = true := h.1.symm.trans h.2
  cases hn
#print axioms same_actualization
#print axioms no_second_accident_same_actualization
#print axioms own_subjecthood_of_true_self_predication
#print axioms distinct_subject_may_precede_actualization
#print axioms prior_irreflexive
end W26Audit