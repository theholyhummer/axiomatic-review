namespace W30Audit
variable {S R : Type}
variable (Concept Appearance : S → R → Prop)
theorem universal_appearance_possibility
    (thing : ∀ s, ∃ r, Concept s r)
    (image : ∀ s r, Concept s r → Appearance s r) :
    ∀ s, ∃ r, Appearance s r := by
  intro s
  obtain ⟨r,h⟩ := thing s
  exact ⟨r,image s r h⟩
def AtActual (_ : Bool) : Prop := True
def Appears (b : Bool) : Prop := b = true
def Potential (b : Bool) : Prop := (∃ r, Appears r) ∧ ¬ Appears b
theorem actual_with_appearance_potential :
    AtActual false ∧ Potential false := by
  refine ⟨True.intro, ⟨⟨true,rfl⟩, ?_⟩⟩
  intro h
  cases h
theorem same_appearance_potential_actual_conflict (r : Bool) :
    Potential r → Appears r → False := by
  intro hp ha
  exact hp.2 ha
theorem appearance_dichotomy (r : Bool) : Appears r ∨ ¬ Appears r := by
  cases r
  · exact Or.inr (fun h => by cases h)
  · exact Or.inl rfl
theorem possible_not_necessary_occurrence : (∃ r, Appears r) ∧ ¬ Appears false := by
  refine ⟨⟨true,rfl⟩, ?_⟩
  intro h
  cases h
def alwaysAppears (_ : Bool) : Prop := True
theorem modal_possibility_not_prior_absence :
    (∃ r, alwaysAppears r) ∧ ¬ (∃ r, ¬ alwaysAppears r) := by
  refine ⟨⟨true,True.intro⟩, ?_⟩
  intro h
  exact h.elim (fun _ hn => hn True.intro)
def condition (r : Bool) : Prop := r = true
def actualAppearance (r : Bool) : Prop := condition r
theorem future_appearance_not_prior_condition :
    actualAppearance true ∧ ¬ condition false := by
  refine ⟨rfl, ?_⟩
  intro h
  cases h
#print axioms universal_appearance_possibility
#print axioms actual_with_appearance_potential
#print axioms same_appearance_potential_actual_conflict
#print axioms appearance_dichotomy
#print axioms possible_not_necessary_occurrence
#print axioms modal_possibility_not_prior_absence
#print axioms future_appearance_not_prior_condition
end W30Audit