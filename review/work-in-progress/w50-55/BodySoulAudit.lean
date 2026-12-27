-- Proof skeletons only. Actual adequacy of the material is a manuscript dependency.
theorem cannot_replace_intellect {Appearance Intellect : Prop}
    (required : Appearance → Intellect) (a : Appearance) (notI : ¬ Intellect) : False :=
  notI (required a)

theorem no_extra_as_part_when_complete {Complete Extra : Prop}
    (complete : Complete) (needed : Complete → Extra) (absent : ¬ Extra) : False :=
  absent (needed complete)

-- If mere sensory material is held fixed but cognitive action can differ,
-- sensory material alone cannot be the complete cognitive condition.
structure W where
  body : Bool
  intellectualAct : Bool
def u : W := ⟨true,true⟩
def v : W := ⟨true,false⟩
def Appearance (w : W) : Prop := w.intellectualAct = true
theorem equal_body_different_appearance :
    u.body = v.body ∧ Appearance u ∧ ¬ Appearance v := by
  exact ⟨rfl,rfl,fun h => Bool.noConfusion h⟩
theorem body_not_entailment :
    ¬ (∀ w, w.body = u.body → Appearance w) := by
  intro h
  exact Bool.noConfusion (h v rfl)

-- Distinguishing a cognitive act and the body as two descriptions does not
-- supply the truth of their identity or difference in the same bearer.
def Concept := Bool
def identicalReferent (_ : Concept) : Bool := false
def distinctReferent (c : Concept) : Bool := c
theorem distinct_concepts_same_referent :
    ((false : Concept) ≠ true) ∧ identicalReferent false = identicalReferent true := by
  exact ⟨fun h => Bool.noConfusion h,rfl⟩
theorem distinct_concepts_distinct_referent :
    ((false : Concept) ≠ true) ∧ distinctReferent false ≠ distinctReferent true := by
  exact ⟨fun h => Bool.noConfusion h,fun h => Bool.noConfusion h⟩
-- The necessary cognitive role alone does not imply absolute nonexistence
-- of an entity posited as a soul in an entirely different explanatory role.
theorem cognitive_role_consistent_with_other_entity :
    ∃ soul : Prop, soul ∧ (Appearance u → u.intellectualAct = true) := by
  exact ⟨True,True.intro,fun h => h⟩

#print axioms cannot_replace_intellect
#print axioms no_extra_as_part_when_complete
#print axioms equal_body_different_appearance
#print axioms body_not_entailment
#print axioms distinct_concepts_same_referent
#print axioms distinct_concepts_distinct_referent
#print axioms cognitive_role_consistent_with_other_entity
