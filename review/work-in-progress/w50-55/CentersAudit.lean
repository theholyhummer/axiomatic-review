-- Formal models of the material used by W52–55. They do not assert
-- that physical bodies are actually assigned to minds in either way.
def Carrier := Bool
def Role := Bool
def sameCenter (_ : Role) : Carrier := false
def twoCenters (r : Role) : Carrier := r
def marker (r : Role) : Bool := r
def actsDistinct : Prop := (false : Role) ≠ true
def distinctCenters (assign : Role → Carrier) : Prop := assign false ≠ assign true
theorem markers_not_same : marker false ≠ marker true := fun h => Bool.noConfusion h
theorem same_material_single_center : actsDistinct ∧ ¬ distinctCenters sameCenter := by
  exact ⟨fun h => Bool.noConfusion h, fun h => h rfl⟩
theorem same_material_two_centers : actsDistinct ∧ distinctCenters twoCenters := by
  exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
-- The same observations and distinct act-roles do not entail plurality.
theorem external_marker_not_entailment :
    ¬ (∀ assign : Role → Carrier, marker false ≠ marker true → distinctCenters assign) := by
  intro h
  exact (h sameCenter markers_not_same) rfl
-- Fix the center of the presented act while varying the subject of taking.
def presentedAct (assign : Role → Carrier) : Carrier := assign false
theorem target_actual_fixed : presentedAct sameCenter = presentedAct twoCenters := rfl
theorem direct_presentation_not_entailment :
    ¬ (∀ assign : Role → Carrier,
      presentedAct assign = presentedAct sameCenter → distinctCenters assign) := by
  intro h
  exact h sameCenter rfl rfl
-- Classification of actual routes: direct or mediated, nonempty mediation.
inductive Route
| direct
| mediated (sensory nonSensory : Bool) (nonempty : sensory = true ∨ nonSensory = true)
def Route.exhaustive : (r : Route) →
    (∃ d, r = d ∧ d = Route.direct) ∨
    (∃ p, r = Route.mediated false true p) ∨
    (∃ p, r = Route.mediated true false p) ∨
    (∃ p, r = Route.mediated true true p)
| .direct => Or.inl ⟨.direct,rfl,rfl⟩
| .mediated false false p => False.elim (p.elim (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h))
| .mediated false true p => Or.inr (Or.inl ⟨p,rfl⟩)
| .mediated true false p => Or.inr (Or.inr (Or.inl ⟨p,rfl⟩))
| .mediated true true p => Or.inr (Or.inr (Or.inr ⟨p,rfl⟩))
-- A functional concept has a singleton model, so existence of one
-- instance of that concept does not logically imply a second.
def Center (_ : Unit) : Prop := True
theorem singleton_center_model :
    (∃ c, Center c) ∧ ¬ (∃ a b : Unit, Center a ∧ Center b ∧ a ≠ b) := by
  refine ⟨⟨(),True.intro⟩, ?_⟩
  intro h
  obtain ⟨a,b,_,_,hne⟩ := h
  cases a
  cases b
  exact hne rfl
#print axioms markers_not_same
#print axioms same_material_single_center
#print axioms same_material_two_centers
#print axioms external_marker_not_entailment
#print axioms target_actual_fixed
#print axioms direct_presentation_not_entailment
#print axioms Route.exhaustive
#print axioms singleton_center_model
