import Std

namespace W20Repair

-- A fixed externally actual subject at two conditions: juxtaposition of two
-- predicates of a subject does not entail variation of its state.
def Actual (_ : Bool) : Prop := True
def Ground (_ : Bool) : Prop := True
def Entered (_ : Bool) : Prop := True
def State (_ : Bool) : Bool := false

theorem staticCountermodel :
    (∀ t, Actual t ∧ Ground t ∧ Entered t) ∧
    (∀ t u, State t = State u) := by
  constructor
  · intro t; exact ⟨True.intro, True.intro, True.intro⟩
  · intro t u; rfl

theorem exclusionIsNotChange :
    ∃ (A G I : Bool → Prop) (S : Bool → Bool),
      (∀ t, A t ∧ G t) ∧
      (∀ t, I t ∨ ¬ I t) ∧
      (∀ t, ¬ (I t ∧ ¬ I t)) ∧
      (∀ t u, S t = S u) := by
  refine ⟨Actual, Ground, Entered, State, ?_, ?_, ?_, ?_⟩
  · intro t; exact ⟨True.intro, True.intro⟩
  · intro t; exact Or.inl True.intro
  · intro t h; exact h.2 h.1
  · intro t u; rfl

theorem changeContradictsAbsoluteStasis {T S : Type}
    (state : T → S) (i j : T)
    (hChange : state i ≠ state j)
    (hStatic : ∀ x y, state x = state y) : False :=
  hChange (hStatic i j)

-- Local proof of the impossibility of treating exact same occurrence
-- both as complete source of its actuality and as a subsequent addition.
theorem sameAcquisitionNoSecondAccident {α : Type}
    (prior : α → α → Prop) (occ support : α)
    (hIrrefl : ∀ x, ¬ prior x x)
    (hSameOccurrence : support = occ)
    (hBefore : prior support occ) : False := by
  subst support
  exact hIrrefl occ hBefore

-- A distinct prior support is logically compatible with irreflexivity.
-- This is a countermodel to extrapolating the same-occurrence theorem.
def prior (x y : Bool) : Prop := x = false ∧ y = true
theorem distinctSupportCountermodel :
    (∀ x, ¬ prior x x) ∧
    (∃ x y, x ≠ y ∧ prior x y) := by
  constructor
  · intro x h; cases x with
    | false => exact Bool.noConfusion h.2
    | true => exact Bool.noConfusion h.1
  · exact ⟨false, true, by decide, rfl, rfl⟩

-- Origin argument from Q9 does refute a dependence predicate made universal
-- for all actuality in one and the same respect, if that premise is given.
theorem quaActualityNoUniversalDependence {α : Type}
    (actual depends : α → Prop)
    (o : α)
    (hOriginActual : actual o)
    (hOriginIndependent : ¬ depends o)
    (hEveryActualDepends : ∀ x, actual x → depends x) : False :=
  hOriginIndependent (hEveryActualDepends o hOriginActual)

-- It does not negate one specific nonconstitutive dependency.
def particularDepends (x : Bool) : Prop := x = true
theorem particularDependenceCompatible :
  (¬ particularDepends false) ∧ particularDepends true := by
  constructor
  · intro h; exact Bool.noConfusion h
  · rfl

#print axioms staticCountermodel
#print axioms exclusionIsNotChange
#print axioms changeContradictsAbsoluteStasis
#print axioms sameAcquisitionNoSecondAccident
#print axioms distinctSupportCountermodel
#print axioms quaActualityNoUniversalDependence
#print axioms particularDependenceCompatible
end W20Repair
