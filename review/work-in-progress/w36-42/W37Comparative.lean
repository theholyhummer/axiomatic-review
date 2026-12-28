import Init
set_option autoImplicit false
set_option pp.universes false

-- Mutual conditions in one description do not derive a formal contradiction.
theorem mutualConditionsConsistent :
    ∃ q₁ q₂ r : Bool,
        (q₁ = true ↔ r = true) ∧ (q₂ = true ↔ r = true) ∧
        (r = true ↔ q₁ = true ∧ q₂ = true) ∧
        q₁ = true ∧ q₂ = true ∧ r = true := by
  refine ⟨true, true, true, ?_⟩
  exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩,
    ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩, rfl, rfl, rfl⟩

def directed : Bool → Bool → Prop := fun a b => a = true ∧ b = false
theorem actualRelationNoThird :
    directed true false ∧ ¬ ∃ x : Bool, x ≠ true ∧ x ≠ false := by
  constructor
  · exact ⟨rfl, rfl⟩
  · intro h
    cases h with
    | intro x hx =>
      cases x
      · exact hx.2 rfl
      · exact hx.1 rfl

-- The fact described by a shared content need not vary with episodes of thought.
def occurrence (p : Bool) : Prop := p = true
theorem directedIndependentOfOccurrence :
    directed true false ∧ occurrence true ∧ ¬ occurrence false := by
  exact ⟨⟨rfl, rfl⟩, rfl, Bool.noConfusion⟩

-- Histories with equal observed data and opposite unobserved continuations.
def previousHistory (_w : Bool) : Bool := true
def futureConjunction (w : Bool) : Bool := w
theorem equalHistoryDifferentContinuation :
    previousHistory true = previousHistory false ∧
     futureConjunction true = true ∧ futureConjunction false = false := by
  exact ⟨rfl, rfl, rfl⟩

def firstEvent (c inhibitor : Bool) := c && !inhibitor
def secondEvent (c : Bool) := c
theorem regularityNotCounterfactual :
    (∀ c inhibitor : Bool, firstEvent c inhibitor = true → secondEvent c = true) ∧
    (firstEvent true false = true ∧ secondEvent true = true) ∧
    (firstEvent true true = false ∧ secondEvent true = true) := by
  constructor
  · intro c inhibitor h
    cases c
    · contradiction
    · rfl
  · exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

-- Contingent in occurrence, invariant under the actual background.
def outcome (background trigger : Bool) : Bool := background && trigger
theorem contingentLawFixedBackground :
    (∀ trigger : Bool, trigger = true → outcome true trigger = true) ∧
    outcome false true = false := by
  exact ⟨fun trigger ht => by cases ht; rfl, rfl⟩

theorem fixedConditionCannotToggle (Q : Prop) (h : Q) : ¬ ¬ Q := fun hn => hn h
#print axioms mutualConditionsConsistent
#print axioms actualRelationNoThird
#print axioms directedIndependentOfOccurrence
#print axioms equalHistoryDifferentContinuation
#print axioms regularityNotCounterfactual
#print axioms contingentLawFixedBackground
#print axioms fixedConditionCannotToggle
