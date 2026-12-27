namespace W11PrefixAudit
-- The formal countervaluation tests entailment from the intrinsic
-- scope of reception alone. It is not a claim that these valuations
-- are physically possible worlds of the author's ontology.
def Admissible (_ : Nat) : Prop := True
def Condition (f r : Nat) : Prop := f ≤ r
def Actual (f r : Nat) : Prop := Condition f r
def SpecificReady (f r : Nat) : Prop := Admissible f ∧ ¬ Actual f r
def UnboundedActual (r : Nat) : Prop := ∀ b, ∃ f, b < f ∧ Actual f r

theorem no_intrinsic_limit : ∀ f, Admissible f := fun _ => True.intro
theorem each_form_individually_realized : ∀ f, ∃ r, Actual f r := by
  intro f
  exact ⟨f, Nat.le_refl f⟩

theorem condition_required (f r : Nat) : Actual f r → Condition f r := fun h => h
theorem conditioned_absence (f r : Nat) : ¬ Condition f r → ¬ Actual f r := fun h => h
theorem specific_readiness_not_actual (f r : Nat) (h : SpecificReady f r) : ¬ Actual f r := h.2

theorem every_rank_bounded (r : Nat) : ¬ UnboundedActual r := by
  intro h
  obtain ⟨f, above, attained⟩ := h r
  exact Nat.not_lt_of_ge attained above

theorem valuation_counterexample :
    (∀ f, Admissible f) ∧
    (∀ f, ∃ r, Actual f r) ∧
    (∀ r, ¬ UnboundedActual r) :=
  ⟨no_intrinsic_limit, each_form_individually_realized, every_rank_bounded⟩

#print axioms no_intrinsic_limit
#print axioms each_form_individually_realized
#print axioms condition_required
#print axioms conditioned_absence
#print axioms specific_readiness_not_actual
#print axioms every_rank_bounded
#print axioms valuation_counterexample
end W11PrefixAudit
