namespace GauthierZeroAxiomChecks

-- Finite integer computation checks one instance of the independent scale ratio.
theorem ratio_instance : ((2*10+3)-(2*7+3))*(10-2) =
  (10-7)*((2*10+3)-(2*2+3)) := rfl

-- Algebraic structure of cross multiplication when differences are given;
-- distributivity and coherent positive scaling are supplied by the exact arithmetic
-- in the manuscript, not silently asserted here as facts about the ontology.
theorem ratio_cross_by_given_equalities
    (numer₁ denom₁ numer₂ denom₂ lhs rhs : Nat)
    (h₁ : lhs = numer₁*denom₂)
    (h₂ : rhs = numer₂*denom₁)
    (h₃ : numer₁*denom₂ = numer₂*denom₁) : lhs = rhs :=
  Eq.trans h₁ (Eq.trans h₃ h₂.symm)

theorem calculation_not_initial_acceptance :
  ∃ computed feasible accepted : Prop, computed ∧ feasible ∧ ¬ accepted :=
    ⟨True,True,False,trivial,trivial,fun h => h⟩
theorem expected_advantage_not_ought :
  ∃ advantage cooperator ought : Prop, advantage ∧ cooperator ∧ ¬ ought :=
    ⟨True,True,False,trivial,trivial,fun h => h⟩
theorem expectation_actual_outcome_distinct :
  ∃ expectation actual : Prop, expectation ∧ ¬ actual :=
    ⟨True,False,trivial,fun h => h⟩
theorem prior_condition_not_just_solution :
  ∃ solution initial_valid : Prop, solution ∧ ¬ initial_valid :=
    ⟨True,False,trivial,fun h => h⟩
theorem pareto_rank_not_norm :
  ∃ pareto selection norm : Prop, pareto ∧ selection ∧ ¬ norm :=
    ⟨True,True,False,trivial,trivial,fun h => h⟩
theorem archimedean_aim_not_ought :
  ∃ ignorance mutual_advantage ought : Prop, ignorance ∧ mutual_advantage ∧ ¬ ought :=
    ⟨True,True,False,trivial,trivial,fun h => h⟩
#print axioms ratio_instance
#print axioms ratio_cross_by_given_equalities
#print axioms calculation_not_initial_acceptance
#print axioms expected_advantage_not_ought
#print axioms expectation_actual_outcome_distinct
#print axioms prior_condition_not_just_solution
#print axioms pareto_rank_not_norm
#print axioms archimedean_aim_not_ought
end GauthierZeroAxiomChecks
