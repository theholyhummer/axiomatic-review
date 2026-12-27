namespace HobbesChecks

-- Exact logical underdetermination at the level of the tested premises.
theorem preservation_means_not_norm :
    ∃ p m o : Prop, p ∧ m ∧ ¬ o := ⟨True, True, False, trivial, trivial, fun h => h⟩

theorem voluntary_agreement_not_validity :
    ∃ assent valid : Prop, assent ∧ ¬ valid := ⟨True, False, trivial, fun h => h⟩

theorem enforcement_does_not_fix_validity :
    ∃ power valid₁ valid₂ : Prop, power ∧ valid₁ ∧ ¬ valid₂ :=
      ⟨True, True, False, trivial, trivial, fun h => h⟩

theorem inner_outer_distinct :
    ∃ inner outer security : Prop, inner ∧ ¬ outer ∧ ¬ security :=
      ⟨True, False, False, trivial, fun h => h, fun h => h⟩

theorem fear_and_validity_compatible :
    ∃ fear valid commonPower : Prop, fear ∧ valid ∧ ¬ commonPower :=
      ⟨True, True, False, trivial, trivial, fun h => h⟩

theorem accidental_success_not_expected_rationality :
    ∃ success expectation : Prop, success ∧ ¬ expectation :=
      ⟨True, False, trivial, fun h => h⟩

theorem commander_attribution_not_right :
    ∃ attribution right : Prop, attribution ∧ ¬ right :=
      ⟨True, False, trivial, fun h => h⟩

theorem descriptive_bundle_not_ought :
    ∃ preservation cooperation assent power plural ought : Prop,
      preservation ∧ cooperation ∧ assent ∧ power ∧ plural ∧ ¬ ought :=
      ⟨True, True, True, True, True, False, trivial, trivial, trivial, trivial, trivial, fun h => h⟩

#print axioms preservation_means_not_norm
#print axioms voluntary_agreement_not_validity
#print axioms enforcement_does_not_fix_validity
#print axioms inner_outer_distinct
#print axioms fear_and_validity_compatible
#print axioms accidental_success_not_expected_rationality
#print axioms commander_attribution_not_right
#print axioms descriptive_bundle_not_ought
end HobbesChecks
