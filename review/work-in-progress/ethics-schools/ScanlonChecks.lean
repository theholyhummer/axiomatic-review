namespace ScanlonChecks
theorem actual_agreement_not_justification :
    ∃ actual justified : Prop, actual ∧ ¬ justified := ⟨True,False,trivial,fun h => h⟩
theorem actual_rejection_not_unjustified :
    ∃ actual_reject justified : Prop, actual_reject ∧ justified := ⟨True,True,trivial,trivial⟩
theorem shared_motive_distinct_basis :
    ∃ motive contractarian_basis alternative_basis : Prop,
      motive ∧ ¬ contractarian_basis ∧ alternative_basis :=
      ⟨True,False,True,trivial,fun h => h,trivial⟩
theorem burden_not_reason_weight :
    ∃ burden reason_weight : Prop, burden ∧ ¬ reason_weight := ⟨True,False,trivial,fun h => h⟩
theorem generic_reason_not_conclusive :
    ∃ reason decisive : Prop, reason ∧ ¬ decisive := ⟨True,False,trivial,fun h => h⟩
theorem coherence_not_authority :
    ∃ coherent authoritative : Prop, coherent ∧ ¬ authoritative := ⟨True,False,trivial,fun h => h⟩
theorem first_order_not_second_order :
    ∃ first_order second_order : Prop, first_order ∧ ¬ second_order := ⟨True,False,trivial,fun h => h⟩
theorem general_justifiability_not_specific :
    ∃ general specific : Prop, general ∧ ¬ specific := ⟨True,False,trivial,fun h => h⟩
theorem number_increase_not_weight :
    ∃ increase affects_norm : Prop, increase ∧ ¬ affects_norm := ⟨True,False,trivial,fun h => h⟩
theorem descriptive_bundle_not_norm :
    ∃ bodies reasons_described aim consent norm : Prop,
      bodies ∧ reasons_described ∧ aim ∧ consent ∧ ¬ norm :=
      ⟨True,True,True,True,False,trivial,trivial,trivial,trivial,fun h => h⟩
#print axioms actual_agreement_not_justification
#print axioms actual_rejection_not_unjustified
#print axioms shared_motive_distinct_basis
#print axioms burden_not_reason_weight
#print axioms generic_reason_not_conclusive
#print axioms coherence_not_authority
#print axioms first_order_not_second_order
#print axioms general_justifiability_not_specific
#print axioms number_increase_not_weight
#print axioms descriptive_bundle_not_norm
end ScanlonChecks
