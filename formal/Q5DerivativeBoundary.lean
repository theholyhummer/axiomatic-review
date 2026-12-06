import BookProofs

set_option warningAsError true

namespace WaslFasl.Q5DerivativeBoundary

/-- Q5 steps 14-17 admit a genuinely mediated third case: the intermediary
possesses the operative direction while being neither independent of its
predecessor nor absolutely without that direction. -/
theorem derivative_intermediary_is_a_third_case (carrier : Nat) :
    WaslFasl.PriorTwo.Q5.possessesAt 0 carrier ∧
      ¬ WaslFasl.PriorTwo.NonTransferred
        (WaslFasl.PriorTwo.Q5.possessesAt 0) WaslFasl.PriorTwo.regressEdge carrier ∧
      ∃ state,
        WaslFasl.PriorTwo.Q5.possessesAt state (carrier + 1) ∧
        ¬ WaslFasl.PriorTwo.Q5.possessesAt state carrier :=
  WaslFasl.PriorTwo.Q5.intermediary_possession_is_a_third_case carrier

/-- Repeating the derivative branch is compatible with an actually occupied
strict transitive predecessor chain having no unconditioned basis. -/
theorem derivative_branch_can_persist_without_basis :
    ∃ (prior : Nat → Nat → Prop) (actual : Nat → Prop),
      (∀ a b c, prior a b → prior b c → prior a c) ∧
      (∀ a, ¬ prior a a) ∧
      actual 0 ∧
      (∀ x, actual x → ∃ y, prior y x ∧ actual y) ∧
      ¬ (∃ root, actual root ∧ ∀ y, ¬ prior y root) :=
  WaslFasl.PriorTwo.Q5.strict_transitive_actual_regress_countermodel

#print axioms derivative_intermediary_is_a_third_case
#print axioms derivative_branch_can_persist_without_basis

end WaslFasl.Q5DerivativeBoundary
