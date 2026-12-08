import BookProofs
import Q6ClaimScope
import W32FullPremiseRepair
import W35FullPremiseRepair

set_option warningAsError true

namespace WaslFasl.EthicsIntegration

/-- Canonical proposition 10: the probative criterion is prior to the judgment
and the reverse grounding is excluded in the same strict relation. -/
theorem canonical_proposition_10_external_criterion
    {A : Type} (prior : A → A → Prop)
    (irrefl : ∀ x, ¬ prior x x)
    (trans : ∀ x y z, prior x y → prior y z → prior x z)
    {criterion judgment : A}
    (criterionPrior : prior criterion judgment) :
    ∃ reference, prior reference judgment ∧ ¬ prior judgment reference :=
  WaslFasl.Q6ClaimScope.original_probative_external_reference
    prior irrefl trans criterionPrior

/-- Canonical connection 43 (old W32): sensory preparation neither constitutes
intellectual appearance nor supplies intellectual alert merely as sense. -/
theorem canonical_connection_43_sensory_boundary :
    (¬ WaslFasl.W32FullPremiseRepair.SenseConstitutesIntellectualAppearance) ∧
    (¬ WaslFasl.W32FullPremiseRepair.SenseAlertsIntellect) :=
  WaslFasl.W32FullPremiseRepair.w32_full_title

/-- Canonical connection 46 (old W35): practical use and success do not by
themselves entail epistemic justification or theoretical truth. -/
theorem canonical_connection_46_practical_boundary :
    (¬ WaslFasl.W35FullPremiseRepair.PracticalEntailsJustification) ∧
    (¬ WaslFasl.W35FullPremiseRepair.SuccessEntailsTruth) :=
  WaslFasl.W35FullPremiseRepair.w35_full_title

#print axioms canonical_proposition_10_external_criterion
#print axioms canonical_connection_43_sensory_boundary
#print axioms canonical_connection_46_practical_boundary

end WaslFasl.EthicsIntegration
