import BookProofs

set_option warningAsError true

namespace WaslFasl.Q6ClaimScope

/-- Q6's technical exteriority is the criterion's strict probative priority:
the criterion is available as a reference for the judgment and cannot be
constituted by that same judgment in the reverse direction. -/
theorem original_probative_external_reference
    {A : Type} (prior : A → A → Prop)
    (irrefl : ∀ x, ¬ prior x x)
    (trans : ∀ x y z, prior x y → prior y z → prior x z)
    {criterion judgment : A}
    (criterionPrior : prior criterion judgment) :
    ∃ reference, prior reference judgment ∧ ¬ prior judgment reference := by
  refine ⟨criterion, criterionPrior, ?_⟩
  exact WaslFasl.ConclusiveRevisionAudit.prior_criterion_excludes_reverse_grounding
    prior irrefl trans criterionPrior

#print axioms original_probative_external_reference

end WaslFasl.Q6ClaimScope
