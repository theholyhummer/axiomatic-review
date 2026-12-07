import ConnectionsFiveToTenClosure
import W6W85StrictReaudit

namespace WaslFasl.W6FullPremiseRepair

/-- The prior result actually cited by W6: each true common predication has a
correction/source in its own resource.  This is the distributed, per-resource
content of Q6 together with the abstraction-source premise cited in W6; it
does not assert one numerically identical ground for all resources. -/
def PriorCorrectionMaterial {Item Ground : Type}
    (truth : Item → Prop) (supports : Ground → Item → Prop) : Prop :=
  ∀ x, truth x → ∃ g, supports g x

/-- W6's positive existential conclusion is immediate from the earlier
per-resource correction material it explicitly cites. -/
theorem every_true_resource_has_its_correction_source
    {Item Ground : Type} (truth : Item → Prop)
    (supports : Ground → Item → Prop)
    (priorQ6Q8 : PriorCorrectionMaterial truth supports) :
    ∀ x, truth x → ∃ g, supports g x :=
  WaslFasl.ConnectionsFiveToTenClosure.W6.each_true_item_can_have_its_own_ground
    truth supports priorQ6Q8

/-- The strict-audit countermodel with a true item and no ground is not a
model of W6's original cited material.  It refutes the weaker premise
"truth-predicate alone" only. -/
theorem truth_only_countermodel_violates_original_correction_material
    {Ground : Type} (truth : Bool → Prop)
    (supports : Ground → Bool → Prop)
    (trueItem : truth true)
    (groundless : ¬ ∃ g, supports g true) :
    ¬ PriorCorrectionMaterial truth supports := by
  intro originalMaterial
  exact groundless (originalMaterial true trueItem)

/-- The second half of W6 is independence of the numerical correction
source.  Distributed correction is compatible with two resources having
distinct sources, so W6 never requires one numerically common external
ground. -/
theorem distributed_correction_does_not_force_one_numerical_source :
    ∃ ground : Bool → Bool, ¬ ∃ g, ∀ x, ground x = g :=
  WaslFasl.ConnectionsFiveToTenClosure.W6.local_truth_grounds_need_not_be_one_ground

#print axioms every_true_resource_has_its_correction_source
#print axioms truth_only_countermodel_violates_original_correction_material
#print axioms distributed_correction_does_not_force_one_numerical_source

end WaslFasl.W6FullPremiseRepair
