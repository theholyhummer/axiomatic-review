import BookProofs

namespace WaslFasl.ConnectionTwentyEightFullClosure

def StructuralRequirement (valid principle : Prop) : Prop := valid → principle
def ExternalOrigin (origin principle : Prop) : Prop := origin → principle

theorem structural_requirement_does_not_deny_external_origin
    {valid principle origin : Prop}
    (structural : StructuralRequirement valid principle)
    (external : ExternalOrigin origin principle) :
    StructuralRequirement valid principle ∧ ExternalOrigin origin principle :=
  ⟨structural, external⟩

theorem condition_of_validity_is_not_postjudgment_addition
    {valid principle : Prop}
    (needed : valid → principle) :
    StructuralRequirement valid principle :=
  needed

#print axioms structural_requirement_does_not_deny_external_origin
#print axioms condition_of_validity_is_not_postjudgment_addition

end WaslFasl.ConnectionTwentyEightFullClosure
