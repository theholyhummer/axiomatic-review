/- Exact full source object recovery, rather than only token recovery.
   Concatenate after the prior three verified sources. -/
namespace D2FullSourceRecovery
open D2Intervention D2ProofRelevantSlots D2ProofObject D2Q5M8
variable {P : Type} (N : Net P)
theorem exact_full_operated_source_recovery
    (sameLaw : ∀ p (w : N.W p), N.applyGrant p (N.actualSource p w) = w)
    (p : P) (w : N.W p) (q : P) (e : N.Prior q p) :
    N.actualSource p (N.applyGrant p (N.actualSource p w)) q e =
      N.actualSource p w q e :=
  congrArg (fun v : N.W p => N.actualSource p v q e) (sameLaw p w)

theorem actual_role_full_source_recovery
    (p : Point) (w : RoleEvidence p) (q : Point) (e : Prior q p) :
    roleNet.actualSource p (roleNet.applyGrant p (roleNet.actualSource p w)) q e =
      roleNet.actualSource p w q e :=
  exact_full_operated_source_recovery roleNet exact_role_object_reconstruction p w q e

theorem full_actual_recovery_still_not_accessible (p : Point) (w : RoleEvidence p) :
    (∀ q (e : Prior q p),
      roleNet.actualSource p (roleNet.applyGrant p (roleNet.actualSource p w)) q e =
        roleNet.actualSource p w q e) ∧
    ¬ Acc (SourceObject roleNet) (⟨p,w⟩ : Packed roleNet) :=
  ⟨fun q e => actual_role_full_source_recovery p w q e,
    role_proof_objects_not_accessible _⟩
end D2FullSourceRecovery
#print axioms D2FullSourceRecovery.exact_full_operated_source_recovery
#print axioms D2FullSourceRecovery.actual_role_full_source_recovery
#print axioms D2FullSourceRecovery.full_actual_recovery_still_not_accessible
