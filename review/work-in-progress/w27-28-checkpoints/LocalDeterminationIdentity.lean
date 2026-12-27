namespace LocalDeterminationIdentity
-- I records the full realized identity-occurrence (W25 t16*), not one
-- partial description/property. Distinct actual occurrences do not have
-- the same complete realized occurrence, as established at W25 t16*.
def IdentityComplete {O D : Type} (I : O → D) (s : O) : Prop :=
  ∀ t, I t = I s → ¬ (t ≠ s)
-- A supplementary discriminator would be required only if another
-- numerically distinct actual occurrence survives the identity criterion.
def NeedAdditionalDiscriminator {O D : Type} (I : O → D) (s : O) : Prop :=
  ∃ t, t ≠ s ∧ I t = I s
theorem complete_identity_of_distinctness {O D : Type} (I : O → D)
    (previous : ∀ s t, s ≠ t → I s ≠ I t) (s : O) :
    IdentityComplete I s := by
  intro t h hne
  exact previous t s hne h
theorem no_additional_identity_discriminator {O D : Type} (I : O → D)
    (previous : ∀ s t, s ≠ t → I s ≠ I t) (s : O) :
    ¬ NeedAdditionalDiscriminator I s := by
  intro ⟨t,hne,h⟩
  exact previous t s hne h
theorem every_occurrence_local_identity {O D : Type} (I : O → D)
    (previous : ∀ s t, s ≠ t → I s ≠ I t) :
    ∀ s, IdentityComplete I s ∧ ¬ NeedAdditionalDiscriminator I s := by
  intro s
  exact ⟨complete_identity_of_distinctness I previous s,
    no_additional_identity_discriminator I previous s⟩
-- The identity criterion does not imply independence from other causal
-- relations; the source W20/145 preserves that distinct research question.
def CausalRelation : Bool → Bool → Prop := fun _ _ => True
theorem independent_role_relation_compatible :
    (∀ s : Bool, IdentityComplete id s) ∧ (∃ x y, CausalRelation x y) := by
  exact ⟨fun _ _ h hne => hne h, ⟨true,false,trivial⟩⟩
#print axioms complete_identity_of_distinctness
#print axioms no_additional_identity_discriminator
#print axioms every_occurrence_local_identity
#print axioms independent_role_relation_compatible
end LocalDeterminationIdentity

-- Lean 4.19.0 --trust=0 output:
-- 'LocalDeterminationIdentity.complete_identity_of_distinctness' does not depend on any axioms
-- 'LocalDeterminationIdentity.no_additional_identity_discriminator' does not depend on any axioms
-- 'LocalDeterminationIdentity.every_occurrence_local_identity' does not depend on any axioms
-- 'LocalDeterminationIdentity.independent_role_relation_compatible' does not depend on any axioms
