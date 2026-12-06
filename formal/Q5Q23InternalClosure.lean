import BookProofs

namespace WaslFasl.InternalQ5Q23Closure

namespace Q5

abbrev CompleteConstitutiveGround {Node : Type}
    (basis : Node → Prop) (transfer : Node → Node → Prop) (target : Node) : Prop :=
  WaslFasl.PriorTwo.Generated basis transfer target

theorem complete_constitutive_ground_has_basis
    {Node : Type} {basis : Node → Prop} {transfer : Node → Node → Prop}
    {target : Node}
    (completed : CompleteConstitutiveGround basis transfer target) :
    ∃ source, basis source :=
  WaslFasl.PriorTwo.generated_has_basis completed

theorem baseless_constitutive_regress_cannot_be_complete
    {Node : Type} {basis : Node → Prop} {transfer : Node → Node → Prop}
    {target : Node}
    (noBasis : ∀ source, ¬ basis source) :
    ¬ CompleteConstitutiveGround basis transfer target := by
  intro completed
  obtain ⟨source, hs⟩ := complete_constitutive_ground_has_basis completed
  exact noBasis source hs

#print axioms complete_constitutive_ground_has_basis
#print axioms baseless_constitutive_regress_cannot_be_complete

end Q5

namespace Q23

inductive FinalMove where
  | subject
  | predicate
  | identity
  | implication
  deriving DecidableEq

theorem final_move_exhaustive (m : FinalMove) :
    m = .subject ∨ m = .predicate ∨ m = .identity ∨ m = .implication := by
  cases m with
  | subject => exact Or.inl rfl
  | predicate => exact Or.inr (Or.inl rfl)
  | identity => exact Or.inr (Or.inr (Or.inl rfl))
  | implication => exact Or.inr (Or.inr (Or.inr rfl))

structure ExhaustiveAudit (Proof : Type) where
  move : Proof → FinalMove
  establishesTarget : Proof → Prop
  subjectBlocked : ∀ p, move p = .subject → ¬ establishesTarget p
  predicateBlocked : ∀ p, move p = .predicate → ¬ establishesTarget p
  identityBlocked : ∀ p, move p = .identity → ¬ establishesTarget p
  implicationBlocked : ∀ p, move p = .implication → ¬ establishesTarget p

theorem exhaustive_audit_closes_all_completed_proofs
    {Proof : Type} (audit : ExhaustiveAudit Proof) (p : Proof) :
    ¬ audit.establishesTarget p := by
  intro hp
  cases h : audit.move p with
  | subject => exact audit.subjectBlocked p h hp
  | predicate => exact audit.predicateBlocked p h hp
  | identity => exact audit.identityBlocked p h hp
  | implication => exact audit.implicationBlocked p h hp

#print axioms final_move_exhaustive
#print axioms exhaustive_audit_closes_all_completed_proofs

end Q23

end WaslFasl.InternalQ5Q23Closure
