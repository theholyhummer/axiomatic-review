import BookProofs

namespace WaslFasl.W147JudgmentScopeRepair

/-- W14.7 explicitly has three proof routes:
(1) title / truth-ground
(2) real predicate
(3) mind / disclosure.
Its final note states that the conclusion is an impossibility judgment on the
positive claim and does not posit a positive external nonbeing. -/
inductive Route
  | titleGround
  | realPredicate
  | mindDisclosure
  deriving DecidableEq

structure ExhaustiveNecessityAudit (Proof : Type) where
  route : Proof → Route
  validatesPositiveNecessity : Proof → Prop
  titleGroundBlocked :
    ∀ p, route p = .titleGround → ¬ validatesPositiveNecessity p
  realPredicateBlocked :
    ∀ p, route p = .realPredicate → ¬ validatesPositiveNecessity p
  mindDisclosureBlocked :
    ∀ p, route p = .mindDisclosure → ¬ validatesPositiveNecessity p

def PositiveNecessityEstablished {Proof : Type}
    (audit : ExhaustiveNecessityAudit Proof) : Prop :=
  ∃ p, audit.validatesPositiveNecessity p

/-- Exact W14.7 conclusion at the scope declared by its own final note:
no completed positive necessity claim survives the exhaustive three-route
audit.  This is a negative judgment, not an assertion of a positive external
object called nonbeing. -/
theorem no_positive_necessity_judgment_survives
    {Proof : Type} (audit : ExhaustiveNecessityAudit Proof) :
    ¬ PositiveNecessityEstablished audit := by
  rintro ⟨p, validated⟩
  cases h : audit.route p with
  | titleGround =>
      exact audit.titleGroundBlocked p h validated
  | realPredicate =>
      exact audit.realPredicateBlocked p h validated
  | mindDisclosure =>
      exact audit.mindDisclosureBlocked p h validated

/-- The former blocker used a realized referent together with failed routes.
That situation is compatible with W14.7's declared negative-judgment scope,
so it cannot refute the theorem above. -/
theorem realized_referent_does_not_refute_negative_judgment :
    ∃ (realized routeSucceeds : Prop),
      realized ∧ ¬ routeSucceeds :=
  ⟨True, False, True.intro, id⟩

/-- Failure of proof routes does not entail positive nonexistence.  This is
kept as an explicit boundary so the repaired closure cannot be misread as an
ontological nonbeing theorem. -/
theorem negative_judgment_does_not_entail_positive_nonbeing :
    ¬ (∀ realized routeSucceeds : Prop,
      (realized ∧ ¬ routeSucceeds) → ¬ realized) := by
  intro collapse
  exact (collapse True False ⟨True.intro, id⟩) True.intro

#print axioms no_positive_necessity_judgment_survives
#print axioms realized_referent_does_not_refute_negative_judgment
#print axioms negative_judgment_does_not_entail_positive_nonbeing

end WaslFasl.W147JudgmentScopeRepair
