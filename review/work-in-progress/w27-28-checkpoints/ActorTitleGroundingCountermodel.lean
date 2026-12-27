namespace ActorTitleGroundingCountermodel
inductive Role | actorSubject | acceptance | actualEffect | agencyTitle deriving DecidableEq
def height : Role → Nat
  | .actorSubject => 0
  | .acceptance => 1
  | .actualEffect => 2
  | .agencyTitle => 3
def StrictGround (cause effect : Role) : Prop := height cause < height effect
theorem subject_grounds_acceptance : StrictGround .actorSubject .acceptance := by unfold StrictGround height; decide
theorem acceptance_grounds_completion : StrictGround .acceptance .actualEffect := by unfold StrictGround height; decide
theorem completion_grounds_title : StrictGround .actualEffect .agencyTitle := by unfold StrictGround height; decide
theorem no_strict_cycle (x y : Role) : StrictGround x y → ¬ StrictGround y x := by
  intro h k
  exact Nat.lt_asymm h k
theorem subject_not_title : Role.actorSubject ≠ Role.agencyTitle := by decide
-- Two states, the same recipient readiness in both, actor subject present
-- in one and absent in the other. Actual agency title occurs only with effect.
def Present (w : Bool) : Prop := w = true
def Ready (_ : Bool) : Prop := True
def Accept (w : Bool) : Prop := Present w ∧ Ready w
def Complete (w : Bool) : Prop := Accept w
def Acting (w : Bool) : Prop := Complete w
theorem accept_requires_subject (w : Bool) : Accept w → Present w := And.left
theorem complete_requires_accept (w : Bool) : Complete w → Accept w := id
theorem title_requires_effect (w : Bool) : Acting w → Complete w := id
theorem ready_without_subject : Ready false ∧ ¬ Present false := by
  exact ⟨trivial, by intro h; cases h⟩
theorem dependent_acceptance : (∀ w, Ready w) ∧ Accept true ∧ ¬ Accept false := by
  refine ⟨fun _ => trivial, ⟨rfl,trivial⟩, ?_⟩
  intro h
  cases h.1
#print axioms subject_grounds_acceptance
#print axioms acceptance_grounds_completion
#print axioms completion_grounds_title
#print axioms no_strict_cycle
#print axioms subject_not_title
#print axioms accept_requires_subject
#print axioms complete_requires_accept
#print axioms title_requires_effect
#print axioms ready_without_subject
#print axioms dependent_acceptance
end ActorTitleGroundingCountermodel

-- Lean 4.19.0 --trust=0 output:
-- 'ActorTitleGroundingCountermodel.subject_grounds_acceptance' does not depend on any axioms
-- 'ActorTitleGroundingCountermodel.acceptance_grounds_completion' does not depend on any axioms
-- 'ActorTitleGroundingCountermodel.completion_grounds_title' does not depend on any axioms
-- 'ActorTitleGroundingCountermodel.no_strict_cycle' does not depend on any axioms
-- 'ActorTitleGroundingCountermodel.subject_not_title' does not depend on any axioms
-- 'ActorTitleGroundingCountermodel.accept_requires_subject' does not depend on any axioms
-- 'ActorTitleGroundingCountermodel.complete_requires_accept' does not depend on any axioms
-- 'ActorTitleGroundingCountermodel.title_requires_effect' does not depend on any axioms
-- 'ActorTitleGroundingCountermodel.ready_without_subject' does not depend on any axioms
-- 'ActorTitleGroundingCountermodel.dependent_acceptance' does not depend on any axioms
