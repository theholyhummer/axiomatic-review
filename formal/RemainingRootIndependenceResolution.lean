import Q5StrictReaudit
import Q7StrictReaudit

namespace WaslFasl.RemainingRootIndependenceResolution

theorem q5_original_regress_root_is_not_forced :
    ¬ (∀ (prior : Nat → Nat → Prop) (actual : Nat → Prop),
      (∀ a b c, prior a b → prior b c → prior a c) →
      (∀ a, ¬ prior a a) →
      actual 0 →
      (∀ x, actual x → ∃ y, prior y x ∧ actual y) →
      ∃ root, actual root ∧ ∀ y, ¬ prior y root) :=
  WaslFasl.Q5StrictReaudit.local_actual_dependence_does_not_entail_a_root

theorem q75_q76_terminal_bearer_is_not_forced :
    ∃ (prior : Nat → Nat → Prop) (actual : Nat → Prop),
      (∀ a b c, prior a b → prior b c → prior a c) ∧
      (∀ a, ¬ prior a a) ∧
      actual 0 ∧
      (∀ x, actual x → ∃ y, prior y x ∧ actual y) ∧
      ¬ (∃ root, actual root ∧ ∀ y, ¬ prior y root) :=
  WaslFasl.Q7StrictReaudit.local_actual_support_still_allows_no_terminal_bearer

namespace W14Model

def Actual (_ : Bool) : Prop := True
def Ground (a b : Bool) : Prop := a = false ∧ b = true

theorem ground_irreflexive : ∀ x, ¬ Ground x x := by
  intro x h
  rcases h with ⟨hxFalse, hxTrue⟩
  cases x
  · exact Bool.noConfusion hxTrue
  · exact Bool.noConfusion hxFalse

theorem ground_transitive :
    ∀ a b c, Ground a b → Ground b c → Ground a c := by
  intro a b c hab hbc
  rcases hab with ⟨haFalse, hbTrue⟩
  rcases hbc with ⟨hbFalse, hcTrue⟩
  have impossible : true = false := hbTrue.symm.trans hbFalse
  exact False.elim (Bool.noConfusion impossible)

end W14Model

theorem w14_distinct_actual_ground_is_consistent :
    W14Model.Actual false ∧
    W14Model.Actual true ∧
    false ≠ true ∧
    W14Model.Ground false true := by
  refine ⟨True.intro, True.intro, ?_, ⟨rfl, rfl⟩⟩
  decide

namespace W147Model

def Realized (entity : Bool) : Prop := entity = true
def Necessary (entity : Bool) : Prop := ∀ _state : Bool, entity = true
def RouteSucceeds (_ : Bool) : Prop := False

end W147Model

theorem w147_realized_necessary_referent_is_consistent :
    ∃ entity : Bool,
      W147Model.Realized entity ∧
      W147Model.Necessary entity ∧
      ¬ W147Model.RouteSucceeds entity := by
  refine ⟨true, rfl, ?_, ?_⟩
  · intro state
    rfl
  · exact id

namespace W16Model

def Form (_ : Bool) : Prop := False
def Hyle (_ : Bool) : Prop := False
def Ground (a b : Bool) : Prop := a = false ∧ b = true

end W16Model

theorem w16_external_ground_survives_internal_exhaustion :
    (∀ x, ¬ W16Model.Form x) ∧
    (∀ x, ¬ W16Model.Hyle x) ∧
    W16Model.Ground false true := by
  refine ⟨?_, ?_, ⟨rfl, rfl⟩⟩
  · intro x h
    exact h
  · intro x h
    exact h

#print axioms q5_original_regress_root_is_not_forced
#print axioms q75_q76_terminal_bearer_is_not_forced
#print axioms W14Model.ground_irreflexive
#print axioms W14Model.ground_transitive
#print axioms w14_distinct_actual_ground_is_consistent
#print axioms w147_realized_necessary_referent_is_consistent
#print axioms w16_external_ground_survives_internal_exhaustion

end WaslFasl.RemainingRootIndependenceResolution
