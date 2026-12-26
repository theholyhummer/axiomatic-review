import Init
namespace W20UniversalCausalityQuantifierAudit
inductive Obj | first | dependent deriving DecidableEq
open Obj
-- The single strict dependency edge points from an independent root to a dependent term.
def actual (_ : Obj) : Prop := True
def grounds (a b : Obj) : Prop := a = first ∧ b = dependent
def rootInSameGround (a b : Obj) : Prop :=
  (a = b ∨ grounds a b) ∧ (∀ c, ¬ grounds c a)

theorem no_self_ground : ∀ a, ¬ grounds a a := by
  intro a h
  exact Obj.noConfusion (h.1.symm.trans h.2)

theorem every_actual_has_root_in_complete_ground :
    ∀ b, actual b → ∃ a, actual a ∧ rootInSameGround a b := by
  intro b _
  refine ⟨first, trivial, ?_, ?_⟩
  · cases b with
    | first => exact Or.inl rfl
    | dependent => exact Or.inr ⟨rfl, rfl⟩
  · intro c h
    exact Obj.noConfusion h.2

theorem completeness_root_refutes_universal_dependence
    (A : Obj → Prop) (R : Obj → Obj → Prop)
    (root : ∃ a, A a ∧ ∀ c, ¬ R c a) :
    ¬ (∀ b, A b → ∃ c, R c b) := by
  intro h
  obtain ⟨a, ha, hn⟩ := root
  obtain ⟨c, hc⟩ := h a ha
  exact hn c hc

theorem every_actual_has_root_but_some_actual_has_ground :
    (∀ b, actual b → ∃ a, actual a ∧ rootInSameGround a b) ∧
    (∃ b, actual b ∧ ∃ c, grounds c b) ∧
    ¬ (∀ b, actual b → ∃ c, grounds c b) ∧
    ¬ (∀ b, actual b → ∀ c, ¬ grounds c b) := by
  refine ⟨every_actual_has_root_in_complete_ground, ⟨dependent, trivial, first, rfl, rfl⟩, ?_, ?_⟩
  · apply completeness_root_refutes_universal_dependence actual grounds
    exact ⟨first, trivial, fun c h => Obj.noConfusion h.2⟩
  · intro h
    exact h dependent trivial first ⟨rfl,rfl⟩

-- The conclusion is only for the particular completed ground relation R,
-- not for a distinct causal relation S or all respects of an object.
def anotherGround (a b : Obj) : Prop := a = dependent ∧ b = first

theorem root_in_one_respect_does_not_exclude_other_relation :
    rootInSameGround first dependent ∧ anotherGround dependent first := by
  refine ⟨⟨Or.inr ⟨rfl,rfl⟩, ?_⟩, ⟨rfl,rfl⟩⟩
  intro c h; exact Obj.noConfusion h.2
#print axioms no_self_ground
#print axioms every_actual_has_root_in_complete_ground
#print axioms completeness_root_refutes_universal_dependence
#print axioms every_actual_has_root_but_some_actual_has_ground
#print axioms root_in_one_respect_does_not_exclude_other_relation
end W20UniversalCausalityQuantifierAudit
