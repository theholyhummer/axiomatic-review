import Lean
set_option autoImplicit false
namespace IlzamFourLocal

theorem concomitance_does_not_entail_self_sufficient :
  ¬ (∀ D A W : Prop, (D ↔ A) → D → W) := by
  intro h
  exact h True True False Iff.rfl True.intro

theorem if_concomitance_sufficient_then_all_witnesses {α : Type} 
    (associated sufficient : α → Prop)
    (h : ∀ x, associated x → sufficient x) (x : α) (hx : associated x) :
    sufficient x := h x hx

theorem same_reference_not_self_sufficiency :
  ¬ (∀ M E W : Prop, (M ↔ E) → M → W) := by
  intro h
  exact h True True False Iff.rfl True.intro

theorem observed_later_not_existence_source :
  ¬ (∀ Exists Observed : Prop, Exists → Observed) := by
  intro h
  exact h True False True.intro

theorem prior_nonbeing_excludes_necessary_no_absence
  (Necessary PreviouslyAbsent : Prop) (h : Necessary → ¬ PreviouslyAbsent)
  (hp : PreviouslyAbsent) : ¬ Necessary := by
  intro hn
  exact h hn hp

theorem strict_mutual_qiwam (a b : Nat) (h : a < b) : ¬ b < a := by
  intro g
  exact Nat.lt_irrefl a (Nat.lt_trans h g)
end IlzamFourLocal
#print axioms IlzamFourLocal.concomitance_does_not_entail_self_sufficient
#print axioms IlzamFourLocal.if_concomitance_sufficient_then_all_witnesses
#print axioms IlzamFourLocal.same_reference_not_self_sufficiency
#print axioms IlzamFourLocal.observed_later_not_existence_source
#print axioms IlzamFourLocal.prior_nonbeing_excludes_necessary_no_absence
#print axioms IlzamFourLocal.strict_mutual_qiwam
