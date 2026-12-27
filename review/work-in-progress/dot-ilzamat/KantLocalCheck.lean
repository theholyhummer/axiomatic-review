import Lean
set_option autoImplicit false
namespace ContradictionsKantLocal
-- A scope-sensitive body distinguishes reports, domain predicates, and actuality.
theorem opposite_actual_truth_impossible (P : Prop) : ¬ (P ∧ ¬ P) := by
  intro h
  exact h.2 h.1

theorem both_scoped_claims_false_if_subject_absent (E P : Prop) (h : ¬ E) :
    ¬ (E ∧ P) ∧ ¬ (E ∧ ¬ P) := by
  constructor <;> intro hv <;> exact h hv.1

theorem opposite_scoped_claims_impossible_same_scope (E P : Prop) :
    ¬ ((E ∧ P) ∧ (E ∧ ¬ P)) := by
  intro h
  exact h.2.2 h.1.2

theorem scoped_claims_can_coexist_distinct_domains :
    ∃ E₁ E₂ P₁ P₂ : Prop, (E₁ ∧ P₁) ∧ (E₂ ∧ ¬ P₂) := by
  refine ⟨True, True, True, False, ?_⟩
  exact ⟨⟨True.intro, True.intro⟩, ⟨True.intro, id⟩⟩

theorem occurrence_not_actuality : ¬ (∀ Occ Exists : Prop, Occ → Exists) := by
  intro h
  exact h True False True.intro

theorem occurrence_not_truth : ¬ (∀ Occ Content : Prop, Occ → Content) := by
  intro h
  exact h True False True.intro

theorem reports_do_not_entail_both_true :
    ¬ (∀ ReportA ReportB P : Prop, ReportA ∧ ReportB → P ∧ ¬ P) := by
  intro h
  exact opposite_actual_truth_impossible True (h True True True ⟨True.intro, True.intro⟩)

theorem local_rule_not_universal :
    ¬ (∀ A B : Bool → Prop, (∀ x, x = true → A x → B x) → ∀ x, A x → B x) := by
  intro h
  have q := h (fun _ => True) (fun x => x = true) (by intro x hx _; exact hx) false True.intro
  cases q

theorem strict_rank_mutual_impossible (a b : Nat) (h : a < b) : ¬ (b < a) := by
  intro h'
  exact Nat.lt_irrefl a (Nat.lt_trans h h')

theorem equirank_functions_possible : ∃ a b : Nat, a = b ∧ ¬ a < b ∧ ¬ b < a := by
  exact ⟨0, 0, rfl, Nat.lt_irrefl _, Nat.lt_irrefl _⟩
end ContradictionsKantLocal
#print axioms ContradictionsKantLocal.opposite_actual_truth_impossible
#print axioms ContradictionsKantLocal.both_scoped_claims_false_if_subject_absent
#print axioms ContradictionsKantLocal.opposite_scoped_claims_impossible_same_scope
#print axioms ContradictionsKantLocal.scoped_claims_can_coexist_distinct_domains
#print axioms ContradictionsKantLocal.occurrence_not_actuality
#print axioms ContradictionsKantLocal.occurrence_not_truth
#print axioms ContradictionsKantLocal.reports_do_not_entail_both_true
#print axioms ContradictionsKantLocal.local_rule_not_universal
#print axioms ContradictionsKantLocal.strict_rank_mutual_impossible
#print axioms ContradictionsKantLocal.equirank_functions_possible
