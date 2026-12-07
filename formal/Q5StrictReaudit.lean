import BookProofs

namespace WaslFasl.Q5StrictReaudit

/-- The local strict-dependence conditions actually used before the disputed
regress step do not entail a terminal ground.  This theorem packages the
existing countermodel as a direct non-entailment of the universal root claim. -/
theorem local_actual_dependence_does_not_entail_a_root :
    ¬ (∀ (prior : Nat → Nat → Prop) (actual : Nat → Prop),
      (∀ a b c, prior a b → prior b c → prior a c) →
      (∀ a, ¬ prior a a) →
      actual 0 →
      (∀ x, actual x → ∃ y, prior y x ∧ actual y) →
      ∃ root, actual root ∧ ∀ y, ¬ prior y root) := by
  intro universalRoot
  obtain ⟨prior, actual, transitive, irreflexive, actualZero, predecessor, noRoot⟩ :=
    WaslFasl.PriorTwo.Q5.strict_transitive_actual_regress_countermodel
  exact noRoot (universalRoot prior actual transitive irreflexive actualZero predecessor)

/-- The manuscript's intermediary division omits the mediated case: an
intermediary can actually possess what is transmitted while being neither an
independent source nor a sheer non-possessor. -/
theorem mediated_intermediary_is_a_third_case (carrier : Nat) :
    WaslFasl.PriorTwo.Q5.possessesAt 0 carrier ∧
      ¬ WaslFasl.PriorTwo.NonTransferred
        (WaslFasl.PriorTwo.Q5.possessesAt 0)
        WaslFasl.PriorTwo.regressEdge carrier ∧
      ∃ state,
        WaslFasl.PriorTwo.Q5.possessesAt state (carrier + 1) ∧
        ¬ WaslFasl.PriorTwo.Q5.possessesAt state carrier :=
  WaslFasl.PriorTwo.Q5.intermediary_possession_is_a_third_case carrier

/-- The exact sufficient repair already available in the formal corpus is
well-foundedness of actual constitutive dependence together with the exhaustive
basis-or-predecessor division.  It is recorded as sufficient, not silently
promoted to a premise of the original theorem. -/
theorem well_founded_repair_is_sufficient
    {Node : Type} (prior : Node → Node → Prop) (actual : Node → Prop)
    (wf : WellFounded prior)
    (division : ∀ x, actual x →
      (∀ y, ¬ prior y x) ∨ ∃ y, prior y x ∧ actual y) :
    ∀ x, actual x → ∃ root, actual root ∧ ∀ y, ¬ prior y root :=
  WaslFasl.PriorTwo.Q5.well_founded_actual_dependence_reaches_basis
    prior actual wf division

#print axioms local_actual_dependence_does_not_entail_a_root
#print axioms mediated_intermediary_is_a_third_case
#print axioms well_founded_repair_is_sufficient

end WaslFasl.Q5StrictReaudit
