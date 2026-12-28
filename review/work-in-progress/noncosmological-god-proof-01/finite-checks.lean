import Lean
-- These are finite inference sanity tests, not proofs of the historical authors' whole systems.
theorem moral_scope : ∃ (duty endPossible personalCause : Bool), duty = true ∧ endPossible = true ∧ personalCause = false := ⟨true,true,false,rfl,rfl,rfl⟩
theorem appearance_scope : ∃ (appears justified truth : Bool), appears = true ∧ justified = true ∧ truth = false := ⟨true,true,false,rfl,rfl,rfl⟩
theorem rational_reliability_scope : ∃ (adaptive reliable : Bool → Bool), (∀ b, adaptive b = true) ∧ reliable true ≠ reliable false := ⟨fun _ => true, id, fun _ => rfl, by decide⟩
theorem correlated_testimony : (List.replicate 4 false).all (· == false) = true := by decide
theorem bayes_counterexample : (9:Nat) * 100 > 108 ∧ 2*9 < 108 := by decide
theorem coordinate_counterexample : (2:Nat) < 4 := by decide
theorem desire_scope : ∃ (desire fulfilled : Nat → Prop), (∀ n, desire n) ∧ ¬ ∃ n, fulfilled n := ⟨fun _ => True, fun _ => False, fun _ => True.intro, fun ⟨_,h⟩ => h⟩
#print axioms moral_scope
#print axioms appearance_scope
#print axioms rational_reliability_scope
#print axioms correlated_testimony
#print axioms bayes_counterexample
#print axioms coordinate_counterexample
#print axioms desire_scope
