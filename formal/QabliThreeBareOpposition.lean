namespace WaslFasl.QabliThreeBareOpposition

-- The proposed answer is fixed within each case. Bare opposition does
-- not add an independently proved application of the law.
theorem both_orientations (offered : Bool) :
    ∃ warranted : Bool, offered = warranted ∧ (!offered) ≠ warranted := by
  refine ⟨offered, rfl, ?_⟩
  cases offered <;> decide

theorem bare_opposition_does_not_refute_position :
    ¬ (∀ P Q : Prop, ¬ (P ∧ Q) → ¬ Q) := by
  intro counterclaim
  exact counterclaim False True (fun h => h.1) True.intro

end WaslFasl.QabliThreeBareOpposition
