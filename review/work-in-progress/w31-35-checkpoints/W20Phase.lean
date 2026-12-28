namespace W20Phase
def occursAfter (p : Bool → Prop) : Prop := ¬ p false ∧ p true
def sufficient (c p : Bool → Prop) : Prop := ∀ t, c t → p t
theorem necessityWithOccurrence :
    ∃ c p : Bool → Prop, occursAfter p ∧ sufficient c p ∧ c true := by
  refine ⟨(fun t => t = true),(fun t => t = true),?_⟩
  exact ⟨⟨(by decide),rfl⟩,(fun _ h => h),rfl⟩
theorem specifiedSufficiency (c p : Bool → Prop) (h : sufficient c p)
    (t : Bool) (hc : c t) : p t := h t hc
theorem failedEntailmentRefutesCompleteness (c p : Bool → Prop)
    (t : Bool) (hc : c t) (hp : ¬ p t) : ¬ sufficient c p :=
  fun h => hp (h t hc)
/-- A determinate structurally generated phase need not have an external
specifier. This semantic countermodel does not assert that this is the actual
metaphysical world. It refutes an unsupported inference to externality. -/
theorem structuralSpecifierCountermodel :
    ∃ phase internal external : Bool → Prop,
       occursAfter phase ∧ sufficient internal phase ∧
       internal true ∧ ¬ (∃ t, external t) := by
  refine ⟨(fun t => t = true), (fun t => t = true), (fun _ => False), ?_⟩
  exact ⟨⟨(by decide),rfl⟩,(fun _ h => h),rfl,
    (fun h => h.elim (fun _ hf => hf))⟩
end W20Phase
#print axioms W20Phase.necessityWithOccurrence
#print axioms W20Phase.specifiedSufficiency
#print axioms W20Phase.failedEntailmentRefutesCompleteness
#print axioms W20Phase.structuralSpecifierCountermodel

/- actual Lean4.19 --stdin --trust=0:
'W20Phase.necessityWithOccurrence' does not depend on any axioms
'W20Phase.specifiedSufficiency' does not depend on any axioms
'W20Phase.failedEntailmentRefutesCompleteness' does not depend on any axioms
'W20Phase.structuralSpecifierCountermodel' does not depend on any axioms
-/
