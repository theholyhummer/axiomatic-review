namespace E8
variable {A : Type}
variable (v : A) (dep constituent perfectionCond : A → Prop)
def selfNecessary : Prop := ∀ s, s ≠ v → ¬ dep s
theorem originalTarget
  (n : selfNecessary v dep)
  (constituentDep : ∀ s, constituent s → dep s)
  (perfectionDep : ∀ s, perfectionCond s → dep s)
  (s : A) (different : s ≠ v) :
  ¬ (constituent s ∨ perfectionCond s) := by
  intro h
  rcases h with h|h
  · exact n s different (constituentDep s h)
  · exact n s different (perfectionDep s h)
theorem identityDoesNotGiveTwo (p q : A) (hp : p = v) (hq : q = v) :
    p = q := hp.trans hq.symm
-- Explicit countermodel: no distinct dependency does not exclude
-- every unrelated, unconstrained distinct entity or relation.
theorem nonConstitutiveDistinctCompatible :
  selfNecessary false (fun _ => False) ∧ true ≠ false ∧
   ¬ ((fun _ : Bool => False) true ∨ (fun _ : Bool => False) true) := by
  refine ⟨?_, by decide, ?_⟩
  · intro _ _ h; exact h
  · intro h; exact h.elim id id
#print axioms originalTarget
#print axioms identityDoesNotGiveTwo
#print axioms nonConstitutiveDistinctCompatible
end E8
