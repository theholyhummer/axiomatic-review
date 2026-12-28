namespace W20Identity
inductive Rank where
| first | gap | third
deriving DecidableEq

def existingSame (_ : Unit) (r : Rank) : Prop :=
  r = Rank.first ∨ r = Rank.third

def existingOther (x : Bool) (r : Rank) : Prop :=
  (x = false ∧ r = Rank.first) ∨ (x = true ∧ r = Rank.third)

def qualitat (_ : Bool) : Nat := 0

theorem fullDescriptionNotSufficient :
    ∃ x y : Bool, x ≠ y ∧ qualitat x = qualitat y := by
  exact ⟨false,true,(by decide),rfl⟩

/-- Same domain referent at first and third; no actual existence at gap.
This uses ordinary identity, not a stipulated new equality predicate. -/
theorem sameReferenceAcrossGap :
    ∃ x y : Unit,
       existingSame x Rank.first ∧
       ¬ (∃ z : Unit, existingSame z Rank.gap) ∧
       existingSame y Rank.third ∧ x = y := by
  refine ⟨(),(),Or.inl rfl,?_,Or.inr rfl,rfl⟩
  intro h
  rcases h with ⟨z,hz⟩
  rcases hz with h1 | h3
  · cases h1
  · cases h3

/-- A second model with the same empty/nonempty temporal-occupancy pattern
but a numerically different later individual. -/
theorem distinctReferenceAcrossGap :
    ∃ x y : Bool,
       existingOther x Rank.first ∧
       ¬ (∃ z : Bool, existingOther z Rank.gap) ∧
       existingOther y Rank.third ∧ x ≠ y ∧ qualitat x = qualitat y := by
  refine ⟨false,true,Or.inl ⟨rfl,rfl⟩,?_,Or.inr ⟨rfl,rfl⟩,(by decide),rfl⟩
  intro h
  rcases h with ⟨z,hz⟩
  rcases hz with h1 | h3
  · cases h1.2
  · cases h3.2

/-- This extra premise is the exact dependence required by the authorial
universal argument; it is not a consequence of no contradiction alone. -/
theorem noRecreationFromPersistentGround {α : Type}
    (same : α → α → Prop) (persistent : α → α → Prop)
    (identityRequiresGround : ∀ x y, same x y → persistent x y)
    (x y : α) (noGround : ¬ persistent x y) : ¬ same x y :=
  fun hs => noGround (identityRequiresGround x y hs)

theorem relationCannotUndoPriorNumericalDifference {α : Type}
    (x y : α) (distinct : x ≠ y) (_laterRelation : α → α → Prop)
    : ¬ (x = y) := distinct
end W20Identity
#print axioms W20Identity.fullDescriptionNotSufficient
#print axioms W20Identity.sameReferenceAcrossGap
#print axioms W20Identity.distinctReferenceAcrossGap
#print axioms W20Identity.noRecreationFromPersistentGround
#print axioms W20Identity.relationCannotUndoPriorNumericalDifference

/- actual Lean4.19 --stdin --trust=0:
'W20Identity.fullDescriptionNotSufficient' does not depend on any axioms
'W20Identity.sameReferenceAcrossGap' does not depend on any axioms
'W20Identity.distinctReferenceAcrossGap' does not depend on any axioms
'W20Identity.noRecreationFromPersistentGround' does not depend on any axioms
'W20Identity.relationCannotUndoPriorNumericalDifference' does not depend on any axioms
-/
