-- These are logical countervaluations of specific inferential transitions.
-- They are not assertions of metaphysical possibility of any external ontology.
namespace ComparativeW12
def accepts (_h : Unit) (_n : Nat) : Prop := True

theorem oneBearerUnboundedManyRelata :
    ∃ h : Unit, (∀ n, accepts h n) ∧ (∀ h' : Unit, h' = h) := by
  exact ⟨(),fun _ => True.intro,fun h => by cases h; rfl⟩
theorem unboundedRelata : ∀ n : Nat, ∃ m : Nat, n < m :=
  fun n => ⟨n+1, Nat.lt_succ_self n⟩

def sameQualitativeProfile (_a : Bool) : Nat → Bool := fun _ => false
def weaklyRelated (a b : Bool) : Prop := a ≠ b

theorem symmetricProfileWithWeakDifference :
    sameQualitativeProfile false = sameQualitativeProfile true ∧
    weaklyRelated false true ∧ weaklyRelated true false ∧
    ¬ weaklyRelated false false ∧ ¬ weaklyRelated true true := by
  refine ⟨rfl, ?_, ?_, fun h => h rfl, fun h => h rfl⟩
  · intro h; cases h
  · intro h; cases h

theorem relationIrreflexiveImpliesDistinct {α : Type} (rel : α → α → Prop)
    (h : ∀ a, ¬ rel a a) {a b : α} (hab : rel a b) : a ≠ b := by
  intro e
  rw [← e] at hab
  exact h a hab

-- Two judgments can be governed by different criteria, with the same domain.
def admittedByNorm (_a : Unit) : Prop := False
def logicallyDescribed (_a : Unit) : Prop := True
theorem normativeExclusionDoesNotEntailLogicalImpossibility :
    ¬ admittedByNorm () ∧ logicallyDescribed () :=
  ⟨fun h => h, True.intro⟩

-- The sort of a simple object differs from the region/stuff that bears its spatial divisions.
def simpleObject (_o : Unit) : Prop := True
def regionPart (_r : Unit) (_p : Bool) : Prop := True
def partOfObject (_o : Unit) (_p : Bool) : Prop := False
theorem differentPartSorts :
    simpleObject () ∧ regionPart () false ∧ regionPart () true ∧
    false ≠ true ∧ ¬ partOfObject () false ∧ ¬ partOfObject () true :=
  ⟨True.intro, True.intro, True.intro, by decide, fun h => h, fun h => h⟩

-- Equal count is consistent with unequal positive magnitudes.
theorem equalCountUnequalMagnitude :
    (2 : Nat) = 2 ∧ (1+1 : Nat) ≠ (2+2 : Nat) :=
  ⟨rfl, by decide⟩

-- For primitive individual identity, qualitative equality does not identify bearers.
theorem sharedAcceptancesNoIdentity :
    ∃ (acceptance : Bool → Nat → Prop) (a b : Bool),
      a ≠ b ∧ (∀ n, acceptance a n ↔ acceptance b n) :=
  ⟨fun _ _ => True,false,true,by decide,fun _ => Iff.rfl⟩

#print axioms oneBearerUnboundedManyRelata
#print axioms unboundedRelata
#print axioms symmetricProfileWithWeakDifference
#print axioms relationIrreflexiveImpliesDistinct
#print axioms normativeExclusionDoesNotEntailLogicalImpossibility
#print axioms differentPartSorts
#print axioms equalCountUnequalMagnitude
#print axioms sharedAcceptancesNoIdentity
end ComparativeW12
