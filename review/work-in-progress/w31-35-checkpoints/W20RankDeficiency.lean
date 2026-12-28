namespace W20RankDeficiency
def externalLimit (_ _ : Bool) : Prop := False
def perfectionDepends (_ _ : Bool) : Prop := False
def absolute (x : Bool) : Prop :=
  (∀ y, ¬ externalLimit y x) ∧ (∀ y, ¬ perfectionDepends x y)
theorem allAbsolute (x : Bool) : absolute x :=
  ⟨(fun _ h => h), (fun _ h => h)⟩
theorem t4DoesNotEntailUnique :
    ∃ x y : Bool, x ≠ y ∧ absolute x ∧ absolute y :=
  ⟨false,true,(by decide),allAbsolute false,allAbsolute true⟩
theorem uniqueAbsoluteImpliesRankDefect {α : Type}
    (Abs : α → Prop) (a x : α)
    (unique : ∀ z, Abs z → z = a) (different : x ≠ a) :
    ¬ Abs x := fun h => different (unique x h)
theorem noDefectRemovalWithSamePremises (B M T : Prop)
    (ground : B → M) (answer : B ∧ T → ¬ M) : ¬ (B ∧ T) :=
  fun h => answer h (ground h.1)
def separateProofA : True := True.intro
def separateProofB : True ∧ True := ⟨True.intro, True.intro⟩
theorem equivalenceDespiteSeparateProofs : True ↔ (True ∧ True) :=
  ⟨(fun _ => separateProofB), (fun _ => separateProofA)⟩
theorem limitedRankEntailsPrivation (given rank lack : Prop)
    (giving : given → rank) (limit : rank → lack) : given → lack :=
  fun h => limit (giving h)
end W20RankDeficiency
#print axioms W20RankDeficiency.t4DoesNotEntailUnique
#print axioms W20RankDeficiency.uniqueAbsoluteImpliesRankDefect
#print axioms W20RankDeficiency.noDefectRemovalWithSamePremises
#print axioms W20RankDeficiency.equivalenceDespiteSeparateProofs
#print axioms W20RankDeficiency.limitedRankEntailsPrivation

/- actual Lean4.19 --stdin --trust=0:
'W20RankDeficiency.t4DoesNotEntailUnique' does not depend on any axioms
'W20RankDeficiency.uniqueAbsoluteImpliesRankDefect' does not depend on any axioms
'W20RankDeficiency.noDefectRemovalWithSamePremises' does not depend on any axioms
'W20RankDeficiency.equivalenceDespiteSeparateProofs' does not depend on any axioms
'W20RankDeficiency.limitedRankEntailsPrivation' does not depend on any axioms
-/
