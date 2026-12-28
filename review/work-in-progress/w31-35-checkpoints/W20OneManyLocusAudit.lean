import Lean
inductive Source | s
inductive Effect | a | b
inductive SourceAspect | only
def Direct : Source → Effect → Prop := fun _ _ => True
def Aspect : Effect → SourceAspect := fun _ => .only
def IntrinsicallyPlural : Prop :=
  ∃ x y : SourceAspect, x ≠ y
def DistinctOutputs : Prop := ∃ x y : Effect, x ≠ y ∧ Direct .s x ∧ Direct .s y
theorem sourceSimple : ¬ IntrinsicallyPlural := by
  rintro ⟨x,y,h⟩
  cases x <;> cases y
  exact h rfl
theorem realEffects : DistinctOutputs := by
  refine ⟨.a,.b,?_,trivial,trivial⟩
  intro h
  cases h
theorem sameSourceAspect : ∀ x y : Effect, Aspect x = Aspect y :=
  fun _ _ => rfl
theorem directManyNotInternalPlural : DistinctOutputs ∧ ¬ IntrinsicallyPlural :=
  ⟨realEffects,sourceSimple⟩
theorem locusBridgeSuffices {E I : Type} (d : E → I)
  (h : ∀ x y, x ≠ y → d x ≠ d y)
  (many : ∃ x y : E, x ≠ y) : ∃ x y : I, x ≠ y := by
  obtain ⟨x,y,hn⟩ := many
  exact ⟨d x,d y,h x y hn⟩
#print axioms sourceSimple
#print axioms realEffects
#print axioms sameSourceAspect
#print axioms directManyNotInternalPlural
#print axioms locusBridgeSuffices
