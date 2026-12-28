import Init
set_option autoImplicit false
namespace W39Audit
structure Case where
  content : Nat
  realized : Bool
def c1 : Case := ⟨7,true⟩
def c2 : Case := ⟨7,false⟩
theorem conceptSameNotActualSame :
    c1.content = c2.content ∧ c1.realized ≠ c2.realized :=
  ⟨rfl,by intro h; cases h⟩
theorem retainingLimitDoesNotForceRealization :
    ∃ a b : Case, a.content=b.content ∧ a.realized=true ∧ b.realized=false :=
  ⟨c1,c2,rfl,rfl,rfl⟩
theorem noSameContentOpposite (P : Prop) : ¬ (P ∧ ¬ P) :=
  fun h => h.2 h.1
-- A difference of aspects can preserve opposite predicates without contradiction.
def trueAt (a : Bool) : Prop := a = true
theorem differentAspects :
    ∃ a b : Bool, trueAt a ∧ ¬ trueAt b :=
  ⟨true,false,rfl,by intro h; cases h⟩
structure Cognition where
  actual : Bool
  perceived : Bool
-- A true past reference is compatible with later awareness, not ontic production from awareness.
def before : Cognition := ⟨true,false⟩
def after : Cognition := ⟨true,true⟩
theorem appearsAfterExistence :
    before.actual = after.actual ∧ before.perceived=false ∧ after.perceived=true :=
  ⟨rfl,rfl,rfl⟩
theorem noInferenceFromUnknownToNonexistent :
    ∃ c : Cognition, c.perceived=false ∧ c.actual=true :=
  ⟨before,rfl,rfl⟩
structure Kind where
  genus : Nat
  diff : Bool
def kindA : Kind := ⟨1,true⟩
def kindB : Kind := ⟨1,false⟩
theorem commonGenusDistinctKinds :
    kindA.genus=kindB.genus ∧ kindA.diff≠kindB.diff :=
  ⟨rfl,by intro h; cases h⟩
structure Obj where
  t0 : Nat
  t1 : Nat
  dependent : Bool
  necessaryWithBearer : Bool
def changed (o : Obj) : Prop := o.t0 ≠ o.t1
def selfStanding (o : Obj) : Prop := o.dependent=false
def accident (o : Obj) : Prop := o.dependent=true
def ownChanged : Obj := ⟨1,2,false,false⟩
def depChanged : Obj := ⟨1,2,true,true⟩
theorem sameChangeWithTwoDependencyAssignments :
    changed ownChanged ∧ changed depChanged ∧ 
    ownChanged.t0=depChanged.t0 ∧ ownChanged.t1=depChanged.t1 ∧
    selfStanding ownChanged ∧ accident depChanged := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · change (1 : Nat) ≠ 2; decide
  · change (1 : Nat) ≠ 2; decide
theorem necessaryAccidentNotSelfStanding :
    ∃ o : Obj, o.necessaryWithBearer=true ∧ accident o ∧ ¬ selfStanding o :=
  ⟨depChanged,rfl,rfl,by intro h; cases h⟩
theorem exhaustiveDependency (o : Obj) : selfStanding o ∨ accident o := by
  rcases o with ⟨a,b,c,d⟩
  cases c
  · exact Or.inl rfl
  · exact Or.inr rfl
theorem exclusiveDependency (o : Obj) : ¬ (selfStanding o ∧ accident o) := by
  intro h
  have e : false=true := h.1.symm.trans h.2
  cases e
-- Same rule, different inputs and outputs: rule invariance alone does not imply stasis.
def rule (x : Bool) : Bool := !x
theorem invariantRuleWithDifferentOutputs :
    rule false=true ∧ rule true=false ∧ rule false ≠ rule true :=
  ⟨rfl,rfl,by intro h; cases h⟩
-- Satisfaction of a limit (actual retained content) with a positive manifest witness.
theorem manifestationWithNoContradiction :
    ∃ actual : Bool, actual=true ∧ ¬ actual=false :=
  ⟨true,rfl,by intro h; cases h⟩
#print axioms conceptSameNotActualSame
#print axioms retainingLimitDoesNotForceRealization
#print axioms noSameContentOpposite
#print axioms differentAspects
#print axioms appearsAfterExistence
#print axioms noInferenceFromUnknownToNonexistent
#print axioms commonGenusDistinctKinds
#print axioms sameChangeWithTwoDependencyAssignments
#print axioms necessaryAccidentNotSelfStanding
#print axioms exhaustiveDependency
#print axioms exclusiveDependency
#print axioms invariantRuleWithDifferentOutputs
#print axioms manifestationWithNoContradiction
end W39Audit
