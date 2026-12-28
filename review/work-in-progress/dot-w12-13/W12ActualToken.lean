import Lean
namespace W12ActualToken
variable {U T R : Type}
-- Q11/17: a numerically fixed actual occurrence has its own determined bearer.
theorem bearerUniqueGivenToken
  (B : T → U → Prop)
  (functional : ∀ t x y, B t x → B t y → x=y)
  {t : T} {x y : U} (hx : B t x) (hy : B t y) : x=y :=
 functional t x y hx hy
-- Each first bearer must actually bear the one token; this is the missing substantive premise.
theorem firstUniqueFromSharedToken
  (First : U → Prop) (B : T → U → Prop) (t : T)
  (functional : ∀ t x y, B t x → B t y → x=y)
  (coverage : ∀ x, First x → B t x)
  : ∀ x y, First x → First y → x=y := by
  intro x y hx hy
  exact functional t x y (coverage x hx) (coverage y hy)
-- A common description of every token is not the same as one identical token.
def B₂ (t x : Bool) : Prop := t=x
def First₂ (_ : Bool) : Prop := True
def SharedKind₂ (_ : Bool) : Prop := True
theorem actualKindCountermodel :
 (∀ t x y, B₂ t x → B₂ t y → x=y) ∧
 (∀ x, First₂ x → ∃ t, SharedKind₂ t ∧ B₂ t x) ∧
 ¬ (∀ x y, First₂ x → First₂ y → x=y) := by
 refine ⟨?_,?_,?_⟩
 · intro t x y hx hy; exact hx.symm.trans hy
 · intro x _; exact ⟨x,True.intro,rfl⟩
 · intro h; exact Bool.noConfusion (h false true True.intro True.intro)
-- Q11/29: one common endpoint, multiple relations, does not identify their other endpoints.
def Rel₂ (x : Bool) (_ : Unit) : Prop := True
theorem sharedTerminusCountermodel :
 (∀ x : Bool, Rel₂ x ()) ∧ false ≠ true := ⟨fun _ => True.intro,by decide⟩
-- Local subject in every resource cannot be converted to one global actual token.
theorem noGlobalToken : ¬ ∃ t : Bool, ∀ x, First₂ x → B₂ t x := by
 intro h
 obtain ⟨t,ht⟩ := h
 exact Bool.noConfusion ((ht false True.intro).symm.trans (ht true True.intro))
-- With at least one actual first bearer and established coverage, existence + uniqueness, no weakening.
theorem exactUniqueIfWitness
 (First : U → Prop) (B : T → U → Prop) (t : T)
 (functional : ∀ t x y, B t x → B t y → x=y)
 (coverage : ∀ x, First x → B t x) (witness : ∃ x, First x) :
 ∃ x, First x ∧ ∀ y, First y → y=x := by
 obtain ⟨x,hx⟩ := witness; refine ⟨x,hx,?_⟩
 intro y hy
 exact functional t y x (coverage y hy) (coverage x hx)
end W12ActualToken
#print axioms W12ActualToken.bearerUniqueGivenToken
#print axioms W12ActualToken.firstUniqueFromSharedToken
#print axioms W12ActualToken.actualKindCountermodel
#print axioms W12ActualToken.sharedTerminusCountermodel
#print axioms W12ActualToken.noGlobalToken
#print axioms W12ActualToken.exactUniqueIfWitness
