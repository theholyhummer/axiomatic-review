import Lean
namespace Q8SameContentDistinctGrant
inductive Slot where
 | a | b | b2 | b3 | kD | kAlt | grantD
 deriving DecidableEq
structure Regime where
  aWarrant : Bool
-- All four input slots contain the same S, and all have the exact formal
-- certificate of S. B and the alternative route are genuinely warranted in
-- both regimes; A is a separate grant position, not the bare content S.
def sameS : Slot → Prop
 | .a | .b | .b2 | .b3 => True
 | _ => False
def right (z : Regime) : Slot → Prop
 | .a | .kD | .grantD => z.aWarrant = true
 | .b | .b2 | .b3 | .kAlt => True
def cert (_ : Regime) : Slot → Prop
 | .grantD => False
 | _ => True
def x : Regime := ⟨true⟩
def y : Regime := ⟨false⟩
theorem sameFormalContents : ∀ p, cert x p ↔ cert y p := by
 intro p; cases p <;> exact Iff.rfl
theorem actualJointGrant (z : Regime) :
 right z .a → right z .b → right z .kD := fun h _ => h
theorem actualAlternateGrant (z : Regime) :
 right z .b2 → right z .b3 → right z .kAlt := fun _ _ => True.intro
theorem grantDExactlyJoint (z : Regime) :
 right z .grantD ↔ right z .a ∧ right z .b :=
 ⟨fun h => ⟨h,True.intro⟩,fun h => h.1⟩
theorem separateRouteCannotByItselfRestoreD (z : Regime)
 (na : ¬ right z .a) (_hAlt : right z .kAlt) : ¬ right z .grantD :=
 fun hg => na ((grantDExactlyJoint z).1 hg).1
theorem actualSAndAltRightsWithoutA :
 sameS .a ∧ sameS .b ∧
 cert y .a ∧ cert y .b ∧
 right y .b ∧ right y .kAlt ∧
 ¬ right y .a ∧ ¬ right y .grantD ∧ right x .grantD := by
 refine ⟨True.intro,True.intro,True.intro,True.intro,True.intro,
  True.intro,?_,?_,rfl⟩
 · exact Bool.noConfusion
 · exact separateRouteCannotByItselfRestoreD y Bool.noConfusion True.intro
#print axioms sameFormalContents
#print axioms actualJointGrant
#print axioms actualAlternateGrant
#print axioms grantDExactlyJoint
#print axioms separateRouteCannotByItselfRestoreD
#print axioms actualSAndAltRightsWithoutA
end Q8SameContentDistinctGrant
