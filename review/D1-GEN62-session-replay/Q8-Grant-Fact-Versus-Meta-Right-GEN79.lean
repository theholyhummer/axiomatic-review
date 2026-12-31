import Lean
namespace Q8GrantFactVersusMetaRight
inductive Slot where | a | b | k | r
 deriving DecidableEq
structure Regime where
  metaWarrant : Bool
-- Both input rights, actual conjunctive transfer and output right are
-- granted in every regime.  Only the normative warrant of the distinct
-- judgement "this grant occurred" is varied.
def H (z : Regime) : Slot → Prop
 | .a | .b | .k => True
 | .r => z.metaWarrant = true
def ActualGrant (z : Regime) : Prop := H z .a ∧ H z .b ∧ H z .k
def contentTrue (z : Regime) : Slot → Prop
 | .r => ActualGrant z
 | _ => True
def cert (_ : Regime) (_ : Slot) : Prop := True
def u : Regime := ⟨true⟩
def v : Regime := ⟨false⟩
theorem grantedInputsTransfer (z : Regime) :
 H z .a → H z .b → H z .k := fun _ _ => True.intro
theorem actualGrantInBoth (z : Regime) : ActualGrant z :=
 ⟨True.intro,True.intro,True.intro⟩
theorem factivity (z : Regime) (p : Slot) : H z p → contentTrue z p := by
 cases p <;> intro _ <;> try exact True.intro
 exact actualGrantInBoth z
theorem certSame (p : Slot) : cert u p ↔ cert v p := Iff.rfl
inductive Root (z : Regime) : Slot → Slot → Prop where
 | a : Root z .a .a
 | b : Root z .b .b
 | k : Root z .a .k
 | r : H z .r → Root z .r .r
theorem rootsAllActualRights (z : Regime) (p : Slot) :
 H z p → ∃ q, H z q ∧ Root z q p := by
 intro h
 cases p
 · exact ⟨.a,True.intro,Root.a⟩
 · exact ⟨.b,True.intro,Root.b⟩
 · exact ⟨.a,True.intro,Root.k⟩
 · exact ⟨.r,h,Root.r h⟩
theorem sameActualGrantDifferentMetaRight :
 ActualGrant u ∧ ActualGrant v ∧
 (∀ p, cert u p ↔ cert v p) ∧
 H u .r ∧ ¬ H v .r := by
 refine ⟨actualGrantInBoth u,actualGrantInBoth v,certSame,rfl,?_⟩
 exact Bool.noConfusion
#print axioms grantedInputsTransfer
#print axioms actualGrantInBoth
#print axioms factivity
#print axioms certSame
#print axioms rootsAllActualRights
#print axioms sameActualGrantDifferentMetaRight
end Q8GrantFactVersusMetaRight
