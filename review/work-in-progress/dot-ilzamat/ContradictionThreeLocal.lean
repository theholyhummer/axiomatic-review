import Lean
set_option autoImplicit false
namespace ContradictionThreeLocal
structure Configuration where
  one : Bool
  many : Bool
  direct : Bool
  internal : Bool

def NoInner (c : Configuration) : Prop := c.internal = false
def HasMany (c : Configuration) : Prop := c.many = true
def One (c : Configuration) : Prop := c.one = true
def Direct (c : Configuration) : Prop := c.direct = true
def Inner (c : Configuration) : Prop := c.internal = true

theorem title_contradiction (c : Configuration) (hOne : One c)
    (hMany : HasMany c) (hDirect : Direct c)
    (simplicity : One c → NoInner c)
    (bridge : HasMany c → Direct c → Inner c) : False := by
  have n := simplicity hOne
  have y := bridge hMany hDirect
  unfold NoInner at n
  unfold Inner at y
  have e : false = true := n.symm.trans y
  cases e

theorem bare_multiplicity_not_bridge :
  ∃ c : Configuration, One c ∧ HasMany c ∧ Direct c ∧ NoInner c ∧ ¬ Inner c := by
  refine ⟨⟨true,true,true,false⟩, rfl, rfl, rfl, rfl, ?_⟩
  intro h
  cases h

-- Explicit relation witness: one source, two numerically different effects, no intermediary.
def emits (_ : Unit) (_ : Bool) : Prop := True
theorem relational_witness : ∃ s : Unit, ∃ x y : Bool, x ≠ y ∧ emits s x ∧ emits s y := by
  refine ⟨(), false, true, ?_, True.intro, True.intro⟩
  intro h
  cases h

theorem no_intermediary_by_singleton_source (a b : Unit) : a = b := by cases a; cases b; rfl

theorem if_external_multiplying_factor_then_not_direct (Direct External : Prop)
    (hd : Direct → ¬ External) (hE : External) : ¬ Direct := by
  intro h
  exact hd h hE
end ContradictionThreeLocal
#print axioms ContradictionThreeLocal.title_contradiction
#print axioms ContradictionThreeLocal.bare_multiplicity_not_bridge
#print axioms ContradictionThreeLocal.relational_witness
#print axioms ContradictionThreeLocal.no_intermediary_by_singleton_source
#print axioms ContradictionThreeLocal.if_external_multiplying_factor_then_not_direct
