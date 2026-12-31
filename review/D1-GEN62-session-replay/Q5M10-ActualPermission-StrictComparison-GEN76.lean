import Lean
namespace Q5M10ActualPermission
universe u
variable {R : Type u}
theorem completeJointImpossible (CA CR J HA HR : R → Prop)
 (anti : ∀ r, HA r → HR r → False)
 (transA : ∀ r, CA r → CR r → J r → HA r)
 (transR : ∀ r, CA r → CR r → J r → HR r)
 (joint : ∃ r, CA r ∧ CR r ∧ J r) : False := by
 obtain ⟨r, a, b, j⟩ := joint
 exact anti r (transA r a b j) (transR r a b j)

def CA (r : Bool) : Prop := r = false
def CR (r : Bool) : Prop := r = true
def HA (r : Bool) : Prop := CA r
def HR (r : Bool) : Prop := CR r
def permitA : Prop := True
def permitR : Prop := True
def permitJoint : Prop := True
theorem permissionWithBothSeparateGrants :
 permitA ∧ permitR ∧ permitJoint ∧
 (∃ r, HA r) ∧ (∃ r, HR r) ∧
 (∀ r, CA r ∧ CR r → HA r ∧ HR r) ∧
 ¬(∃ r, HA r ∧ HR r) := by
 refine ⟨True.intro, True.intro, True.intro, ⟨false, rfl⟩, ⟨true, rfl⟩, ?_, ?_⟩
 · intro r h
   exact h
 · intro h
   obtain ⟨r,a,b⟩ := h
   have ha : r = false := a
   have hb : r = true := b
   exact Bool.noConfusion (ha.symm.trans hb)
#print axioms completeJointImpossible
#print axioms permissionWithBothSeparateGrants
end Q5M10ActualPermission
namespace Q5M10ConstructiveScope
universe u
-- An extensional joint witness or decisive refuter of impossibility is inconsistent with the established operation.
theorem noNonImpossible {X : Prop} (rho : X → False) (sigma : (X → False) → False) : False := sigma rho
theorem noExhibitedJoint {X : Prop} (rho : X → False) (x : X) : False := rho x
#print axioms noNonImpossible
#print axioms noExhibitedJoint
end Q5M10ConstructiveScope

namespace Q5M10StrictComparison
universe u v
-- The source's strict ranking means reaches the opposing rank and the opposite does not reach it.
-- No transitivity or totality hypothesis is silently added.
theorem noJointFromStrictRel {R : Type u} {V : Type v} (a b : R → V) (GE : V → V → Prop) (HA HR : R → Prop)
 (hA : ∀ r, HA r → GE (a r) (b r) ∧ ¬ GE (b r) (a r))
 (hR : ∀ r, HR r → GE (b r) (a r) ∧ ¬ GE (a r) (b r)) :
 ∀ r, ¬ (HA r ∧ HR r) := by
 intro r both
 exact (hA r both.1).2 ((hR r both.2).1)
#print axioms noJointFromStrictRel
end Q5M10StrictComparison
