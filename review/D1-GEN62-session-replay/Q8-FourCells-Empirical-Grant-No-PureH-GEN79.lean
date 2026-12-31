import Lean
namespace Q8FourCellsWithEmpiricalGrant
inductive Slot where
  | independent | writing | q1emp | q1prior | sA | sB | k | grant
  deriving DecidableEq

-- The same empirical testimony is actually warranted in both regimes.
-- Formal closed derivations are true/certified independently of whether
-- their normative rule warrants are established in the given regime.
structure Regime where
  pureWarrant : Bool

def right (z : Regime) : Slot → Prop
 | .independent => True
 | .writing => True
 | .q1emp => True
 | .q1prior => z.pureWarrant = true
 | .sA => z.pureWarrant = true
 | .sB => z.pureWarrant = true
 | .k => z.pureWarrant = true
 | .grant => z.pureWarrant = true

-- S and K are structurally true in both regimes; r asserts the actual
-- grant (not merely its formal layout), hence depends on normative rights.
def contentTrue (z : Regime) : Slot → Prop
 | .grant => right z .sA ∧ right z .sB
 | _ => True

def cert (_z : Regime) : Slot → Prop
 | .grant => False -- actual grant is not a certificate of pure logical form
 | _ => True
def active : Regime := ⟨true⟩
def suspended : Regime := ⟨false⟩
theorem certSame (p : Slot) : cert active p ↔ cert suspended p := by
 cases p <;> exact Iff.rfl
theorem factivity (z : Regime) (p : Slot) : right z p → contentTrue z p := by
 cases p <;> intro h <;> try exact True.intro
 exact ⟨h,h⟩
-- Selected actual transfer theorems, granted-input right only.
theorem empiricalTransfer (z : Regime) : right z .writing → right z .q1emp :=
 fun _ => True.intro
theorem conjunctionTransfer (z : Regime) : right z .sA → right z .sB → right z .k :=
 fun h _ => h
theorem grantExactlyJoint (z : Regime) :
 right z .grant ↔ right z .sA ∧ right z .sB :=
 ⟨fun h => ⟨h,h⟩,fun h => h.1⟩
-- A direct root is a distinct actual normative source, not mere cert.
inductive Root (z : Regime) : Slot → Slot → Prop where
 | independent : Root z .independent .independent
 | writing : Root z .writing .writing
 | q1emp : Root z .writing .q1emp
 | pureQ : right z .q1prior → Root z .q1prior .q1prior
 | pureA : right z .sA → Root z .sA .sA
 | pureB : right z .sB → Root z .sB .sB
 | kFromA : right z .sA → right z .sB → Root z .sA .k
 | grantFromA : right z .sA → right z .sB → Root z .sA .grant
theorem actualRootForEveryRight (z : Regime) (p : Slot) :
 right z p → ∃ q, right z q ∧ Root z q p := by
 intro h
 cases p
 · exact ⟨.independent,h,Root.independent⟩
 · exact ⟨.writing,h,Root.writing⟩
 · exact ⟨.writing,True.intro,Root.q1emp⟩
 · exact ⟨.q1prior,h,Root.pureQ h⟩
 · exact ⟨.sA,h,Root.pureA h⟩
 · exact ⟨.sB,h,Root.pureB h⟩
 · exact ⟨.sA,h,Root.kFromA h h⟩
 · exact ⟨.sA,h,Root.grantFromA h h⟩
theorem actualEmpiricalGrantWithMissingPureH :
 right active .writing ∧ right suspended .writing ∧
 right active .q1emp ∧ right suspended .q1emp ∧
 cert active .sA ∧ cert suspended .sA ∧
 right active .sA ∧ ¬ right suspended .sA ∧
 right active .q1prior ∧ ¬ right suspended .q1prior ∧
 contentTrue active .grant ∧ ¬ contentTrue suspended .grant := by
 refine ⟨True.intro,True.intro,True.intro,True.intro,
   True.intro,True.intro,rfl,?_,rfl,?_,⟨rfl,rfl⟩,?_⟩
 · exact Bool.noConfusion
 · exact Bool.noConfusion
 · intro h
   exact Bool.noConfusion h.1

#print axioms certSame
#print axioms factivity
#print axioms empiricalTransfer
#print axioms conjunctionTransfer
#print axioms grantExactlyJoint
#print axioms actualRootForEveryRight
#print axioms actualEmpiricalGrantWithMissingPureH
end Q8FourCellsWithEmpiricalGrant
