import Lean
namespace W16Audit
inductive World where
| observed | absent
deriving DecidableEq

def present : World → Prop
| .observed => True
| .absent => False

def contingent (existsAt : World → Prop) : Prop :=
 (∃ w, existsAt w) ∧ (∃ w, ¬ existsAt w)

def externalGives (_ : World) : Prop := False

theorem logicalModel :
    present .observed ∧ contingent present ∧ ¬ externalGives .observed := by
  refine ⟨True.intro, ⟨⟨.observed, True.intro⟩, ⟨.absent, ?_⟩⟩, ?_⟩
  · intro h; exact h
  · intro h; exact h

theorem causalPremiseNecessaryForThisDerivation :
    ¬ (∀ (E C : World → Prop), present .observed →
      contingent E → E .observed → C .observed) := by
  intro h
  have contra := h present externalGives True.intro logicalModel.2.1 logicalModel.1
  exact logicalModel.2.2 contra

theorem avicennaExhaustion {Exists Necessity External SelfGiven : Prop}
    (existing : Exists) (notNec : ¬ Necessity)
    (selfRequiresNec : SelfGiven → Necessity)
    (exhaust : Exists → External ∨ SelfGiven) : External := by
  rcases exhaust existing with ex | self
  · exact ex
  · exact False.elim (notNec (selfRequiresNec self))

inductive Node where
| agent | effect | bond
deriving DecidableEq

def source : Node → Node → Prop
| .agent, .effect => True
| _, _ => False

def hasIndependentExistence : Node → Prop
| .agent => True
| _ => False

def describesSource : Node → Node → Node → Prop
| .bond,.agent,.effect => True
| _,_,_ => False

theorem structuredModel :
    source .agent .effect ∧
    ¬ hasIndependentExistence .effect ∧
    describesSource .bond .agent .effect ∧
    Node.effect ≠ Node.bond := by
  refine ⟨True.intro, ?_, True.intro, ?_⟩
  · intro h; exact h
  · intro h; cases h

theorem sadraAdditionalBridge {E R : Node} {Independent : Prop}
    (notIndependent : ¬ Independent)
    (distinctionImpliesIndependent : E ≠ R → Independent) : E = R := by
  by_cases h : E = R
  · exact h
  · exact False.elim (notIndependent (distinctionImpliesIndependent h))

end W16Audit
#print axioms W16Audit.logicalModel
#print axioms W16Audit.causalPremiseNecessaryForThisDerivation
#print axioms W16Audit.avicennaExhaustion
#print axioms W16Audit.structuredModel
#print axioms W16Audit.sadraAdditionalBridge
