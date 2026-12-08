import Lean

set_option warningAsError true

namespace WaslFasl.EthicsNormativeBridgeAudit

/-- Local projection of M8 and M9 onto the seven candidate grounds.
    The last field preserves the explicit qualification in M9:
    composition cannot supply obligation WITHOUT an independent normative bridge.
    This is not a formalization of all twelve chapter postulates. -/
structure Grounds where
  objective : Prop
  fact : Prop
  naturalEnd : Prop
  pureReason : Prop
  authority : Prop
  otherInterest : Prop
  selfInterest : Prop
  composite : Prop
  independentBridge : Prop
  exhaustive : objective →
    fact ∨ naturalEnd ∨ pureReason ∨ authority ∨
    otherInterest ∨ selfInterest ∨ composite
  noFact : ¬ fact
  noNaturalEnd : ¬ naturalEnd
  noPureReason : ¬ pureReason
  noAuthority : ¬ authority
  noOtherInterest : ¬ otherInterest
  noSelfInterest : ¬ selfInterest
  compositeNeedsBridge : composite → independentBridge

theorem no_simple_ground (g : Grounds) :
    ¬ (g.fact ∨ g.naturalEnd ∨ g.pureReason ∨ g.authority ∨
       g.otherInterest ∨ g.selfInterest) := by
  intro h
  rcases h with h | h | h | h | h | h
  · exact g.noFact h
  · exact g.noNaturalEnd h
  · exact g.noPureReason h
  · exact g.noAuthority h
  · exact g.noOtherInterest h
  · exact g.noSelfInterest h

/-- W72: the residual branch is the independent bridge itself. -/
theorem objective_requires_independent_bridge (g : Grounds) :
    g.objective → g.independentBridge := by
  intro h
  rcases g.exhaustive h with h | h | h | h | h | h | h
  · exact False.elim (g.noFact h)
  · exact False.elim (g.noNaturalEnd h)
  · exact False.elim (g.noPureReason h)
  · exact False.elim (g.noAuthority h)
  · exact False.elim (g.noOtherInterest h)
  · exact False.elim (g.noSelfInterest h)
  · exact g.compositeNeedsBridge h

theorem no_objective_without_bridge (g : Grounds)
    (noBridge : ¬ g.independentBridge) : ¬ g.objective :=
  fun h => noBridge (objective_requires_independent_bridge g h)

/-- A concrete model of the local M8/M9 projection. All simple grounds
    fail independently; the composite has the qualified bridge. -/
def bridgedModel : Grounds where
  objective := True
  fact := False
  naturalEnd := False
  pureReason := False
  authority := False
  otherInterest := False
  selfInterest := False
  composite := True
  independentBridge := True
  exhaustive := fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr True.intro)))))
  noFact := fun h => h
  noNaturalEnd := fun h => h
  noPureReason := fun h => h
  noAuthority := fun h => h
  noOtherInterest := fun h => h
  noSelfInterest := fun h => h
  compositeNeedsBridge := fun h => h

/-- The old compositeRequiresPart does not follow from the local projection. -/
theorem old_composite_elimination_not_forced :
    ¬ (∀ g : Grounds, g.composite →
      g.fact ∨ g.naturalEnd ∨ g.pureReason ∨ g.authority ∨
      g.otherInterest ∨ g.selfInterest) := by
  intro h
  exact no_simple_ground bridgedModel (h bridgedModel True.intro)

/-- The model separates the conditional result from unconditional W72. -/
theorem unconditional_elimination_not_forced :
    ¬ (∀ g : Grounds, ¬ g.objective) :=
  fun h => h bridgedModel True.intro

/-- The W77 dependency survives only on the qualified branch. -/
theorem no_egoism_duty_without_bridge (g : Grounds) (duty : Prop)
    (dutyImpliesObjective : duty → g.objective)
    (noBridge : ¬ g.independentBridge) : ¬ duty :=
  fun h => no_objective_without_bridge g noBridge (dutyImpliesObjective h)

#print axioms no_simple_ground
#print axioms objective_requires_independent_bridge
#print axioms no_objective_without_bridge
#print axioms bridgedModel
#print axioms old_composite_elimination_not_forced
#print axioms unconditional_elimination_not_forced
#print axioms no_egoism_duty_without_bridge

end WaslFasl.EthicsNormativeBridgeAudit
