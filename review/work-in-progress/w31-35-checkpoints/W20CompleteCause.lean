namespace W20CompleteCause
/-- Exact local bridge in author t4/t10: completeness of the giving relation,
not merely readiness or the conjunction of psychological antecedents. -/
theorem completeGivingNeverEmpty
    (complete actualGiving actualEffect : Prop)
    (t4 : complete → actualGiving) (t10 : actualGiving → actualEffect) :
    complete → actualEffect := fun h => t10 (t4 h)
/-- Rank precedence of a necessary condition in the stipulated relation of
dependence. This is the prior Q30/5 result, used as a premise here. -/
theorem dependenceRank
    (effecthood dependency rankAfter : Prop)
    (t3t5 : effecthood → dependency) (q30_5 : dependency → rankAfter) :
    effecthood → rankAfter := fun h => q30_5 (t3t5 h)
theorem readinessNotCompleteGiving :
    ∃ ready complete giving effect : Prop,
      ready ∧ ¬ complete ∧ ¬ effect ∧
      (complete → giving) ∧ (giving → effect) := by
  exact ⟨True,False,False,False,True.intro,(fun h => h),
    (fun h => h),(fun h => h),(fun h => h)⟩
theorem noLagAndDependenceNotContrary :
    ∃ complete giving effect dependence after : Prop,
      complete ∧ dependence ∧
      (complete → giving) ∧ (giving → effect) ∧ (dependence → after) ∧ effect ∧ after := by
  exact ⟨True,True,True,True,True,True.intro,True.intro,
    (fun h => h),(fun h => h),(fun h => h),True.intro,True.intro⟩
end W20CompleteCause
#print axioms W20CompleteCause.completeGivingNeverEmpty
#print axioms W20CompleteCause.dependenceRank
#print axioms W20CompleteCause.readinessNotCompleteGiving
#print axioms W20CompleteCause.noLagAndDependenceNotContrary

/- actual Lean4.19 --stdin --trust=0:
'W20CompleteCause.completeGivingNeverEmpty' does not depend on any axioms
'W20CompleteCause.dependenceRank' does not depend on any axioms
'W20CompleteCause.readinessNotCompleteGiving' does not depend on any axioms
'W20CompleteCause.noLagAndDependenceNotContrary' does not depend on any axioms
-/
