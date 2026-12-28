namespace W20LocalRelations
theorem removeSpec (special determinate : Prop)
    (defSpecial : special → determinate) (noDet : ¬ determinate) : ¬ special :=
  fun h => noDet (defSpecial h)
theorem removeAct (act actuality : Prop)
    (defAct : act → actuality) (noAct : ¬ actuality) : ¬ act :=
  fun h => noAct (defAct h)
theorem classicalBinaryExhaust (v : Bool) : v = true ∨ v = false := by
  cases v
  · exact Or.inr rfl
  · exact Or.inl rfl
theorem relationRequiresSomeStanding (related standing : Prop)
    (def7 : related → standing) (h : related) : standing :=
  def7 h
theorem productiveRequiresLack (productive achieved : Prop)
    (def8 : productive → ¬ achieved) (h : productive) : ¬ achieved :=
  def8 h
theorem localRespectsJointlyPossible :
    ∃ related standing productive achieved : Prop,
      (related → standing) ∧ (productive → ¬ achieved) ∧
      related ∧ productive ∧ standing ∧ ¬ achieved := by
  exact ⟨True,True,True,False,(fun h => h),(fun _ f => f),
    True.intro,True.intro,True.intro,(fun f => f)⟩
end W20LocalRelations
#print axioms W20LocalRelations.removeSpec
#print axioms W20LocalRelations.removeAct
#print axioms W20LocalRelations.classicalBinaryExhaust
#print axioms W20LocalRelations.relationRequiresSomeStanding
#print axioms W20LocalRelations.productiveRequiresLack
#print axioms W20LocalRelations.localRespectsJointlyPossible

/- actual Lean4.19 --stdin --trust=0 result:
'W20LocalRelations.removeSpec' does not depend on any axioms
'W20LocalRelations.removeAct' does not depend on any axioms
'W20LocalRelations.classicalBinaryExhaust' does not depend on any axioms
'W20LocalRelations.relationRequiresSomeStanding' does not depend on any axioms
'W20LocalRelations.productiveRequiresLack' does not depend on any axioms
'W20LocalRelations.localRespectsJointlyPossible' does not depend on any axioms
-/
