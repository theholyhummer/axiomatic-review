import Init
namespace ContradictionZeroLocal
def Prior (a b : Nat) : Prop := a < b
theorem no_mutual_prior (a b : Nat) : Prior a b → Prior b a → False :=
  fun h k => Nat.lt_irrefl a (Nat.lt_trans h k)
structure FunctionalRank where
  rankSpecify : Nat
  rankActualize : Nat
  specify : Prop
  actualize : Prop
def witness : FunctionalRank := ⟨0,0,True,True⟩
theorem witness_both :
  witness.specify ∧ witness.actualize ∧
  ¬ Prior witness.rankSpecify witness.rankActualize ∧
  ¬ Prior witness.rankActualize witness.rankSpecify :=
  ⟨True.intro,True.intro,Nat.lt_irrefl 0,Nat.lt_irrefl 0⟩
theorem not_entailed_both_functions :
  ¬ (∀ f : FunctionalRank, f.specify → f.actualize →
       Prior f.rankSpecify f.rankActualize) :=
  fun h => witness_both.2.2.1 (h witness True.intro True.intro)
theorem not_entailed_both_functions_reverse :
  ¬ (∀ f : FunctionalRank, f.specify → f.actualize →
       Prior f.rankActualize f.rankSpecify) :=
  fun h => witness_both.2.2.2 (h witness True.intro True.intro)
#print axioms no_mutual_prior
#print axioms witness_both
#print axioms not_entailed_both_functions
#print axioms not_entailed_both_functions_reverse
end ContradictionZeroLocal
