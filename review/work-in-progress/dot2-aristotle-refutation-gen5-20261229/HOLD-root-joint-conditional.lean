import Init
/- Root independent diagnostic of concurrent satisfiability, not a historical claim
   or an authorization to assign an unknown ethical value. All practical acts
   and their ends are structurally distinguished; a civic activity within a
   complete life may coexist with the principal theoretical activity. -/
namespace RootCivicJoint
inductive Person | governor | citizen deriving DecidableEq, Repr
inductive Phase | mature | elder deriving DecidableEq, Repr
inductive Activity | deliberate | educate | citizenOwnChoice | contemplate
  deriving DecidableEq, Repr
structure Event where
  agent : Person
  phase : Phase
  activity : Activity
  deriving DecidableEq, Repr
-- Complete stipulated admissible practical course: both phases have actual
-- rational civic work, and independent moral choices in the persons affected.
def events : List Event :=
  [⟨.governor,.mature,.deliberate⟩, ⟨.governor,.mature,.educate⟩,
   ⟨.citizen,.mature,.citizenOwnChoice⟩, ⟨.governor,.mature,.contemplate⟩,
   ⟨.governor,.elder,.deliberate⟩, ⟨.governor,.elder,.educate⟩,
   ⟨.citizen,.elder,.citizenOwnChoice⟩, ⟨.governor,.elder,.contemplate⟩]
def actual (e : Event) : Prop := e ∈ events
-- This construction includes theory; it is not an example that silently
-- removes a necessary condition of a full Aristotelian life.
def theoryAt (p : Phase) : Prop := actual ⟨.governor,p,.contemplate⟩
def civicAt (p : Phase) : Prop := actual ⟨.governor,p,.deliberate⟩ ∧ actual ⟨.governor,p,.educate⟩
def citizenGoodAt (p : Phase) : Prop := actual ⟨.citizen,p,.citizenOwnChoice⟩
def civicActivity (e : Event) : Prop := actual e ∧ e.agent = .governor ∧ e.activity ≠ .contemplate
def civicGoal (e : Event) : Prop := actual e ∧ e.agent = .citizen ∧ e.activity = .citizenOwnChoice
structure StableEthicalConditions where
  rightDesire : Phase → Prop
  truthfulPracticalJudgment : Phase → Prop
  virtuousChoiceForOwnSake : Phase → Prop
  externalAids : Phase → Prop
  goalOfLifeActivityIsCivic : Prop
-- These explicit moral conditions are semantic premises requiring separate
-- admissibility evidence from the school; formal satisfiability alone cannot
-- prove them. The conclusion is conditional on their simultaneous realization.
def joint (m : StableEthicalConditions) : Prop :=
  (∀ p, m.rightDesire p ∧ m.truthfulPracticalJudgment p ∧
    m.virtuousChoiceForOwnSake p ∧ m.externalAids p ∧ civicAt p ∧
    citizenGoodAt p ∧ theoryAt p) ∧ m.goalOfLifeActivityIsCivic

theorem civil_and_theory_cooccur : ∀ p, civicAt p ∧ citizenGoodAt p ∧ theoryAt p := by
  intro p; cases p
  · exact ⟨⟨List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩
  · exact ⟨⟨List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩

theorem civic_goal_distinct_from_own_activity : ∃ e, civicGoal e ∧ ¬ civicActivity e := by
  refine ⟨⟨.citizen,.mature,.citizenOwnChoice⟩, ?_, ?_⟩
  · exact ⟨List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl, rfl⟩
  · intro h; cases h.2.1

def absoluteFinal (otherGoal : Event → Prop) : Prop := otherGoal = civicActivity

theorem no_absolute_finality_of_civic_activity : ¬ absoluteFinal civicGoal := by
  intro h
  obtain ⟨e, hg, hn⟩ := civic_goal_distinct_from_own_activity
  exact hn (h ▸ hg)

theorem explicit_conditional_joint (m : StableEthicalConditions)
  (h : (∀ p, m.rightDesire p ∧ m.truthfulPracticalJudgment p ∧
    m.virtuousChoiceForOwnSake p ∧ m.externalAids p) ∧ m.goalOfLifeActivityIsCivic) :
  joint m ∧ ¬ absoluteFinal civicGoal := by
  refine ⟨⟨?_,h.2⟩,no_absolute_finality_of_civic_activity⟩
  intro p
  obtain ⟨a,b,c,d⟩ := h.1 p
  obtain ⟨e,f,g⟩ := civil_and_theory_cooccur p
  exact ⟨a,b,c,d,e,f,g⟩
#print axioms civil_and_theory_cooccur
#print axioms civic_goal_distinct_from_own_activity
#print axioms no_absolute_finality_of_civic_activity
#print axioms explicit_conditional_joint
end RootCivicJoint
