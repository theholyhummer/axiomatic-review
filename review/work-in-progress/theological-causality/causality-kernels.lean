set_option autoImplicit false
theorem pure_self_cycle : ∃ p : Prop, (p → p) ∧ ¬p := by
 exact ⟨False, (fun h => h), (fun h => h)⟩
theorem pure_two_cycle : ∃ p q : Prop, (p → q) ∧ (q → p) ∧ ¬p ∧ ¬q := by
 exact ⟨False,False,fun h => h,fun h => h,fun h => h,fun h => h⟩
theorem independent_root_transfer (p q : Prop) (hp : p) (f : p → q) : q := f hp
theorem false_report_despite_origin (origin truth : Prop) (h : origin ∧ ¬truth) :
  ¬(origin → truth) := by
 intro k
 exact h.2 (k h.1)
theorem actual_concept_no_causal_inference :
 ∃ (actual possible otherGiver : Prop), actual ∧ possible ∧ ¬otherGiver := by
 exact ⟨True,True,False,True.intro,True.intro,fun h => h⟩
theorem conditional_given_entails (P Q : Prop) (h : P → Q) (p : P) : Q := h p
theorem no_self_prior (α : Type) (prior : α → α → Prop)
  (irrefl : ∀ a, ¬prior a a) (a : α) : ¬prior a a := irrefl a
inductive CauseNode where | rootA | rootB | effectA | effectB
def gives : CauseNode → CauseNode → Prop
 | .rootA, .effectA => True
 | .rootB, .effectB => True
 | _, _ => False
theorem each_effect_has_a_cause :
 (∃ a, gives a .effectA) ∧ (∃ b, gives b .effectB) :=
 ⟨⟨.rootA,True.intro⟩,⟨.rootB,True.intro⟩⟩
theorem no_single_cause_for_both :
 ¬(∃ c, gives c .effectA ∧ gives c .effectB) := by
 intro h
 rcases h with ⟨c,cp⟩
 cases c
 · exact cp.2
 · exact cp.1
 · exact cp.1
 · exact cp.1
theorem two_roots :
 (∀ c, ¬gives c .rootA) ∧ (∀ c, ¬gives c .rootB) := by
 constructor
 · intro c; cases c <;> exact fun h => h
 · intro c; cases c <;> exact fun h => h
inductive Respect where | fieldA | fieldB
def hasPrior : Respect → Prop | .fieldA => False | .fieldB => True
theorem root_in_one_not_in_all : (¬hasPrior .fieldA) ∧ ¬ (∀ s, ¬hasPrior s) := by
 exact ⟨fun h => h,fun h => h .fieldB True.intro⟩
theorem necessary_condition_not_sufficient (effect condition : Prop)
 (h : effect → condition) (w : condition ∧ ¬effect) : ¬(condition → effect) := by
 intro k
 exact w.2 (k w.1)
inductive Person where | first | second
inductive Moment where | one | two
def existsAt : Person → Moment → Prop
 | .first,.one => True
 | .second,.two => True
 | _,_ => False
theorem each_absent_somewhere : ∀ x, ∃ t, ¬existsAt x t := by
 intro x; cases x
 · exact ⟨.two,fun h => h⟩
 · exact ⟨.one,fun h => h⟩
theorem no_collective_absence : ¬(∃ t, ∀ x, ¬existsAt x t) := by
 intro H; rcases H with ⟨t,h⟩; cases t
 · exact h .first True.intro
 · exact h .second True.intro
theorem independent_truth_warrant (p causeKnown : Prop) (hp : p) (hc : ¬causeKnown) :
 ¬(p → causeKnown) := by
 intro h; exact hc (h hp)
#print axioms pure_self_cycle
#print axioms pure_two_cycle
#print axioms independent_root_transfer
#print axioms false_report_despite_origin
#print axioms actual_concept_no_causal_inference
#print axioms conditional_given_entails
#print axioms no_self_prior
#print axioms each_effect_has_a_cause
#print axioms no_single_cause_for_both
#print axioms two_roots
#print axioms root_in_one_not_in_all
#print axioms necessary_condition_not_sufficient
#print axioms each_absent_somewhere
#print axioms no_collective_absence
#print axioms independent_truth_warrant
