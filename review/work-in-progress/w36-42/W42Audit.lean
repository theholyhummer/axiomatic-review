-- W42 local functional reconstruction; no ontological plurality or causal novelty implied.
theorem genuine_extraction_requires_truth (E T : Prop) (h : E → T) :
  ¬ (E ∧ ¬T) := fun p => p.2 (h p.1)
theorem extraction_roles (E M A C : Prop) (m : E → M) (a : E → A) (c : E → C) :
  E → M ∧ A ∧ C := fun h => ⟨m h, a h, c h⟩
theorem no_missing_role (E M A C : Prop) (h : E → M ∧ A ∧ C) :
  E → ¬ (¬M ∨ ¬A ∨ ¬C) := by
  intro he n
  have a := h he
  cases n with
  | inl n => exact n a.1
  | inr n => cases n with
    | inl n => exact n a.2.1
    | inr n => exact n a.2.2
-- Source Q11.30: holding one form with one actual true and one false application is possible.
inductive Case where | first | second
def pred : Case → Bool | .first => true | .second => false
def applyRule (_ : Case) : Bool := true
theorem local_truth_not_universal :
  pred .first = true ∧ pred .second = false := ⟨rfl,rfl⟩
theorem occurrence_not_correctness :
  applyRule .first = true ∧ applyRule .second = true ∧ pred .first ≠ pred .second := by
  refine ⟨rfl,rfl,?_⟩
  intro h
  cases h
-- Two roles may be distinct in the same carrier.
inductive Role where | disclose | acquire | assess
def carrier (_ : Role) : Nat := 0
theorem distinct_roles_same_carrier :
  carrier .disclose = carrier .acquire ∧ Role.disclose ≠ Role.acquire := by
  refine ⟨rfl,?_⟩
  intro h
  cases h
theorem truth_and_concept_distinct (T A : Prop) (external : T → A) :
  T → A := external
theorem relation_asymmetry (G : Prop → Prop → Prop)
 (asym : ∀ a b, G a b → ¬ G b a) (a b : Prop) (p : G a b) : ¬ G b a :=
  asym a b p
theorem same_rank_cycle_impossible (A B : Prop)
 (cycleForbidden : ¬ (A ∧ B)) : A → ¬ B := fun a b => cycleForbidden ⟨a,b⟩
-- Mere role separation is not all-cycle denial. These are different indexed edges.
inductive Node where | aptitude | use | report
def ground : Node → Node → Prop
 | .aptitude, .use => True
 | .use, .report => True
 | _, _ => False
theorem different_roles_no_reversal :
  ground .aptitude .use ∧ ground .use .report ∧ ¬ ground .use .aptitude := by
  exact ⟨True.intro,True.intro,fun h => h⟩
theorem success_same_goal_counterexample :
  (applyRule .first = applyRule .second) ∧ pred .first ≠ pred .second := by
  refine ⟨rfl,?_⟩
  intro h
  cases h
theorem truthful_requires_criterion (T C : Prop) (h : T → C) :
  ¬ C → ¬ T := fun n t => n (h t)
theorem use_habit_success_partition (U H S A : Prop)
 (h : U ∨ H ∨ S) (u : U → A) (v : H → A) (w : S → A) : A :=
  h.elim u (fun q => q.elim v w)
-- Finite rival rule witness, signal objection هـ.
inductive Item where | seenA | seenB | untested
def rule1 : Item → Bool | .seenA => true | .seenB => true | .untested => false
def rule2 : Item → Bool | .seenA => true | .seenB => true | .untested => true
theorem shared_success_does_not_identify_rule :
  (rule1 .seenA = rule2 .seenA ∧ rule1 .seenB = rule2 .seenB) ∧
  rule1 .untested ≠ rule2 .untested := by
  refine ⟨⟨rfl,rfl⟩,?_⟩
  intro h
  cases h
#print axioms genuine_extraction_requires_truth
#print axioms extraction_roles
#print axioms no_missing_role
#print axioms local_truth_not_universal
#print axioms occurrence_not_correctness
#print axioms distinct_roles_same_carrier
#print axioms truth_and_concept_distinct
#print axioms relation_asymmetry
#print axioms same_rank_cycle_impossible
#print axioms different_roles_no_reversal
#print axioms success_same_goal_counterexample
#print axioms truthful_requires_criterion
#print axioms use_habit_success_partition
#print axioms shared_success_does_not_identify_rule
