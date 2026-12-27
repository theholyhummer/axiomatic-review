namespace W1718
-- A finite witness preserves the implication from collective to member
-- explanations without requiring the converse or any actual-world thesis.
inductive Fact where | a | b deriving DecidableEq
inductive Exp where | c | d deriving DecidableEq
def individual : Exp → Fact → Prop
 | .c, .a => True
 | .d, .b => True
 | _, _ => False
def collective (_ : Exp) : Prop := False
theorem distribution_preserved : ∀ e, collective e → ∀ f, individual e f := by
 intro e h; exact False.elim h
theorem each_individual : ∀ f, ∃ e, individual e f := by
 intro f; cases f
 · exact ⟨Exp.c,True.intro⟩
 · exact ⟨Exp.d,True.intro⟩
theorem no_collective : ¬ ∃ e, collective e := by
 intro ⟨e,h⟩; exact h
-- Two two-coordinate indices encode report truth and an irrelevant changed fact.
def near (_ : Bool × Bool) : Prop := True
def belief (x : Bool × Bool) : Prop := x.1 = true
def trueReport (x : Bool × Bool) : Prop := x.1 = true
def explained (x : Bool × Bool) : Prop := x.2 = true
theorem safety_preserved : ∀ p, near p → belief p → trueReport p := fun _ _ h => h
theorem unexplained_in_near : ∃ p, near p ∧ belief p ∧ ¬ explained p := by
 exact ⟨(true,false),True.intro,rfl,fun h => Bool.noConfusion h⟩
-- Maximal candidates in a restricted admissibility partial order, not the claim
-- that actual philosophical epistemic criteria instantiate this finite model.
inductive K where | x | y deriving DecidableEq
def stronger : K → K → Prop | _, _ => False
theorem two_maximal_incomparable : 
  (∀ a, ¬ ∃ b, stronger b a) ∧ K.x ≠ K.y := by
  exact ⟨fun _ ⟨_,h⟩ => h,by decide⟩
-- Two finite causal chains with distinct immediate sources; this does not
-- deny one independent cosmological origin.
inductive Act where | u | v deriving DecidableEq
inductive Source where | f | g deriving DecidableEq
def gives : Source → Act → Prop | .f,.u => True | .g,.v => True | _,_ => False
def actual (_ : Source) : Prop := True
theorem each_has_actual_source : ∀ a, ∃ s, actual s ∧ gives s a := by
 intro a; cases a
 · exact ⟨Source.f,True.intro,True.intro⟩
 · exact ⟨Source.g,True.intro,True.intro⟩
theorem not_one_source_for_both : ¬ ∃ s, ∀ a, gives s a := by
 intro ⟨s,h⟩; cases s
 · exact h Act.v
 · exact h Act.u
def root (_ : Source) : Bool := true
theorem common_root_distinct_local : 
  root Source.f = root Source.g ∧ Source.f ≠ Source.g := ⟨rfl,by decide⟩
-- Absence of one obstruction is compatible with absence of positive readiness.
theorem no_obstruction_not_sufficient :
  ¬ (∀ (obstacle ready : Bool), obstacle = false → ready = true) :=
  fun h => Bool.noConfusion (h false false rfl)
-- If the concept of all obstructions is defined to include the absence of
-- readiness, its negation gives readiness directly, not by empirical causation.
theorem all_obstructions_include_absence (ready obstruction : Prop)
  (incl : ¬ ready → obstruction) (no : ¬ obstruction) : ¬ ¬ ready :=
  fun n => no (incl n)
#print axioms distribution_preserved
#print axioms each_individual
#print axioms no_collective
#print axioms safety_preserved
#print axioms unexplained_in_near
#print axioms two_maximal_incomparable
#print axioms each_has_actual_source
#print axioms not_one_source_for_both
#print axioms common_root_distinct_local
#print axioms no_obstruction_not_sufficient
#print axioms all_obstructions_include_absence
end W1718
