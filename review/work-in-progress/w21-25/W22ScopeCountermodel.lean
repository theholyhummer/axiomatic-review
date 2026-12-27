import Init
namespace W22
inductive World where | w₁ | w₂
inductive Object where | a | b deriving DecidableEq
def actual : World → Object → Prop
  | _, .a => True
  | .w₁, .b => True
  | .w₂, .b => False
-- Strong constitutive dependence may connect a contingent existent to an origin.
def depends : Object → Object → Prop
  | .b, .a => True
  | _, _ => False
def necessary (x : Object) : Prop := ∀ w : World, actual w x
def independent (x : Object) : Prop := ∀ y : Object, ¬ depends x y
def selfNecessary (x : Object) : Prop := necessary x ∧ independent x
def judged : World → Prop
  | .w₁ => True
  | .w₂ => False
theorem no_self_dependency (x : Object) : ¬ depends x x := by
  cases x <;> exact id
theorem asymmetry {x y : Object} (h : depends x y) : ¬ depends y x := by
  cases x <;> cases y
  · exact False.elim h
  · exact False.elim h
  · exact id
  · exact False.elim h
theorem existence_of_origins (x : Object) :
    independent x ∨ ∃ y : Object, depends x y ∧ independent y := by
  cases x
  · left; intro y; cases y <;> exact id
  · right; exact ⟨.a, True.intro, by intro y; cases y <;> exact id⟩
theorem dependence_preserves_actual (w : World) (x y : Object) :
    actual w x → depends x y → actual w y := by
  cases x <;> cases y <;> cases w
  all_goals intro ha hd
  all_goals first | exact True.intro | exact False.elim hd
theorem necessary_independent_a : selfNecessary .a :=
  ⟨by intro w; cases w <;> exact True.intro, by intro y; cases y <;> exact id⟩
theorem b_not_necessary : ¬ necessary .b := by
  intro h
  exact h .w₂
theorem truthmaker_without_judgment : selfNecessary .a ∧ ¬ judged .w₂ :=
  ⟨necessary_independent_a, id⟩
theorem no_universal_negation_from_these_conditions : ¬ (∀ x : Object, ¬ selfNecessary x) :=
  fun h => h .a necessary_independent_a
#print axioms no_self_dependency
#print axioms asymmetry
#print axioms existence_of_origins
#print axioms dependence_preserves_actual
#print axioms necessary_independent_a
#print axioms b_not_necessary
#print axioms truthmaker_without_judgment
#print axioms no_universal_negation_from_these_conditions
end W22
