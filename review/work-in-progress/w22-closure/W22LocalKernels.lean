import Init
namespace W22Local
inductive World where | first | second deriving DecidableEq
inductive Item where | a | b deriving DecidableEq
def alternates : World → Item → Prop
  | .first,.a => True
  | .second,.b => True
  | _,_ => False
def necessary (act : World → Item → Prop) (x : Item) : Prop := ∀ w, act w x
def independent (dep : Item → Item → Prop) (x : Item) : Prop := ∀ y, ¬ dep x y
def selfNecessary (act : World → Item → Prop) (dep : Item → Item → Prop) (x : Item) := necessary act x ∧ independent dep x
def noDep (_ _ : Item) : Prop := False
-- The finite countervaluation keeps a witness in each world but no common witness.
theorem each_world_actual (w : World) : ∃ x, alternates w x := by
 cases w
 · exact ⟨.a, True.intro⟩
 · exact ⟨.b, True.intro⟩
theorem no_necessary_in_alt (x : Item) : ¬ necessary alternates x := by
 intro h
 cases x
 · exact h .second
 · exact h .first
theorem actuality_not_necessity : ¬ (∀ w x, alternates w x → necessary alternates x) := by
 intro h
 exact no_necessary_in_alt .a (h .first .a True.intro)
-- The concept's defining equivalence holds of every individual in this valuation, with no instance.
def conceptOfSelfNecessary (x : Item) := selfNecessary alternates noDep x
theorem definition_valid_without_instance : (∀ x, conceptOfSelfNecessary x ↔ (necessary alternates x ∧ independent noDep x)) ∧ ¬ (∃ x, conceptOfSelfNecessary x) := by
 constructor
 · intro x; exact Iff.rfl
 · intro h; exact Exists.elim h (fun x hx => no_necessary_in_alt x hx.1)
-- Different modality: an invariant individual exists, a second is contingent.
def fixedActual : World → Item → Prop
  | _,.a => True
  | .first,.b => True
  | .second,.b => False
def constitutive : Item → Item → Prop
  | .b,.a => True
  | _,_ => False
def appearanceNeeds : Item → Item → Prop
  | .a,.b => True
  | .b,.a => True
  | _,_ => False
-- Dependence of appearance is modeled separately from constitutive dependence of the referent.
theorem all_appearance_has_condition (x : Item) : ∃ y, x ≠ y ∧ appearanceNeeds x y := by
 cases x
 · exact ⟨.b, by decide, True.intro⟩
 · exact ⟨.a, by decide, True.intro⟩
theorem necessary_a_with_distinct_appearance_condition : selfNecessary fixedActual constitutive .a ∧ (∃ y, y ≠ .a ∧ appearanceNeeds .a y) := by
 constructor
 · exact ⟨by intro w; cases w <;> exact True.intro, by intro y; cases y <;> exact id⟩
 · exact ⟨.b, by decide, True.intro⟩
theorem appearance_dependency_does_not_entail_object_dependency : ¬ (∀ x y, appearanceNeeds x y → constitutive x y) := by
 intro h; exact h .a .b True.intro
-- Per-valuation swapping is distinct from a world-wise fixed carrier. An anonymous theory can contain an invariant-witness sentence.
def swappedActual : World → Item → Prop
 | _,.b => True
 | .first,.a => True
 | .second,.a => False
theorem two_anonymous_models_each_have_invariant : (∃ x, necessary fixedActual x) ∧ (∃ x, necessary swappedActual x) :=
 ⟨⟨.a, by intro w; cases w <;> exact True.intro⟩, ⟨.b, by intro w; cases w <;> exact True.intro⟩⟩
#print axioms each_world_actual
#print axioms no_necessary_in_alt
#print axioms actuality_not_necessity
#print axioms definition_valid_without_instance
#print axioms all_appearance_has_condition
#print axioms necessary_a_with_distinct_appearance_condition
#print axioms appearance_dependency_does_not_entail_object_dependency
#print axioms two_anonymous_models_each_have_invariant
end W22Local
