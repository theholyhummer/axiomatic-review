-- W20 Ibn attributes source/meaning/dependence distinction, diagnostic only.
inductive Attr | knowledge | power | life deriving DecidableEq
inductive Entity | deity | wholeName deriving DecidableEq
def truthGround (_ : Attr) : Unit := ()
theorem distinct_meanings_one_ground :
    Attr.knowledge ≠ Attr.power ∧ truthGround Attr.knowledge = truthGround Attr.power := by
  exact ⟨by decide, rfl⟩
def propertyDependent (_ : Attr) : Prop := True
def deityIndependent : Prop := True
theorem properties_dependent_subject_independent :
    (∀ a, propertyDependent a) ∧ deityIndependent := by
  exact ⟨fun _ => trivial, trivial⟩
def qawam (a b : Entity) : Prop := a = .wholeName ∧ b = .deity
theorem name_subject_direction_distinguished :
    qawam .wholeName .deity ∧ ¬ qawam .deity .wholeName := by
  exact ⟨⟨rfl,rfl⟩,fun h => by cases h.1⟩
theorem same_respect_strict_cycle_impossible {α : Type} (R : α → α → Prop)
    (irrefl : ∀ a, ¬ R a a) (trans : ∀ a b c, R a b → R b c → R a c)
    (x y : α) (xy : R x y) (yx : R y x) : False := irrefl x (trans x y x xy yx)
theorem whole_denying_all_property_dependence_contradiction
    {α : Type} (D : α → Prop) (a : α) (h : D a) (n : ∀ b, ¬ D b) : False := n a h
#print axioms distinct_meanings_one_ground
#print axioms properties_dependent_subject_independent
#print axioms name_subject_direction_distinguished
#print axioms same_respect_strict_cycle_impossible
#print axioms whole_denying_all_property_dependence_contradiction
