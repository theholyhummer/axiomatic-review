namespace W11Avicenna
def carrier (_ : Bool) : Prop := True
def shared : Prop := carrier false ∧ carrier true
theorem shared_not_identity : shared ∧ false ≠ true := by
  constructor
  · exact ⟨True.intro, True.intro⟩
  · decide
theorem not_infer_identity : ¬ (∀ (x y : Bool), carrier x → carrier y → x = y) := by
  intro h
  have he : false = true := h false true True.intro True.intro
  cases he
def eligible : Bool → Prop := fun x => x = true
def lacks (_ : Bool) : Prop := True
theorem same_lack_different_capacity : lacks false ∧ lacks true ∧ ¬ eligible false ∧ eligible true := by
  unfold lacks eligible
  decide
theorem lack_not_sufficient : ¬ (∀ x, lacks x → eligible x) := by
  intro h
  have he : false = true := h false True.intro
  cases he
def occurs (condition : Bool) : Prop := condition = true
theorem conditional_prevention_not_intrinsic : ¬ occurs false ∧ occurs true := by
  unfold occurs
  decide
#print axioms shared_not_identity
#print axioms not_infer_identity
#print axioms same_lack_different_capacity
#print axioms lack_not_sufficient
#print axioms conditional_prevention_not_intrinsic
end W11Avicenna