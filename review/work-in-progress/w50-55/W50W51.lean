-- A finite abstract presentation of the materials in W46 steps 22–26.
structure World where
  report : Bool
  input : Bool
def policy (b : Bool) : Bool := b
def material (w : World) : Bool × Bool :=
  (w.input, policy w.input)
def actualSuccess (w : World) : Prop := policy w.input = w.input
def Left : World := ⟨true, true⟩
def Right : World := ⟨false, true⟩
def warrants (m : Bool × Bool) (p : World → Prop) : Prop :=
  ∀ w, material w = m → p w
theorem same_material_different_report :
    material Left = material Right ∧ Left.report ≠ Right.report := by
  exact ⟨rfl, fun h => Bool.noConfusion h⟩
theorem success_in_both : actualSuccess Left ∧ actualSuccess Right := by
  exact ⟨rfl,rfl⟩
theorem no_warrant_from_material :
    ¬ warrants (material Left) (fun w => w.report = true) := by
  intro h
  have hh : Right.report = true := h Right rfl
  exact Bool.noConfusion hh
theorem no_warrant_for_opposite :
    ¬ warrants (material Left) (fun w => w.report = false) := by
  intro h
  have hh : Left.report = false := h Left rfl
  exact Bool.noConfusion hh
def trace (inputs : List Bool) (_w : World) : List Bool :=
  inputs.map policy
theorem trace_invariant (inputs : List Bool) :
    trace inputs Left = trace inputs Right := rfl
theorem repeat_success_not_warrant (inputs : List Bool) :
    ¬ (∀ w, trace inputs w = trace inputs Left → w.report = true) := by
  intro h
  exact Bool.noConfusion (h Right rfl)
#print axioms same_material_different_report
#print axioms success_in_both
#print axioms no_warrant_from_material
#print axioms no_warrant_for_opposite
#print axioms trace_invariant
#print axioms repeat_success_not_warrant
