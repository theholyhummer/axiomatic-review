namespace W10Audit
-- A rank described by a mere actual marker does not determine the capacity.
inductive Subject where | s | t
def degree : Subject → Nat := fun _ => 0
def possibleAct : Subject → Prop
 | .s => True
 | .t => False
theorem noDeterminationByBareDegree :
   ¬ ∃ cap : Nat → Prop, ∀ x, cap (degree x) ↔ possibleAct x := by
 rintro ⟨cap,h⟩
 have hs : cap (degree .s) := (h .s).mpr True.intro
 have ht : possibleAct .t := (h .t).mp hs
 exact ht
-- A richer 'degree' may encode modal facts; the bare rank proof does not refute it.
def richDegree : Subject → Bool
 | .s => true
 | .t => false
theorem richDegreeDeterminesCapacity :
  ∃ cap : Bool → Prop, ∀ x, cap (richDegree x) ↔ possibleAct x := by
  refine ⟨fun b => b = true, ?_⟩
  intro x
  cases x
  · exact ⟨fun _ => True.intro, fun _ => rfl⟩
  · exact ⟨fun h => Bool.noConfusion h, fun h => False.elim h⟩
-- Subject as carrier and relation as one of its descriptions: role distinction 
-- does not imply two entities.
inductive Role where | bearer | related
theorem differingRolesSameObject :
    ∃ f : Role → Nat, Role.bearer ≠ Role.related ∧ f .bearer = f .related := by
 refine ⟨fun _ => 0, ?_, rfl⟩
 intro h
 exact Role.noConfusion h
end W10Audit
#print axioms W10Audit.noDeterminationByBareDegree
#print axioms W10Audit.richDegreeDeterminesCapacity
#print axioms W10Audit.differingRolesSameObject
