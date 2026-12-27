namespace W13PersistenceDependency
variable {Stage Carrier : Type}
variable (FirstAt : Stage → Carrier → Prop)
theorem globalUniquenessAndEveryStageGivePersistence
    (base : Stage) (h : Carrier) (hb : FirstAt base h)
    (each : ∀ t, ∃ x, FirstAt t x)
    (globalUnique : ∀ s t x y, FirstAt s x → FirstAt t y → x = y) :
    ∀ t, FirstAt t h := by
  intro t
  obtain ⟨x,hx⟩ := each t
  exact (globalUnique t base x h hx hb) ▸ hx

inductive T where | first | second
inductive C where | h1 | h2
def At : T → C → Prop
  | .first, .h1 => True
  | .second, .h2 => True
  | _, _ => False
theorem everyStageHasCarrier : ∀ t, ∃ x, At t x := by
  intro t
  cases t with
  | first => exact ⟨C.h1,True.intro⟩
  | second => exact ⟨C.h2,True.intro⟩
theorem uniquenessWithinEachStage :
    ∀ t x y, At t x → At t y → x = y := by
  intro t x y hx hy
  cases t <;> cases x <;> cases y <;> first | rfl | exact False.elim hx | exact False.elim hy
theorem noCarrierInEveryStage : ¬ ∃ x, ∀ t, At t x := by
  rintro ⟨x,h⟩
  cases x with
  | h1 => exact h T.second
  | h2 => exact h T.first
end W13PersistenceDependency
#print axioms W13PersistenceDependency.globalUniquenessAndEveryStageGivePersistence
#print axioms W13PersistenceDependency.everyStageHasCarrier
#print axioms W13PersistenceDependency.uniquenessWithinEachStage
#print axioms W13PersistenceDependency.noCarrierInEveryStage
