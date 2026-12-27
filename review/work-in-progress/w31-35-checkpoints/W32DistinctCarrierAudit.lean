namespace W32DistinctCarrierAudit
inductive E where
  | h | p | f
def Actual (x : E) : Prop := True
def Stable (x : E) : Prop := x = E.h ∨ x = E.p
def Prior (x y : E) : Prop := (x = E.h ∨ x = E.p) ∧ y = E.f
def FirstAcceptance (x : E) : Prop := x = E.h
def AppearanceCondition (x y : E) : Prop := FirstAcceptance x ∧ y = E.f
def Carrier (x y : E) : Prop := x = E.p ∧ y = E.f

theorem uniqueFirstAcceptance : ∀ x, FirstAcceptance x ↔ x = E.h := fun _ => Iff.rfl
theorem firstAcceptanceStable : Stable E.h := Or.inl rfl
theorem firstAcceptanceConditionsAppearance : AppearanceCondition E.h E.f :=
  ⟨rfl, rfl⟩
theorem noSelfPriority : ∀ x, ¬ Prior x x := by
  intro x hp
  cases x with
  | h => exact E.noConfusion hp.2
  | p => exact E.noConfusion hp.2
  | f =>
    cases hp.1 with
    | inl h => exact E.noConfusion h
    | inr h => exact E.noConfusion h
theorem distinctAdditionalCarrier :
    Actual E.f ∧ Stable E.p ∧ Carrier E.p E.f ∧ Prior E.p E.f ∧
    E.p ≠ E.f ∧ E.p ≠ E.h := by
  exact ⟨True.intro, Or.inr rfl, ⟨rfl,rfl⟩,
    ⟨Or.inr rfl,rfl⟩,
    fun h => E.noConfusion h, fun h => E.noConfusion h⟩
theorem uniquenessDoesNotForceCarrierIdentity :
    (∀ x, FirstAcceptance x → x = E.h) ∧
    (∀ x, ¬ Prior x x) ∧
    ¬ (∀ x, Carrier x E.f → x = E.h) := by
  exact ⟨fun _ h => h, noSelfPriority,
    fun all => E.noConfusion (all E.p ⟨rfl,rfl⟩)⟩
end W32DistinctCarrierAudit
#print axioms W32DistinctCarrierAudit.uniqueFirstAcceptance
#print axioms W32DistinctCarrierAudit.firstAcceptanceStable
#print axioms W32DistinctCarrierAudit.firstAcceptanceConditionsAppearance
#print axioms W32DistinctCarrierAudit.noSelfPriority
#print axioms W32DistinctCarrierAudit.distinctAdditionalCarrier
#print axioms W32DistinctCarrierAudit.uniquenessDoesNotForceCarrierIdentity
