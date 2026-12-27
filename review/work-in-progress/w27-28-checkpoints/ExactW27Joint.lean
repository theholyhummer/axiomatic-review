namespace ExactW27Joint
inductive Entity where | a | b deriving DecidableEq
inductive Resource where | one | two deriving DecidableEq
open Entity Resource
def actual : Entity → Resource → Prop
  | a, one => True
  | b, two => True
  | _, _ => False
-- The actual numerical occurrence carries the identity of its bearer (W25/t16).
def determination (e : Entity) : Entity := e
def localAbsolute (e : Entity) : Prop :=
  ∀ f, determination f = determination e → f = e
def oneFluxCommon : Prop := ∃ c : Entity, ∀ e : Entity, e = c
def localNonSublation (e : Entity) (r : Resource) : Prop :=
  actual e r → ¬ (actual e r ∧ ¬ actual e r)
def necessary (e : Entity) : Prop := ∀ r : Resource, actual e r
theorem everyOccurrenceLocallyAbsolute : ∀ e : Entity, localAbsolute e := by
  intro e f h
  exact h
theorem noNumericallyIdenticalCommonOccurrence : ¬ oneFluxCommon := by
  intro ⟨c,h⟩
  have he : a = b := (h a).trans (h b).symm
  cases he
theorem localImpossibilityEverywhere :
    ∀ (e : Entity) (r : Resource), localNonSublation e r := by
  intro e r _ h
  exact h.2 h.1
theorem eachResourceHasOccurrence : ∀ r : Resource, ∃ e : Entity, actual e r := by
  intro r
  cases r
  · exact ⟨a, trivial⟩
  · exact ⟨b, trivial⟩
theorem noIndividualNecessary : ∀ e : Entity, ¬ necessary e := by
  intro e h
  cases e
  · exact h two
  · exact h one
theorem exactJointCountervaluation :
    (∀ e : Entity, localAbsolute e) ∧ (¬ oneFluxCommon) ∧
    (∀ e r, localNonSublation e r) ∧ (∀ r, ∃ e, actual e r) ∧
    (¬ ∃ e, necessary e) := by
  exact ⟨everyOccurrenceLocallyAbsolute, noNumericallyIdenticalCommonOccurrence,
    localImpossibilityEverywhere, eachResourceHasOccurrence,
    (fun ⟨e,h⟩ => noIndividualNecessary e h)⟩
#print axioms everyOccurrenceLocallyAbsolute
#print axioms noNumericallyIdenticalCommonOccurrence
#print axioms localImpossibilityEverywhere
#print axioms eachResourceHasOccurrence
#print axioms noIndividualNecessary
#print axioms exactJointCountervaluation
end ExactW27Joint