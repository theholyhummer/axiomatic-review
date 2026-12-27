-- Local consequences only, not claims about entire doctrines.
-- Descartes: the bridge to separability is necessary in the given argument,
-- and conceptual discrimination by itself permits a common referent.
theorem descartes_bridge {DistinctConcept Separability : Prop}
    (concept : DistinctConcept) (bridge : DistinctConcept → Separability) :
    Separability := bridge concept
theorem descartes_concept_without_separability :
    ∃ p q : Prop, p ∧ ¬q := ⟨True, False, True.intro, id⟩

-- Aristotle: a first actuality can coexist with inactivity.
structure CapacityState where
    firstActuality : Bool
    exercised : Bool
def sleeping : CapacityState := ⟨true, false⟩
def exercising : CapacityState := ⟨true, true⟩
theorem aristotle_first_actuality_not_exercise :
    sleeping.firstActuality = exercising.firstActuality ∧
    sleeping.exercised ≠ exercising.exercised :=
  ⟨rfl, fun h => Bool.noConfusion h⟩
theorem aristotle_no_automatic_exercise :
    ¬ (∀ s : CapacityState, s.firstActuality = true → s.exercised = true) :=
  fun h => Bool.noConfusion (h sleeping rfl)

-- Smart: identical success data are compatible with both assignments of
-- numerical identity. This is underdetermination, not a disproof of identity.
structure Report where
    output : Bool
    identical : Bool
def one : Report := ⟨true,true⟩
def two : Report := ⟨true,false⟩
theorem smart_equal_output_distinct_identity :
    one.output = two.output ∧ one.identical = true ∧ two.identical = false :=
    ⟨rfl,rfl,rfl⟩
theorem smart_success_not_identity :
    ¬ (∀ r : Report, r.output = true → r.identical = true) :=
    fun h => Bool.noConfusion (h two rfl)
-- Chalmers: functional insufficiency does not itself determine the
-- numerical/metaphysical category of whatever explains experience.
structure Explanation where
    functionsComplete : Bool
    experienceExplained : Bool
    differentOnticProperty : Bool
def c : Explanation := ⟨true,false,false⟩
def d : Explanation := ⟨true,false,true⟩
theorem chalmers_same_explanatory_gap_distinct_ontic :
    c.functionsComplete = d.functionsComplete ∧
    c.experienceExplained = d.experienceExplained ∧
    c.differentOnticProperty ≠ d.differentOnticProperty :=
   ⟨rfl,rfl,fun h => Bool.noConfusion h⟩
theorem chalmers_gap_not_ontic :
    ¬ (∀ x : Explanation, x.functionsComplete = true →
      x.experienceExplained = false → x.differentOnticProperty = true) :=
   fun h => Bool.noConfusion (h c rfl rfl)

#print axioms descartes_bridge
#print axioms descartes_concept_without_separability
#print axioms aristotle_first_actuality_not_exercise
#print axioms aristotle_no_automatic_exercise
#print axioms smart_equal_output_distinct_identity
#print axioms smart_success_not_identity
#print axioms chalmers_same_explanatory_gap_distinct_ontic
#print axioms chalmers_gap_not_ontic
