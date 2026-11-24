import Std

set_option warningAsError true

namespace WaslFasl.LaterInferences

namespace W28

def NecessaryAt {Case : Type} (accessible : Case → Case → Prop) (fact : Case → Prop)
    (current : Case) : Prop :=
  ∀ other, accessible current other → fact other

def PossibleAt {Case : Type} (accessible : Case → Case → Prop) (fact : Case → Prop)
    (current : Case) : Prop :=
  ∃ other, accessible current other ∧ fact other

-- الوصل 28 steps 25–29 40CD223B and 71F72C1D. The positive result supported
-- after rejecting a necessary contrary in a modality containing the actual case.
theorem actual_excludes_necessary_opposite {Case : Type} (accessible : Case → Case → Prop)
    (fact : Case → Prop) {current : Case} (reflexiveHere : accessible current current)
    (actual : fact current) : ¬ NecessaryAt accessible (fun c => ¬ fact c) current :=
  fun necessary => necessary current reflexiveHere actual

def alwaysAccessible (_ _ : Bool) : Prop := True
def presentAt (case : Bool) : Prop := case = true

-- Steps 30 and 36 270F3BE8 and 7586A869. The scope and attribution stay fixed,
-- while alternatives differ only in whether the given predication obtains.
theorem possible_opposite_compatible_with_noncontradiction :
    presentAt true ∧ PossibleAt alwaysAccessible (fun c => ¬ presentAt c) true ∧
      (∀ c, ¬ (presentAt c ∧ ¬ presentAt c)) ∧
      (∀ c, presentAt c ∨ ¬ presentAt c) := by
  refine ⟨rfl, ⟨false, True.intro, ?_⟩, ?_, ?_⟩
  · intro opposite
    exact nomatch opposite
  · rintro _ ⟨positive, negative⟩
    exact negative positive
  · intro c
    cases c with
    | false => exact Or.inr (fun positive => nomatch positive)
    | true => exact Or.inl rfl

end W28

namespace W22W33

-- الوصل 22 ت12* 320148D2 and steps 58, 64 and 85. An index names a distinct
-- occurrence, while its Bool value denotes a type. Indices model extension of
-- an arbitrary finite prefix, without assuming actual coexistence of all tokens.
def typeAt : Nat → Bool
  | 0 => false
  | n + 1 => !typeAt n

theorem next_has_different_type (n : Nat) : typeAt (n + 1) ≠ typeAt n := by
  change (!typeAt n) ≠ typeAt n
  cases typeAt n <;> intro same <;> exact nomatch same

theorem continued_succession : ∀ n, ∃ later, n < later ∧ typeAt later ≠ typeAt n :=
  fun n => ⟨n + 1, Nat.lt_succ_self n, next_has_different_type n⟩

theorem only_two_types (n : Nat) : typeAt n = typeAt 0 ∨ typeAt n = typeAt 1 := by
  cases typeAt n with
  | false => exact Or.inl rfl
  | true => exact Or.inr rfl

-- الوصل 33 step 93 01C8FE31 and final caveat 4D667408 quantify over distinct types.
-- Ongoing succession, even with a change at each step, supplies no such width.
theorem continued_succession_does_not_supply_novel_types :
    ¬ ∀ n, ∃ later, n < later ∧ (∀ previous, previous ≤ n → typeAt later ≠ typeAt previous) := by
  intro novelAfterEveryPrefix
  obtain ⟨later, _, novel⟩ := novelAfterEveryPrefix 1
  cases only_two_types later with
  | inl repeatsFalse => exact novel 0 (Nat.zero_le 1) repeatsFalse
  | inr repeatsTrue => exact novel 1 (Nat.le_refl 1) repeatsTrue

end W22W33

namespace Q23

-- القضية 23 القسم الثاني ت14 0598C095 and step 33 4A858B65. Mention of the
-- target predicate in a major conditional differs from assuming its existential
-- instantiation. The implication is a benchmark for the form of the objection.
theorem existential_bridge {Object : Type} (middle target : Object → Prop)
    (minor : ∃ x, middle x) (major : ∀ x, middle x → target x) : ∃ x, target x := by
  obtain ⟨x, differentEvidence⟩ := minor
  exact ⟨x, major x differentEvidence⟩

theorem major_does_not_already_assert_conclusion :
    ∃ middle target : Unit → Prop,
      (∀ x, middle x → target x) ∧ ¬ (∃ x, target x) :=
  ⟨fun _ => False, fun _ => False, fun _ hypothetical => hypothetical, by
    rintro ⟨_, actual⟩
    exact actual⟩

theorem minor_does_not_already_assert_conclusion :
    ∃ middle target : Unit → Prop, (∃ x, middle x) ∧ ¬ (∃ x, target x) :=
  ⟨fun _ => True, fun _ => False, ⟨(), True.intro⟩, by
    rintro ⟨_, actual⟩
    exact actual⟩

-- اعتراض ك 3BBDD0EE. Soundness does not identify truth with establishment
-- in a proof system. The finite fragment here challenges that general inference.
inductive Observation : Bool → Prop where
  | recorded : Observation true

def Actual (_ : Bool) : Prop := True

theorem observation_sound {item : Bool} (_ : Observation item) : Actual item := True.intro

theorem truth_can_exceed_recorded_derivability :
    ∃ item, Actual item ∧ ¬ Observation item :=
  ⟨false, True.intro, fun impossible => nomatch impossible⟩

end Q23

#print axioms W28.actual_excludes_necessary_opposite
#print axioms W28.possible_opposite_compatible_with_noncontradiction
#print axioms W22W33.continued_succession
#print axioms W22W33.only_two_types
#print axioms W22W33.continued_succession_does_not_supply_novel_types
#print axioms Q23.existential_bridge
#print axioms Q23.major_does_not_already_assert_conclusion
#print axioms Q23.minor_does_not_already_assert_conclusion
#print axioms Q23.observation_sound
#print axioms Q23.truth_can_exceed_recorded_derivability

end WaslFasl.LaterInferences
