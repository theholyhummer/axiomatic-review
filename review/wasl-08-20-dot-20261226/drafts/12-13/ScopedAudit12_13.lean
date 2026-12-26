import Init

namespace ScopedAudit12_13

-- Current Q5: a distinction made in judgment has a distinction aspect.
-- Its types separate the acquisition of a distinguishing judgment
-- from numerical difference of the carriers themselves.
def JudgedDistinct (a b : Bool) : Prop := a ≠ b
def JudgmentAspect (a b : Bool) : Prop :=
  ∃ p : Bool → Prop, p a ∧ ¬ p b

theorem q5_judgment_aspect_in_two_carrier_model (a b : Bool) :
    JudgedDistinct a b → JudgmentAspect a b := by
  intro h
  exact ⟨fun x => x = a, rfl, fun h' => h h'.symm⟩

-- The property x = a is an identity-test; it supplies no difference
-- in unrestricted acceptance.
def Accepts (_ : Bool) (_ : Unit) : Prop := True
def Admissible (_ : Unit) : Prop := True
def BlockingLimit (a : Bool) : Prop := ∃ f, Admissible f ∧ ¬ Accepts a f
def FirstMatter (_ : Bool) : Prop := True

theorem both_carriers_accept_every_admissible_form :
    ∀ a f, Admissible f → Accepts a f := by
  intros
  trivial

theorem no_blocking_limit (a : Bool) : ¬ BlockingLimit a := by
  rintro ⟨f, _, h⟩
  exact h True.intro

theorem identity_aspect_does_not_entail_acceptance_limit :
    JudgmentAspect false true ∧ ¬ BlockingLimit false ∧
      ¬ BlockingLimit true ∧ FirstMatter false ∧ FirstMatter true ∧ false ≠ true := by
  exact ⟨q5_judgment_aspect_in_two_carrier_model false true (by intro h; cases h),
    no_blocking_limit false, no_blocking_limit true, trivial, trivial, by decide⟩

-- Ten branch classifications, using the semantics of W85FullPremiseRepair.
inductive Kind where
  | intrinsic | accidental | formal | quantitative | positional
  | numerical | gradational | relational | externalCondition | bareThisness
def Prior (_ _ : Sum Bool Unit) : Prop := False
def MutualDivider (a : Bool) (d : Unit) : Prop :=
  Prior (.inl a) (.inr d) ∧ Prior (.inr d) (.inl a)
def DependsOnDivider (a b : Bool) : Prop :=
  ∃ d, MutualDivider a d ∨ MutualDivider b d
def Evidence (a b : Bool) : Kind → Prop
  | .intrinsic => BlockingLimit a ∨ BlockingLimit b
  | .accidental | .formal | .quantitative | .positional |
    .relational | .externalCondition => DependsOnDivider a b
  | .numerical | .bareThisness => a ≠ b ∧ ¬ JudgmentAspect a b
  | .gradational => BlockingLimit a ∨ BlockingLimit b ∨ DependsOnDivider a b

theorem no_divider (a b : Bool) : ¬ DependsOnDivider a b := by
  rintro ⟨d, h⟩
  cases h with
  | inl hl => exact hl.1
  | inr hr => exact hr.1

theorem no_aspects_of_the_ten_kinds (a b : Bool) (k : Kind) :
    ¬ Evidence a b k := by
  intro h
  cases k with
  | intrinsic =>
    exact h.elim (no_blocking_limit a) (no_blocking_limit b)
  | gradational =>
    rcases h with ha | hb | hd
    · exact no_blocking_limit a ha
    · exact no_blocking_limit b hb
    · exact no_divider a b hd
  | numerical => exact h.2 (q5_judgment_aspect_in_two_carrier_model a b h.1)
  | bareThisness => exact h.2 (q5_judgment_aspect_in_two_carrier_model a b h.1)
  | accidental => exact no_divider a b h
  | formal => exact no_divider a b h
  | quantitative => exact no_divider a b h
  | positional => exact no_divider a b h
  | relational => exact no_divider a b h
  | externalCondition => exact no_divider a b h

theorem all_kinds_do_not_classify_judgment_aspects :
    (∀ a b, JudgedDistinct a b → JudgmentAspect a b) ∧
    (∀ a f, Admissible f → Accepts a f) ∧
    (∀ a b c, Prior a b → Prior b c → Prior a c) ∧
    (∀ a, ¬ Prior a a) ∧
    ∃ a b, FirstMatter a ∧ FirstMatter b ∧ a ≠ b ∧ ¬ ∃ k, Evidence a b k := by
  refine ⟨q5_judgment_aspect_in_two_carrier_model,
    both_carriers_accept_every_admissible_form, ?_, ?_, false, true, trivial, trivial,
    by decide, ?_⟩
  · intro a b c h _
    exact h
  · intro a h
    exact h
  · rintro ⟨k, hk⟩
    exact no_aspects_of_the_ten_kinds false true k hk

-- The section 2 atomism argument distinguishes potential internal
-- delimitation of the whole from actual separation of its constituents.
inductive Carrier where | atom0 | atom1 | aggregate
inductive Location where | left | right
def Occupies : Carrier → Location → Prop
  | .atom0, .left => True
  | .atom1, .right => True
  | .aggregate, _ => True
  | _, _ => False
def Extended (c : Carrier) : Prop := Occupies c .left ∧ Occupies c .right
def AbsolutelyIndividual (c : Carrier) : Prop := ¬ Extended c
def Constituent : Carrier → Carrier → Prop
  | .atom0, .aggregate | .atom1, .aggregate => True
  | _, _ => False

theorem extended_and_absolutely_individual_excluded (c : Carrier) :
    Extended c → AbsolutelyIndividual c → False := fun ex indiv => indiv ex

theorem atomistic_aggregate_inhabited_not_extending_atoms :
    Extended .aggregate ∧ AbsolutelyIndividual .atom0 ∧ AbsolutelyIndividual .atom1 ∧
    Constituent .atom0 .aggregate ∧ Constituent .atom1 .aggregate := by
  refine ⟨⟨True.intro, True.intro⟩, ?_, ?_, True.intro, True.intro⟩
  · intro h
    exact h.2
  · intro h
    exact h.1

-- W13 first subsection: a necessary-condition theorem for abstraction
-- cannot yield persistence of true abstraction from the ground alone.
def Ground (_ : Bool) : Prop := True
def SoundAbstraction : Bool → Prop := fun s => s = false

theorem ground_necessity_does_not_produce_sufficiency :
    (∀ s, SoundAbstraction s → Ground s) ∧
    (∀ s, Ground s) ∧ ¬ (∀ s, SoundAbstraction s) := by
  refine ⟨fun _ _ => True.intro, fun _ => True.intro, ?_⟩
  intro hall
  exact Bool.noConfusion (hall true)

theorem sound_abstraction_persists_from_sufficient_ground
    {Stage : Type} (inScope ground sound : Stage → Prop)
    (stageGround : ∀ s, inScope s → ground s)
    (sufficient : ∀ s, inScope s → ground s → sound s) :
    ∀ s, inScope s → sound s :=
  fun s hs => sufficient s hs (stageGround s hs)

-- W13 section 3: a carrier in each stage does not imply a uniform carrier.
def StageCarrier : Bool → Bool := id

theorem stagewise_first_carrier_without_numerical_persistence :
    (∀ s, FirstMatter (StageCarrier s)) ∧
    ¬ (∃ h, FirstMatter h ∧ ∀ s, StageCarrier s = h) := by
  refine ⟨fun _ => True.intro, ?_⟩
  rintro ⟨h, _, hsame⟩
  exact Bool.noConfusion ((hsame false).trans (hsame true).symm)

theorem numerical_persistence_from_unique_first_carrier
    {Stage Matter : Type} (first : Matter → Prop) (carrier : Stage → Matter)
    (existUnique : ∃ h, first h ∧ ∀ m, first m → m = h)
    (stageFirst : ∀ s, first (carrier s)) :
    ∃ h, first h ∧ ∀ s, carrier s = h := by
  obtain ⟨h, hf, unique⟩ := existUnique
  exact ⟨h, hf, fun s => unique _ (stageFirst s)⟩


-- The merely local carrier of a change, even if it bears the relevant
-- acceptance, does not force a first carrier in the order of constitution.
-- Here every n has a strictly prior n+1; no circular prior relation.
def StrictPrior (a b : Nat) : Prop := b < a
def LocalAcceptanceCarrier (_ : Nat) : Prop := True
def FirstInConstitution (a : Nat) : Prop :=
  LocalAcceptanceCarrier a ∧ ¬ ∃ b, StrictPrior b a ∧ LocalAcceptanceCarrier b

theorem local_carriers_with_strict_prior_and_no_first :
    (∀ a, LocalAcceptanceCarrier a) ∧
    (∀ a b c, StrictPrior a b → StrictPrior b c → StrictPrior a c) ∧
    (∀ a, ¬ StrictPrior a a) ∧
    (∀ a, ∃ b, StrictPrior b a ∧ LocalAcceptanceCarrier b) ∧
    ¬ ∃ a, FirstInConstitution a := by
  refine ⟨fun _ => True.intro, ?_, ?_, ?_, ?_⟩
  · intro a b c hab hbc
    exact Nat.lt_trans hbc hab
  · intro a
    exact Nat.lt_irrefl a
  · intro a
    exact ⟨a+1, Nat.lt_succ_self a, True.intro⟩
  · rintro ⟨a, _, noPrior⟩
    exact noPrior ⟨a+1, Nat.lt_succ_self a, True.intro⟩

#print axioms local_carriers_with_strict_prior_and_no_first

#print axioms q5_judgment_aspect_in_two_carrier_model
#print axioms identity_aspect_does_not_entail_acceptance_limit
#print axioms all_kinds_do_not_classify_judgment_aspects
#print axioms extended_and_absolutely_individual_excluded
#print axioms atomistic_aggregate_inhabited_not_extending_atoms
#print axioms ground_necessity_does_not_produce_sufficiency
#print axioms sound_abstraction_persists_from_sufficient_ground
#print axioms stagewise_first_carrier_without_numerical_persistence
#print axioms numerical_persistence_from_unique_first_carrier
end ScopedAudit12_13
