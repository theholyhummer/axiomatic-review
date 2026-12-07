import W28W32W35StrictClosure

namespace WaslFasl.W29FullPremiseRepair

/-- W29 studies the identity preserved by an intellectual pattern.  The
universal essence here is the common limiting identity of the appearances
belonging to one pattern family; it is not a terminal ontological bearer. -/
structure PatternFamily (Appearance Essence Predicate : Type) where
  member : Appearance → Prop
  essenceOf : Appearance → Essence
  law : Essence → Predicate → Bool
  nonempty : ∃ a, member a
  samePatternEssence :
    ∀ a b, member a → member b → essenceOf a = essenceOf b

def Holds {Appearance Essence Predicate : Type}
    (p : PatternFamily Appearance Essence Predicate)
    (e : Essence) (predicate : Predicate) : Prop :=
  p.law e predicate = true

def Fails {Appearance Essence Predicate : Type}
    (p : PatternFamily Appearance Essence Predicate)
    (e : Essence) (predicate : Predicate) : Prop :=
  p.law e predicate = false

theorem one_pattern_family_has_one_universal_essence
    {Appearance Essence Predicate : Type}
    (p : PatternFamily Appearance Essence Predicate) :
    ∃ e, ∀ a, p.member a → p.essenceOf a = e := by
  obtain ⟨a, ha⟩ := p.nonempty
  refine ⟨p.essenceOf a, ?_⟩
  intro b hb
  exact p.samePatternEssence b a hb ha

/-- Once subject predicate and essential respect are fixed, a predicate cannot
both hold and fail in that same respect.  This is precisely the W28 structural
noncontradiction condition applied inside W29's pattern identity. -/
theorem predicate_cannot_invert_inside_one_essential_respect
    {Appearance Essence Predicate : Type}
    (p : PatternFamily Appearance Essence Predicate)
    (e : Essence) (predicate : Predicate) :
    ¬ (Holds p e predicate ∧ Fails p e predicate) := by
  rintro ⟨holds, fails⟩
  have impossible : true = false := holds.symm.trans fails
  exact Bool.noConfusion impossible

/-- The core title of W29 follows without any premise about a terminal
substantial bearer.  The later substance/accident discussion is a classificatory
appendix and is not used in the derivation of the pattern essence. -/
theorem w29_full_title
    {Appearance Essence Predicate : Type}
    (p : PatternFamily Appearance Essence Predicate) :
    (∃ e, ∀ a, p.member a → p.essenceOf a = e) ∧
    (∀ e predicate,
      ¬ (Holds p e predicate ∧ Fails p e predicate)) := by
  refine ⟨one_pattern_family_has_one_universal_essence p, ?_⟩
  intro e predicate
  exact predicate_cannot_invert_inside_one_essential_respect p e predicate

theorem terminal_bearer_is_not_used_in_w29_core
    {Appearance Essence Predicate : Type}
    (p : PatternFamily Appearance Essence Predicate) :
    ∃ e, ∀ a, p.member a → p.essenceOf a = e :=
  one_pattern_family_has_one_universal_essence p

#print axioms one_pattern_family_has_one_universal_essence
#print axioms predicate_cannot_invert_inside_one_essential_respect
#print axioms w29_full_title
#print axioms terminal_bearer_is_not_used_in_w29_core

end WaslFasl.W29FullPremiseRepair
