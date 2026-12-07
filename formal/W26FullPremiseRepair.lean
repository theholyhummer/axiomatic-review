import ConnectionTwentyOneHalfFullClosure

namespace WaslFasl.W26FullPremiseRepair

/-- A pattern is the appearance-respect by which a determinate appearance is
distinguished from alternatives.  This is W26 T10 kept at the level of the
appearance respect rather than promoted to an existential essence. -/
structure PatternFrame (Pattern Appearance Flow : Type) where
  isThing : Pattern → Prop
  conceivable : Pattern → Prop
  everyPatternIsThing : ∀ p, isThing p
  thingDefinition : ∀ p, isThing p → conceivable p

  manifests : Pattern → Appearance → Prop
  everyPatternHasManifestation : ∀ p, ∃ a, manifests p a

  flowPattern : Flow → Pattern

def AppearancePotency {Pattern Appearance Flow : Type}
    (f : PatternFrame Pattern Appearance Flow) (p : Pattern) : Prop :=
  WaslFasl.ConnectionTwentyOneHalfFullClosure.AppearancePotency f.conceivable p

/-- T11: the appearance law is not a second entity added to the pattern and
its manifestation.  It is the stable relation that records which
manifestations belong to which pattern in the fixed appearance respect. -/
def AppearanceLaw {Pattern Appearance Flow : Type}
    (f : PatternFrame Pattern Appearance Flow) : Pattern → Appearance → Prop :=
  f.manifests

/-- T12: disclosure is the eligibility of an appearance to occur as a
manifestation of some pattern in this appearance domain. -/
def Disclosed {Pattern Appearance Flow : Type}
    (f : PatternFrame Pattern Appearance Flow) (a : Appearance) : Prop :=
  ∃ p, AppearanceLaw f p a

/-- T13: unity in appearance is common membership in the one disclosure
domain.  It does not identify the underlying flows or patterns. -/
def UnifiedInAppearance {Pattern Appearance Flow : Type}
    (f : PatternFrame Pattern Appearance Flow) (p q : Pattern) : Prop :=
  (∃ a, AppearanceLaw f p a) ∧ (∃ b, AppearanceLaw f q b)

theorem every_pattern_is_potential_in_appearance
    {Pattern Appearance Flow : Type}
    (f : PatternFrame Pattern Appearance Flow) :
    ∀ p, AppearancePotency f p := by
  intro p
  exact
    WaslFasl.ConnectionTwentyOneHalfFullClosure.every_thing_has_appearance_potency
      f.isThing f.conceivable f.thingDefinition p (f.everyPatternIsThing p)

theorem appearance_law_exists
    {Pattern Appearance Flow : Type}
    (f : PatternFrame Pattern Appearance Flow) :
    ∃ law : Pattern → Appearance → Prop,
      ∀ p a, law p a ↔ f.manifests p a := by
  exact ⟨AppearanceLaw f, fun _ _ => Iff.rfl⟩

/-- The law cannot change while pattern manifestation and respect are fixed:
a changed truth value would be the assertion and denial of the very same
relation instance. -/
theorem appearance_law_is_invariant_on_fixed_terms
    {Pattern Appearance Flow : Type}
    (f : PatternFrame Pattern Appearance Flow)
    {p q : Pattern} {a b : Appearance}
    (samePattern : p = q) (sameAppearance : a = b) :
    AppearanceLaw f p a ↔ AppearanceLaw f q b := by
  cases samePattern
  cases sameAppearance
  exact Iff.rfl

theorem every_manifestation_is_disclosed
    {Pattern Appearance Flow : Type}
    (f : PatternFrame Pattern Appearance Flow)
    {p : Pattern} {a : Appearance}
    (h : f.manifests p a) :
    Disclosed f a :=
  ⟨p, h⟩

/-- Absolute removal of disclosure is impossible in a nonempty pattern
domain because every pattern has a manifestation by the W26 appearance
material.  This is not temporal eternity or existential necessity. -/
theorem disclosure_cannot_be_absolutely_removed
    {Pattern Appearance Flow : Type}
    (f : PatternFrame Pattern Appearance Flow)
    (p : Pattern) :
    ¬ (∀ a, ¬ Disclosed f a) := by
  intro none
  obtain ⟨a, ha⟩ := f.everyPatternHasManifestation p
  exact none a ⟨p, ha⟩

theorem all_patterns_are_unified_in_appearance
    {Pattern Appearance Flow : Type}
    (f : PatternFrame Pattern Appearance Flow) :
    ∀ p q, UnifiedInAppearance f p q := by
  intro p q
  exact ⟨f.everyPatternHasManifestation p, f.everyPatternHasManifestation q⟩

/-- Appearance-unity preserves numerical distinction.  The common disclosure
respect is a common predicate-domain and supplies no identity principle for
the pattern or the flow. -/
theorem appearance_unity_preserves_distinct_patterns
    {Pattern Appearance Flow : Type}
    (f : PatternFrame Pattern Appearance Flow)
    {p q : Pattern} (different : p ≠ q) :
    UnifiedInAppearance f p q ∧ p ≠ q :=
  ⟨all_patterns_are_unified_in_appearance f p q, different⟩

theorem appearance_unity_preserves_distinct_flows
    {Pattern Appearance Flow : Type}
    (f : PatternFrame Pattern Appearance Flow)
    {x y : Flow} (differentFlow : x ≠ y) :
    UnifiedInAppearance f (f.flowPattern x) (f.flowPattern y) ∧ x ≠ y :=
  ⟨all_patterns_are_unified_in_appearance f _ _, differentFlow⟩

/-- The five clauses of the W26 title in one theorem. -/
theorem w26_full_title
    {Pattern Appearance Flow : Type}
    (f : PatternFrame Pattern Appearance Flow)
    (p0 : Pattern) :
    (∀ p, AppearancePotency f p) ∧
    (∃ law : Pattern → Appearance → Prop,
      ∀ p a, law p a ↔ f.manifests p a) ∧
    (∀ p q a b, p = q → a = b →
      (AppearanceLaw f p a ↔ AppearanceLaw f q b)) ∧
    (¬ (∀ a, ¬ Disclosed f a)) ∧
    (∀ p q, UnifiedInAppearance f p q) := by
  refine ⟨every_pattern_is_potential_in_appearance f,
    appearance_law_exists f, ?_, disclosure_cannot_be_absolutely_removed f p0,
    all_patterns_are_unified_in_appearance f⟩
  intro p q a b hp ha
  exact appearance_law_is_invariant_on_fixed_terms f hp ha

#print axioms every_pattern_is_potential_in_appearance
#print axioms appearance_law_exists
#print axioms appearance_law_is_invariant_on_fixed_terms
#print axioms every_manifestation_is_disclosed
#print axioms disclosure_cannot_be_absolutely_removed
#print axioms all_patterns_are_unified_in_appearance
#print axioms appearance_unity_preserves_distinct_patterns
#print axioms appearance_unity_preserves_distinct_flows
#print axioms w26_full_title

end WaslFasl.W26FullPremiseRepair
