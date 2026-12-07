import W26FullPremiseRepair

namespace WaslFasl.W27FullPremiseRepair

structure FlowAppearance (Flow Pattern Appearance : Type) where
  flow : Flow
  pattern : Pattern
  appearance : Appearance

/-- The W27 scientific subject is a flowing appearance under an explicit
judgmental respect.  It is not a standing bearer of the flow. -/
structure ScienceFrame (Flow Pattern Appearance : Type) where
  w26 : WaslFasl.W26FullPremiseRepair.PatternFrame Pattern Appearance Flow
  items : FlowAppearance Flow Pattern Appearance → Prop
  everyFlowHasItem :
    ∀ x : Flow, ∃ a, items ⟨x, w26.flowPattern x, a⟩
  manifestationOfItem :
    ∀ i, items i → w26.manifests i.pattern i.appearance

def PatternKey {Flow Pattern Appearance : Type}
    (i : FlowAppearance Flow Pattern Appearance) : Pattern :=
  i.pattern

def IncludedByPattern {Flow Pattern Appearance : Type}
    (s : ScienceFrame Flow Pattern Appearance)
    (i : FlowAppearance Flow Pattern Appearance) : Prop :=
  s.items i ∧
    WaslFasl.W26FullPremiseRepair.AppearanceLaw s.w26 i.pattern i.appearance

/-- Every scientifically admitted flowing appearance carries the pattern by
which that very appearance is distinguished. -/
theorem every_scientific_item_has_pattern
    {Flow Pattern Appearance : Type}
    (s : ScienceFrame Flow Pattern Appearance)
    (i : FlowAppearance Flow Pattern Appearance)
    (hi : s.items i) :
    ∃ p, PatternKey i = p ∧
      WaslFasl.W26FullPremiseRepair.AppearanceLaw
        s.w26 p i.appearance := by
  refine ⟨i.pattern, rfl, ?_⟩
  exact s.manifestationOfItem i hi

/-- Pattern is prior to scientific inclusion in the relevant epistemic
respect: erasing the pattern key erases the stated criterion by which the
appearance is admitted as this appearance. -/
theorem inclusion_factors_through_pattern
    {Flow Pattern Appearance : Type}
    (s : ScienceFrame Flow Pattern Appearance)
    (i : FlowAppearance Flow Pattern Appearance)
    (hi : s.items i) :
    IncludedByPattern s i := by
  exact ⟨hi, s.manifestationOfItem i hi⟩

/-- W27 does not use pattern as a cause of the existence of the flow.  The
same flow is retained while its scientific appearance record carries the
pattern as an epistemic key. -/
theorem pattern_does_not_replace_flow_identity
    {Flow Pattern Appearance : Type}
    (i : FlowAppearance Flow Pattern Appearance) :
    ∃ x : Flow, i.flow = x :=
  ⟨i.flow, rfl⟩

/-- Two numerically distinct flows may be unified in the common appearance
domain without identification. -/
theorem distinct_flows_share_the_scientific_appearance_domain
    {Flow Pattern Appearance : Type}
    (s : ScienceFrame Flow Pattern Appearance)
    {x y : Flow} (different : x ≠ y) :
    (∃ ix, s.items ix ∧ ix.flow = x) ∧
    (∃ iy, s.items iy ∧ iy.flow = y) ∧
    x ≠ y := by
  obtain ⟨ax, hx⟩ := s.everyFlowHasItem x
  obtain ⟨ay, hy⟩ := s.everyFlowHasItem y
  exact ⟨⟨⟨x, s.w26.flowPattern x, ax⟩, hx, rfl⟩,
    ⟨⟨y, s.w26.flowPattern y, ay⟩, hy, rfl⟩, different⟩

/-- The truth-maker of a pattern judgment is the bounded flowing appearance
to which the pattern is attached in the science frame.  The pattern name
alone does not manufacture a flow. -/
theorem pattern_judgment_has_manifestation_source
    {Flow Pattern Appearance : Type}
    (s : ScienceFrame Flow Pattern Appearance)
    (i : FlowAppearance Flow Pattern Appearance)
    (hi : s.items i) :
    s.w26.manifests i.pattern i.appearance :=
  s.manifestationOfItem i hi

/-- The title of W27: patterns are the organizing keys of the science of
flows while the flows remain numerically themselves and appearance-unity
does not become identity of substances. -/
theorem w27_full_title
    {Flow Pattern Appearance : Type}
    (s : ScienceFrame Flow Pattern Appearance) :
    (∀ i, s.items i →
      ∃ p, PatternKey i = p ∧
        WaslFasl.W26FullPremiseRepair.AppearanceLaw
          s.w26 p i.appearance) ∧
    (∀ i, s.items i → IncludedByPattern s i) ∧
    (∀ i : FlowAppearance Flow Pattern Appearance, ∃ x : Flow, i.flow = x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact every_scientific_item_has_pattern s i hi
  · intro i hi
    exact inclusion_factors_through_pattern s i hi
  · intro i
    exact pattern_does_not_replace_flow_identity i

#print axioms every_scientific_item_has_pattern
#print axioms inclusion_factors_through_pattern
#print axioms pattern_does_not_replace_flow_identity
#print axioms distinct_flows_share_the_scientific_appearance_domain
#print axioms pattern_judgment_has_manifestation_source
#print axioms w27_full_title

end WaslFasl.W27FullPremiseRepair
