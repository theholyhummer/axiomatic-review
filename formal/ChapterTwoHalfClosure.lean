import BookProofs

set_option warningAsError true

namespace WaslFasl.ChapterTwoHalfClosure

theorem reciprocal_strict_priority_is_impossible
    {α : Type} (r : α → α → Prop)
    (asymm : ∀ a b, r a b → ¬ r b a)
    (determination actuality : α)
    (hDA : r determination actuality)
    (hAD : r actuality determination) : False :=
  asymm determination actuality hDA hAD

theorem relational_presence_and_generated_absence_conflict_only_with_bridge
    (relationalPresence generatedActuality : Prop)
    (hRel : relationalPresence)
    (hNotGen : ¬ generatedActuality)
    (bridge : relationalPresence → generatedActuality) : False :=
  hNotGen (bridge hRel)

theorem simultaneity_and_dependence_conflict_only_when_identified
    (simultaneous dependentAfter : Prop)
    (hSim : simultaneous)
    (hAfter : dependentAfter)
    (bridge : simultaneous → ¬ dependentAfter) : False :=
  bridge hSim hAfter

theorem one_many_conflict_requires_intrinsic_differentiation_bridge
    (simple distinctEffects intrinsicMultiplicity : Prop)
    (hSimple : simple)
    (hDistinct : distinctEffects)
    (simplicityExcludes : simple → ¬ intrinsicMultiplicity)
    (bridge : distinctEffects → intrinsicMultiplicity) : False :=
  simplicityExcludes hSimple (bridge hDistinct)

theorem phase_paradox_requires_extrinsic_determiner_bridge
    (specificPhase extrinsicCompleteDeterminer : Prop)
    (hPhase : specificPhase)
    (need : specificPhase → extrinsicCompleteDeterminer)
    (noDeterminer : ¬ extrinsicCompleteDeterminer) : False :=
  noDeterminer (need hPhase)

theorem specificity_regress_requires_strict_external_ground
    (specificEffect externalSpecificityGround : Prop)
    (hSpecific : specificEffect)
    (need : specificEffect → externalSpecificityGround)
    (noExternalGround : ¬ externalSpecificityGround) : False :=
  noExternalGround (need hSpecific)

theorem objection_is_decisive_when_it_denies_the_bridge
    (causalCore bridge : Prop) (hCore : causalCore) (hNoBridge : ¬ bridge) :
    causalCore ∧ ¬ bridge :=
  ⟨hCore, hNoBridge⟩

theorem no_reciprocal_priority_is_consistent :
    ∃ (α : Type) (r : α → α → Prop) (determination actuality : α),
      ¬ r determination actuality ∧ ¬ r actuality determination := by
  refine ⟨Bool, fun _ _ => False, false, true, ?_, ?_⟩ <;> intro h <;> exact h

theorem relational_presence_without_generated_actuality_is_consistent :
    ∃ relationalPresence generatedActuality : Prop,
      relationalPresence ∧ ¬ generatedActuality := by
  exact ⟨True, False, True.intro, fun h => h⟩

theorem simultaneity_with_dependence_is_consistent :
    ∃ simultaneous dependentAfter : Prop,
      simultaneous ∧ dependentAfter := by
  exact ⟨True, True, True.intro, True.intro⟩

theorem simple_source_with_distinct_effects_is_consistent_without_bridge :
    ∃ simple distinctEffects intrinsicMultiplicity : Prop,
      simple ∧ distinctEffects ∧ ¬ intrinsicMultiplicity := by
  exact ⟨True, True, False, True.intro, True.intro, fun h => h⟩

theorem specific_phase_without_extrinsic_determiner_is_consistent :
    ∃ specificPhase extrinsicCompleteDeterminer : Prop,
      specificPhase ∧ ¬ extrinsicCompleteDeterminer := by
  exact ⟨True, False, True.intro, fun h => h⟩

theorem specific_effect_without_external_specificity_ground_is_consistent :
    ∃ specificEffect externalSpecificityGround : Prop,
      specificEffect ∧ ¬ externalSpecificityGround := by
  exact ⟨True, False, True.intro, fun h => h⟩


/-- Canonical chapter 3 paradox 4.  Once the stated source division is
exhaustive, excluding internal and primitive determination forces the
external complete determiner branch. -/
theorem phase_source_exhaustion_forces_external_determiner
    (specificPhase internalDeterminer primitiveDeterminer
      externalCompleteDeterminer : Prop)
    (hPhase : specificPhase)
    (exhaustive : specificPhase →
      internalDeterminer ∨ primitiveDeterminer ∨ externalCompleteDeterminer)
    (noInternal : ¬ internalDeterminer)
    (noPrimitive : ¬ primitiveDeterminer) :
    externalCompleteDeterminer := by
  rcases exhaustive hPhase with h | h | h
  · exact False.elim (noInternal h)
  · exact False.elim (noPrimitive h)
  · exact h

/-- Canonical chapter 3 paradox 4 in its complete bridge form. -/
theorem phase_source_exhaustion_conflicts_with_total_exclusion
    (specificPhase internalDeterminer primitiveDeterminer
      externalCompleteDeterminer : Prop)
    (hPhase : specificPhase)
    (exhaustive : specificPhase →
      internalDeterminer ∨ primitiveDeterminer ∨ externalCompleteDeterminer)
    (noInternal : ¬ internalDeterminer)
    (noPrimitive : ¬ primitiveDeterminer)
    (noExternal : ¬ externalCompleteDeterminer) : False :=
  noExternal
    (phase_source_exhaustion_forces_external_determiner
      specificPhase internalDeterminer primitiveDeterminer
      externalCompleteDeterminer hPhase exhaustive noInternal noPrimitive)

/-- Canonical chapter 3 paradox 5.  The manuscript's well-foundedness
material is represented by the existence of a minimal realized specificity
below every realized starting point.  Universal strict prior-ground demand
then contradicts that minimum. -/
theorem specificity_regress_conflicts_with_minimality
    {α : Type}
    (prior : α → α → Prop)
    (specific : α → Prop)
    (minimal :
      ∀ x, specific x →
        ∃ m, specific m ∧ ∀ y, specific y → ¬ prior y m)
    (needsPrior :
      ∀ x, specific x →
        ∃ y, specific y ∧ prior y x)
    {start : α}
    (hStart : specific start) : False := by
  obtain ⟨m, hm, hmin⟩ := minimal start hStart
  obtain ⟨y, hy, hprior⟩ := needsPrior m hm
  exact hmin y hy hprior

/-- The local demand for an earlier specificity is consistent when the
minimality/well-foundedness bridge is absent. -/
theorem endless_specificity_descent_is_consistent_without_minimality :
    ∃ (prior : Nat → Nat → Prop) (specific : Nat → Prop),
      specific 0 ∧
      (∀ x, specific x → ∃ y, specific y ∧ prior y x) := by
  refine ⟨fun y x => y = x + 1, fun _ => True, True.intro, ?_⟩
  intro x _
  exact ⟨x + 1, True.intro, rfl⟩

#print axioms phase_source_exhaustion_forces_external_determiner
#print axioms phase_source_exhaustion_conflicts_with_total_exclusion
#print axioms specificity_regress_conflicts_with_minimality
#print axioms endless_specificity_descent_is_consistent_without_minimality

end WaslFasl.ChapterTwoHalfClosure
