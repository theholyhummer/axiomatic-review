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

end WaslFasl.ChapterTwoHalfClosure
