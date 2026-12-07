set_option warningAsError true

namespace WaslFasl.ObligationSevenClosure

theorem sufficiency_composes {P W F : Prop}
    (pw : P → W) (wf : W → F) : P → F :=
  fun p => wf (pw p)

theorem prior_complete_determination_excludes_first_selection
    {P W F : Prop}
    (willDetermined : P → W)
    (effectDetermined : W → F)
    (unsettledBeforeWill : ¬ (P → F)) : False :=
  unsettledBeforeWill (sufficiency_composes willDetermined effectDetermined)

theorem strict_determination_cycle_impossible
    {A : Type} (prior : A → A → Prop)
    (transitive : ∀ {a b c}, prior a b → prior b c → prior a c)
    (irreflexive : ∀ a, ¬ prior a a)
    (a b : A) (ab : prior a b) (ba : prior b a) : False :=
  irreflexive a (transitive ab ba)

theorem sufficient_nonwilling_source_conflicts_with_contingency
    {Essence Determination : Prop}
    (sufficient : Essence → Determination)
    (contingentRelativeToEssence : ¬ (Essence → Determination)) : False :=
  contingentRelativeToEssence sufficient

theorem necessary_world_branch_excludes_libertarian_alternative
    {Essence Determination : Prop}
    (sufficient : Essence → Determination) :
    ¬ (¬ (Essence → Determination)) :=
  fun h => h sufficient

end WaslFasl.ObligationSevenClosure
