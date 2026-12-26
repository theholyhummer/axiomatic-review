import Init

namespace WaslFasl.ScopedWasl08_09

-- W8, proof I: "same respect" is an argument of predication; token equality
-- of entities does not erase genuinely different respects without a bridge.
theorem same_entity_does_not_preclude_different_respects :
    ∃ (has : Unit → Bool → Prop) (x y : Unit),
      x = y ∧ has x false ∧ ¬ has y true := by
  exact ⟨fun _ r => r = false, (), (), rfl, rfl, by decide⟩

theorem identical_in_respect_preserves_predication
    {Entity Respect : Type} (rel : Entity → Respect → Prop)
    (a b : Entity) (r : Respect) (h : a = b) :
    rel a r ↔ rel b r := by
  cases h
  exact Iff.rfl

-- W8, material m5 and W9 m4, steps 1-12:
-- Prior Q10 t12* and Q15 t6 define concordance in one resource and respect.
-- This is a semantic theorem of judgments having a determinate content,
-- not a proof that an arbitrary truth predicate generates an ontic ground.
def TruthAt {Resource Respect : Type} (subject : Resource) (aspect : Respect)
    (ascribed actual : Resource → Respect → Prop) : Prop :=
  ascribed subject aspect ↔ actual subject aspect

theorem true_judgment_has_concordance
    {Resource Respect : Type} (s : Resource) (r : Respect)
    (ascribed actual : Resource → Respect → Prop)
    (ht : TruthAt s r ascribed actual) (ha : ascribed s r) :
    actual s r := ht.mp ha

theorem false_judgment_has_no_concordance
    {Resource Respect : Type} (s : Resource) (r : Respect)
    (ascribed actual : Resource → Respect → Prop)
    (ha : ascribed s r) (hn : ¬ actual s r) :
    ¬ TruthAt s r ascribed actual :=
  fun ht => hn (ht.mp ha)

theorem truth_with_concordance_retains_condition
    {Resource Respect : Type} (s : Resource) (r : Respect)
    (ascribed actual : Resource → Respect → Prop)
    (ha : ascribed s r) :
    TruthAt s r ascribed actual → actual s r := fun h => h.mp ha

-- Relative removal check: a condition is the actual concordance in a
-- particular respect, not any chosen individual explanatory factor.
def LocalGround {World Resource Ground : Type} (corrects : World → Resource → Ground → Prop)
    (w : World) (s : Resource) : Prop := ∃ g, corrects w s g

theorem ground_removal_blocks_truth
    {World Resource Ground : Type}
    (truth : World → Resource → Prop)
    (corrects : World → Resource → Ground → Prop)
    (prior : ∀ w s, truth w s → LocalGround corrects w s)
    (w : World) (s : Resource) (removal : ¬ LocalGround corrects w s) :
    ¬ truth w s := fun ht => removal (prior w s ht)

theorem local_division_complete
    {World Resource Ground : Type}
    (corrects : World → Resource → Ground → Prop) (w : World) (s : Resource) :
    LocalGround corrects w s ∨ ¬ LocalGround corrects w s := Classical.em _

theorem local_division_disjoint
    {World Resource Ground : Type}
    (corrects : World → Resource → Ground → Prop) (w : World) (s : Resource) :
    ¬ (LocalGround corrects w s ∧ ¬ LocalGround corrects w s) := by
  intro h
  exact h.2 h.1

-- The quantifier is per resource and world. A fixed individual ground
-- across admissible instances would be a stronger claim.
theorem variable_ground_is_not_fixed :
    ∃ corrects : Bool → Unit → Bool → Prop,
      (∀ w, LocalGround corrects w ()) ∧
      ¬ ∃ g, ∀ w, corrects w () g := by
  refine ⟨fun w _ g => w = g, ?_, ?_⟩
  · intro w
    exact ⟨w, rfl⟩
  · intro h
    obtain ⟨g, hg⟩ := h
    have hbad : false = true := (hg false).trans (hg true).symm
    cases hbad

-- W9 steps 19-25: Existence/necessity of correction and identification
-- of the exact correcting ground are distinct judgments. These two
-- possible evaluations confirm existence without a common witness.
theorem existential_knowledge_does_not_identify_witness :
    ∃ (possible : Bool → Prop) (corrects : Bool → Bool → Prop),
      (∀ w, possible w → ∃ g, corrects w g) ∧
      ¬ ∃ g, ∀ w, possible w → corrects w g := by
  refine ⟨fun _ => True, fun w g => w = g, ?_, ?_⟩
  · intro w _
    exact ⟨w, rfl⟩
  · intro h
    obtain ⟨g, hg⟩ := h
    have hbad : false = true := (hg false True.intro).trans (hg true True.intro).symm
    cases hbad

-- The formerly used dichotomy "prior or posterior" is not equivalent to
-- excluded middle for arbitrary rank relations: concurrent entities can
-- satisfy neither.
theorem neither_strict_prior_nor_strict_posterior_is_consistent :
    ∃ r : Bool → Bool → Prop, ¬ r false true ∧ ¬ r true false :=
  ⟨fun _ _ => False, id, id⟩

-- W8 m8: pure nonbeing negates every kind of obtaining in the referent's
-- respect. A mental title can exist in another respect without contradicting it.
theorem absolutely_negative_referent_cannot_bear_positive_aspect
    {Aspect : Type} (holds : Aspect → Prop) (nothing : ∀ a, ¬ holds a)
    (a : Aspect) : ¬ holds a := nothing a

#print axioms same_entity_does_not_preclude_different_respects
#print axioms identical_in_respect_preserves_predication
#print axioms true_judgment_has_concordance
#print axioms false_judgment_has_no_concordance
#print axioms truth_with_concordance_retains_condition
#print axioms ground_removal_blocks_truth
#print axioms local_division_complete
#print axioms local_division_disjoint
#print axioms variable_ground_is_not_fixed
#print axioms existential_knowledge_does_not_identify_witness
#print axioms neither_strict_prior_nor_strict_posterior_is_consistent
#print axioms absolutely_negative_referent_cannot_bear_positive_aspect

end WaslFasl.ScopedWasl08_09
