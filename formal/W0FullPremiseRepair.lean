import Q6ClaimScope

namespace WaslFasl.W0FullPremiseRepair

/-- Section one uses exteriority and mentality in the same existential respect. -/
theorem mental_and_external_personal_identity_is_impossible
    {A : Type} (mental external : A → Prop)
    (externalExcludesMental : ∀ x, external x → ¬ mental x)
    {x : A} (hm : mental x) (he : external x) : False :=
  externalExcludesMental x he hm

/-- Section two does not infer a natural external individual from bare
appearance.  Its explicit antecedent is a true judgment made on the appearance.
The exterior reached there is Q6's probative exterior: a criterion prior to and
not constituted by that same judgment. -/
structure TrueAppearanceJudgment (A : Type) where
  appearance : A
  judgment : A
  criterion : A
  prior : A → A → Prop
  irrefl : ∀ x, ¬ prior x x
  trans : ∀ x y z, prior x y → prior y z → prior x z
  criterionPrior : prior criterion judgment

theorem true_appearance_judgment_indicates_probative_external
    {A : Type} (t : TrueAppearanceJudgment A) :
    ∃ reference,
      t.prior reference t.judgment ∧
      ¬ t.prior t.judgment reference :=
  WaslFasl.Q6ClaimScope.original_probative_external_reference
    t.prior t.irrefl t.trans t.criterionPrior

/-- Bare appearance remains compatible with absence of a natural external
instance; this is exactly why the manuscript conditions the external indication
on a true judgment in section four. -/
theorem bare_appearance_does_not_assert_natural_externality :
    ∃ appears naturalExternal : Bool → Prop,
      appears false ∧ ¬ naturalExternal false :=
  ⟨fun _ => True, fun x => x = true, True.intro, by decide⟩

theorem w0_full_title
    {A : Type} (t : TrueAppearanceJudgment A) :
    ∃ reference,
      t.prior reference t.judgment ∧
      ¬ t.prior t.judgment reference :=
  true_appearance_judgment_indicates_probative_external t

#print axioms mental_and_external_personal_identity_is_impossible
#print axioms true_appearance_judgment_indicates_probative_external
#print axioms bare_appearance_does_not_assert_natural_externality
#print axioms w0_full_title

end WaslFasl.W0FullPremiseRepair
