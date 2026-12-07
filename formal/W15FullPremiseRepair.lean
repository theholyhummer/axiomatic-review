import BookProofs

namespace WaslFasl.W15FullPremiseRepair

/-- Positive hylian potency is directed to a determinate appearance act. -/
structure Hyle (Act : Type) where
  endpoint : Act

/-- The special motion is the ranked passage whose positive potency belongs to
this hyle and whose act is its determinate endpoint. -/
structure SpecialMotion {Act : Type} (h : Hyle Act) where
  act : Act
  reachesEndpoint : act = h.endpoint

/-- W15 never quantifies over bare broad motion.  Its fourth section explicitly
takes broad motion only in the respect in which it is the actuality of the
special motion. -/
structure BroadMotionInSpecialRespect {Act : Type} (h : Hyle Act) where
  special : SpecialMotion h

theorem hyle_has_special_motion {Act : Type} (h : Hyle Act) :
    Nonempty (SpecialMotion h) :=
  ⟨{ act := h.endpoint, reachesEndpoint := rfl }⟩

theorem special_motion_has_hyle
    {Act : Type} {h : Hyle Act} (_m : SpecialMotion h) :
    ∃ bearer : Hyle Act, bearer = h :=
  ⟨h, rfl⟩

theorem broad_motion_in_w15_respect_has_hyle_and_special_motion
    {Act : Type} {h : Hyle Act}
    (b : BroadMotionInSpecialRespect h) :
    Nonempty (SpecialMotion h) ∧ ∃ bearer : Hyle Act, bearer = h :=
  ⟨⟨b.special⟩, ⟨h, rfl⟩⟩

theorem special_motion_supplies_broad_motion_in_that_respect
    {Act : Type} {h : Hyle Act} (m : SpecialMotion h) :
    Nonempty (BroadMotionInSpecialRespect h) :=
  ⟨{ special := m }⟩

/-- The full W15 triadic coimplication is respect-indexed.  It does not assert
that every object satisfying an unrelated broad-motion predicate is hylian. -/
theorem w15_triadic_coimplication
    {Act : Type} (h : Hyle Act) :
    Nonempty (SpecialMotion h) ∧
    (∀ _ : SpecialMotion h,
      Nonempty (BroadMotionInSpecialRespect h)) ∧
    (∀ _ : BroadMotionInSpecialRespect h,
      ∃ bearer : Hyle Act, bearer = h) := by
  refine ⟨hyle_has_special_motion h, ?_, ?_⟩
  · intro m
    exact special_motion_supplies_broad_motion_in_that_respect m
  · intro b
    exact (broad_motion_in_w15_respect_has_hyle_and_special_motion b).2

/-- Hence the old blocker on a bare BroadMotion predicate has changed the
respect of predication and is not a countermodel to W15. -/
theorem bare_broad_motion_is_weaker_than_w15_motion :
    ∃ broad hyle : Bool → Prop,
      broad false ∧ ¬ hyle false :=
  ⟨fun _ => True, fun x => x = true, True.intro, by decide⟩

#print axioms hyle_has_special_motion
#print axioms special_motion_has_hyle
#print axioms broad_motion_in_w15_respect_has_hyle_and_special_motion
#print axioms special_motion_supplies_broad_motion_in_that_respect
#print axioms w15_triadic_coimplication
#print axioms bare_broad_motion_is_weaker_than_w15_motion

end WaslFasl.W15FullPremiseRepair
