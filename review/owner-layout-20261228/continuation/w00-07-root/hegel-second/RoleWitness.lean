-- Distinct moments and same abstract content do not entail total identity.
inductive Moment | a | b deriving DecidableEq
def content (_ : Moment) : Unit := ()
theorem role_difference_content_equality : Moment.a ≠ Moment.b ∧ content .a = content .b :=
  ⟨fun h => Moment.noConfusion h, rfl⟩
-- Completeness of an assigned ordering supplies no entailment of the proposed transition guarantee.
structure Arrangement where
  present : Moment → Prop
  intrinsicTransition : Prop

def complete (a : Arrangement) := ∀ m, a.present m

def intrinsic : Arrangement := ⟨fun _ => True, True⟩
def assigned : Arrangement := ⟨fun _ => True, False⟩
theorem both_complete : complete intrinsic ∧ complete assigned := ⟨fun _ => True.intro, fun _ => True.intro⟩
theorem different_transition : intrinsic.intrinsicTransition ∧ ¬assigned.intrinsicTransition := ⟨True.intro, id⟩
theorem completeness_not_transition : ¬ (∀ a : Arrangement, complete a → a.intrinsicTransition) :=
  fun h => h assigned (fun _ => True.intro)
-- Same-respect absence and affirmation of an operative role contradict directly;
-- no denial of co-constitutive non-temporal relations is needed.
theorem role_absence_no_same_role (operative : Prop) (h : ¬operative) : ¬operative := h
#print axioms role_difference_content_equality
#print axioms both_complete
#print axioms different_transition
#print axioms completeness_not_transition
#print axioms role_absence_no_same_role
