namespace W19Audit
variable {S F R : Type}
variable (Cap : S → F → R → Prop)
variable (Actual : S → F → R → Prop)
variable (Motion : S → F → R → Prop)
variable (Appearance : S → F → R → Prop)

-- The following locks abstract the original book's local claims:
-- t6 / m5: a retained receiver has specific receptive capacity.
-- Definition 3, steps 3, 6, 8: actual motion is first actual
-- perfection in the receptive subject, not terminal acquisition.
-- t12*: origin of motion is standing capacity directed to transition.
def Origin (s : S) (r : R) : Prop := ∃ f, Cap s f r
def Receiver (s : S) (r : R) : Prop := ∃ f, Cap s f r

theorem motion_specific
    (lock : ∀ s f r, Motion s f r → Cap s f r)
    {s : S} {f : F} {r : R} (h : Motion s f r) :
    Cap s f r := lock s f r h

theorem terminal_excludes_running
    (incompat : ∀ s f r, Actual s f r → ¬ Motion s f r)
    {s : S} {f : F} {r : R} (h : Actual s f r) :
    ¬ Motion s f r := incompat s f r h

theorem origin_retained {s : S} {r : R}
    (receptive : Receiver Cap s r) : Origin Cap s r := receptive

theorem origin_removal_conflict {s : S} {r : R}
    (receptive : Receiver Cap s r) (removed : ¬ Origin Cap s r) : False :=
  removed (origin_retained Cap receptive)

theorem origin_at_each_retained_rank (s : S)
    (retained : ∀ r, Receiver Cap s r) :
    ∀ r, Origin Cap s r :=
  fun r => origin_retained Cap (retained r)

theorem specific_end_with_other_origin
    {s : S} {f : F} {r : R}
    (endLock : Actual s f r → ¬ Cap s f r)
    (ended : Actual s f r) (retained : Receiver Cap s r) :
    (¬ Cap s f r) ∧ ∃ g, g ≠ f ∧ Cap s g r := by
  have noThat := endLock ended
  refine ⟨noThat, ?_⟩
  obtain ⟨g, hg⟩ := retained
  refine ⟨g, ?_, hg⟩
  intro eq
  subst g
  exact noThat hg

theorem opposite_preparations_impossible {P : Prop}
    (first : ¬ P) (second : ¬ ¬ P) : False := second first

-- Countermodel to the unconditional appearance inference. This disproves
-- the entailment from THESE LOCAL premises, not the author's metaphysics.
def unitCap (_ : Unit) (_ : Unit) (_ : Unit) : Prop := True
def unitAppearance (_ : Unit) (_ : Unit) (_ : Unit) : Prop := False
def unitMotion (_ : Unit) (_ : Unit) (_ : Unit) : Prop := False

theorem no_appearance_inference :
    (∀ s r, Receiver unitCap s r) ∧
    ¬ (∀ s r, ∃ f, unitAppearance s f r) := by
  refine ⟨?_, ?_⟩
  · intro s r
    exact ⟨(), True.intro⟩
  · intro h
    obtain ⟨_, absurd⟩ := h () ()
    exact absurd

theorem no_actual_motion_from_origin :
    (∀ s r, Origin unitCap s r) ∧
    ¬ (∀ s r, ∃ f, unitMotion s f r) := by
  refine ⟨?_, ?_⟩
  · intro s r
    exact ⟨(), True.intro⟩
  · intro h
    obtain ⟨_, absurd⟩ := h () ()
    exact absurd

#print axioms motion_specific
#print axioms terminal_excludes_running
#print axioms origin_retained
#print axioms origin_removal_conflict
#print axioms origin_at_each_retained_rank
#print axioms specific_end_with_other_origin
#print axioms opposite_preparations_impossible
#print axioms no_appearance_inference
#print axioms no_actual_motion_from_origin
end W19Audit
