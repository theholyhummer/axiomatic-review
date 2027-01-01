import Init
namespace HumeV4

/-- These constructors record the distinct perceptual roles actually used in the
    Humean account: present sensation, newly felt determination, lively idea.
    No assumption about an immaterial carrier enters the construction. -/
inductive Percept where
  | sensation
  | determination
  | idea
  deriving DecidableEq

def a : Percept := .sensation
def d : Percept := .determination
def b : Percept := .idea

theorem d_ne_a : d ≠ a := by decide
theorem d_ne_b : d ≠ b := by decide

/-- Complete occurrence at the constitutive rank of the actual transition,
    not a claim that its moments have identical chronological time. -/
structure TransitionReceipt (present : Percept → Prop) where
  source : present a
  target : present b

/-- A receipt for the same exercised determination, whose source and
    destination are specified, rather than a similar feeling or potential. -/
def Exercised (present : Percept → Prop) : Prop :=
  present d ∧ Nonempty (TransitionReceipt present)

def fullPresence (_ : Percept) : Prop := True

theorem actual_episode : Exercised fullPresence :=
  ⟨True.intro, ⟨⟨True.intro, True.intro⟩⟩⟩

theorem same_actual_exercise_has_source {p}
    (h : Exercised p) : p a := by
  obtain ⟨_, ⟨r⟩⟩ := h
  exact r.source

theorem same_actual_exercise_has_target {p}
    (h : Exercised p) : p b := by
  obtain ⟨_, ⟨r⟩⟩ := h
  exact r.target

theorem same_actual_exercise_cannot_be_without_source {p}
    (h : Exercised p) (hn : ¬ p a) : False :=
  hn (same_actual_exercise_has_source h)

theorem distinct_roles_do_not_certify_separation_of_exercise :
    d ≠ a ∧ Exercised fullPresence ∧
      ¬ ∃ p : Percept → Prop, Exercised p ∧ ¬ p a :=
  ⟨d_ne_a, actual_episode, fun ⟨_, hd, hna⟩ =>
    same_actual_exercise_cannot_be_without_source hd hna⟩

/- R is an arbitrary *complete* perceptual record: it may already include
   every impression, idea, copy map, compositional act, and order. Nothing
   constrains R to a pair, finite record, or a list of intrinsic properties.
   The Bool coordinate is a nonperceptual condition; it is not an appearance.
   This is a logical independence test of record-level premises, NOT a proof
   that a substance exists or that the Humean full modal axioms are all true. -/
def Free {R : Type} (_ : R × Bool) : Prop := True
def Bound {R : Type} (occurs : R → Prop) (w : R × Bool) : Prop :=
  w.2 = true ∨ ¬ occurs w.1

theorem free_lift_every_record {R : Type} (r : R) : Free (r, false) :=
  True.intro

theorem bound_lift_every_record {R : Type} (occurs : R → Prop) (r : R) :
    Bound occurs (r, true) :=
  Or.inl rfl

/-- All predicates on the entire record, including quantified predicates
    about all imaginable combinations of perceptions, retain their witnesses. -/
theorem complete_records_same_existential {R : Type} (occurs φ : R → Prop) :
    (∃ w : R × Bool, Free w ∧ φ w.1) ↔
    (∃ w : R × Bool, Bound occurs w ∧ φ w.1) := by
  constructor
  · intro ⟨w, _, hw⟩
    exact ⟨(w.1, true), bound_lift_every_record occurs w.1, hw⟩
  · intro ⟨w, _, hw⟩
    exact ⟨(w.1, false), free_lift_every_record w.1, hw⟩

theorem complete_records_same_universal {R : Type} (occurs φ : R → Prop) :
    (∀ w : R × Bool, Free w → φ w.1) ↔
    (∀ w : R × Bool, Bound occurs w → φ w.1) := by
  constructor
  · intro h w _
    exact h (w.1, false) (free_lift_every_record w.1)
  · intro h w _
    exact h (w.1, true) (bound_lift_every_record occurs w.1)

theorem free_record_without_carrier {R : Type} (r : R) :
    ∃ w : R × Bool, Free w ∧ w.1 = r ∧ w.2 = false :=
  ⟨(r,false), True.intro, rfl, rfl⟩

theorem bound_occurrence_has_carrier {R : Type} (occurs : R → Prop)
    (w : R × Bool) (hw : Bound occurs w) (hr : occurs w.1) :
    w.2 = true := by
  cases hw with
  | inl h => exact h
  | inr h => exact False.elim (h hr)

theorem no_bound_record_without_carrier {R : Type} (occurs : R → Prop)
    (r : R) (hr : occurs r) :
    ¬ ∃ w : R × Bool, Bound occurs w ∧ w.1 = r ∧ w.2 = false := by
  intro ⟨w, hw, he, hf⟩
  have h := bound_occurrence_has_carrier occurs w hw (he ▸ hr)
  cases w with
  | mk x k =>
    simp only at h hf
    cases k <;> contradiction

theorem entire_perceptual_record_does_not_fix_carrier_status
    {R : Type} (occurs : R → Prop) (r : R) (hr : occurs r) :
    (∀ φ : R → Prop,
      (∃ w : R × Bool, Free w ∧ φ w.1) ↔
      (∃ w : R × Bool, Bound occurs w ∧ φ w.1)) ∧
    (∃ w : R × Bool, Free w ∧ w.1 = r ∧ w.2 = false) ∧
    (¬ ∃ w : R × Bool, Bound occurs w ∧ w.1 = r ∧ w.2 = false) :=
  ⟨complete_records_same_existential occurs,
    free_record_without_carrier r,
    no_bound_record_without_carrier occurs r hr⟩

#print axioms d_ne_a
#print axioms d_ne_b
#print axioms actual_episode
#print axioms same_actual_exercise_has_source
#print axioms same_actual_exercise_has_target
#print axioms same_actual_exercise_cannot_be_without_source
#print axioms distinct_roles_do_not_certify_separation_of_exercise
#print axioms free_lift_every_record
#print axioms bound_lift_every_record
#print axioms complete_records_same_existential
#print axioms complete_records_same_universal
#print axioms free_record_without_carrier
#print axioms bound_occurrence_has_carrier
#print axioms no_bound_record_without_carrier
#print axioms entire_perceptual_record_does_not_fix_carrier_status
end HumeV4
