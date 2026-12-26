import Init

namespace WaslFasl.CurrentWasl16_17.ScopedAudit

/- W16 (historical W12). Q15 §1, 4–8: an appearing impossible
content is not externally fulfilled. The witness defeats the general
inference from appearing to externally obtaining. -/
theorem appearance_alone_does_not_entail_external
    {Content : Type} (appears external : Content → Prop) (x : Content)
    (visible : appears x) (notExternal : ¬ external x) :
    ¬ (∀ s, appears s → external s) := by
  intro entail
  exact notExternal (entail x visible)

/- W16, 79–84: a truth criterion belongs to the content reported.
Encoding the two polarities explicitly prevents moving from nonidentity
of appearance and exterior into the loss of every true report. -/
inductive Judgment where
  | affirms
  | denies
  deriving DecidableEq

def Matches (occurred : Bool) (j : Judgment) : Prop :=
  match j with
  | .affirms => occurred = true
  | .denies => occurred = false

theorem truthful_affirmation_reveals_affirmed
    (occurred : Bool) (truth : Matches occurred .affirms) :
    occurred = true := truth

theorem truthful_denial_reveals_denied
    (occurred : Bool) (truth : Matches occurred .denies) :
    occurred = false := truth

theorem truthful_report_has_determinate_match
    (occurred : Bool) (j : Judgment) :
    Matches occurred j →
    ((j = .affirms ∧ occurred = true) ∨
     (j = .denies ∧ occurred = false)) := by
  cases j with
  | affirms => intro truth; exact Or.inl ⟨rfl, truth⟩
  | denies => intro truth; exact Or.inr ⟨rfl, truth⟩

/- Concrete joint model: one content appears but fails externally;
a distinct content appears and obtains, permitting a truthful affirmative.
No existential-need claim or universal actual-world metaphysics is hidden. -/
theorem nonidentity_coexists_with_truthful_disclosure :
    ∃ (appears external : Bool → Bool),
      (appears false = true ∧ external false = false) ∧
      (appears true = true ∧ Matches (external true) .affirms) := by
  exact ⟨fun _ => true, id, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/- W16, 37–45: incompatibility of appearance and absence is a
restriction on the actual act in its own fixed respect. Possibility
can coexist with either of its possible actual outcomes; hence a
four-leaf exclusive partition among possibility, absence, actual
appearance, and judgment is not licensed by excluded middle alone. -/
def Possible (states : Type) (appears : states → Prop) : Prop :=
  ∃ s, appears s

theorem possible_coexists_with_actual_and_nonactual_appearance :
    ∃ (appears : Bool → Prop),
      Possible Bool appears ∧ appears true ∧ ¬ appears false := by
  refine ⟨fun s => s = true, ⟨true, rfl⟩, rfl, ?_⟩
  decide

/- W16, 42–45: four exhaustive states are licensed only by two
binary discriminations with fixed propositions. They include the
coexistence branch (possibility ∧ actuality), so they are not four
disjoint temporal stages without additional rank evidence. -/
theorem fixed_discriminations_exhaustive (P A : Prop) [Decidable P] [Decidable A] :
    (P ∧ A) ∨ (P ∧ ¬ A) ∨ (¬ P ∧ A) ∨ (¬ P ∧ ¬ A) := by
  cases Decidable.em P with
  | inl hp =>
    cases Decidable.em A with
    | inl ha => exact Or.inl ⟨hp, ha⟩
    | inr hna => exact Or.inr (Or.inl ⟨hp, hna⟩)
  | inr hnp =>
    cases Decidable.em A with
    | inl ha => exact Or.inr (Or.inr (Or.inl ⟨hnp, ha⟩))
    | inr hna => exact Or.inr (Or.inr (Or.inr ⟨hnp, hna⟩))

/- W16, 16–35: a posterior act of conceptually ascribing a mode
does not, just by that fact, rule out an independent external potency.
An external condition and a second intention have distinct carriers.
This is a scope countermodel, not an authorial metaphysical assertion. -/
theorem conceptual_lateness_compatible_with_external_potency :
    ∃ (conceptAttribution externalPotency : Bool → Prop),
      (¬ conceptAttribution false) ∧ conceptAttribution true ∧
      externalPotency false ∧ externalPotency true := by
  refine ⟨fun stage => stage = true, fun _ => True, ?_, rfl, trivial, trivial⟩
  decide

/- W17, 7–18, duties of subject and predicate from Q1, 4–9 and
10–20. Fix the actual report as independent semantic data with
three coordinates. A projection and the witness of composition
are recovered from the actual report, rather than stipulated as
five independent premises equal to the desired conjunction. -/
structure Report (Subject Predicate Respect : Type) where
  subject : Subject
  predicate : Predicate
  respect : Respect
  polarity : Judgment

def Operative {Subject Predicate Respect : Type}
    (r : Report Subject Predicate Respect)
    (s : Subject) (p : Predicate) (j : Respect) : Prop :=
  r.subject = s ∧ r.predicate = p ∧ r.respect = j

theorem operative_coordinates_exist_unique
    {Subject Predicate Respect : Type}
    (r : Report Subject Predicate Respect) :
    ∃ s : Subject, ∃ p : Predicate, ∃ j : Respect,
      Operative r s p j ∧
      (∀ s' p' j', Operative r s' p' j' → s' = s ∧ p' = p ∧ j' = j) := by
  refine ⟨r.subject, r.predicate, r.respect, ⟨rfl, rfl, rfl⟩, ?_⟩
  intro s p j h
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem no_identical_report_with_a_different_subject
    {Subject Predicate Respect : Type}
    (r : Report Subject Predicate Respect) (s s' : Subject)
    (p : Predicate) (j : Respect)
    (old : Operative r s p j) (diff : s' ≠ s) :
    ¬ Operative r s' p j := by
  intro other
  exact diff (other.1.symm.trans old.1)

theorem no_identical_report_with_a_different_predicate
    {Subject Predicate Respect : Type}
    (r : Report Subject Predicate Respect) (s : Subject)
    (p p' : Predicate) (j : Respect)
    (old : Operative r s p j) (diff : p' ≠ p) :
    ¬ Operative r s p' j := by
  intro other
  exact diff (other.2.1.symm.trans old.2.1)

theorem no_identical_report_with_a_different_respect
    {Subject Predicate Respect : Type}
    (r : Report Subject Predicate Respect) (s : Subject)
    (p : Predicate) (j j' : Respect)
    (old : Operative r s p j) (diff : j' ≠ j) :
    ¬ Operative r s p j' := by
  intro other
  exact diff (other.2.2.symm.trans old.2.2)

/- Conjoint data is an actual report. Merely receiving a pair of
coordinates without a determinate proposition is weaker than the
composition required by a completed report. -/
theorem coordinate_presence_does_not_entail_report :
    ∃ (received : Option (Bool × Bool)) (report : Option (Report Bool Bool Bool)),
      received ≠ none ∧ report = none := by
  refine ⟨some (true, false), none, ?_, rfl⟩
  decide

/- W17, 37–51: coordinate existence and uniqueness do not entail
an efficient actualizer of that determinate report. Introducing a
bare causal predicate admits both values. Constitutive requirement
is evidence for that notion only; it does not certify a causal
relation without semantic warrant. -/
theorem determinate_report_without_separate_efficient_cause :
    ∃ (report : Report Bool Bool Bool) (efficientCause : Prop),
      Operative report true false true ∧ ¬ efficientCause := by
  exact ⟨⟨true, false, true, .affirms⟩, False, ⟨rfl, rfl, rfl⟩, id⟩

/- W17, 59–65: a restriction of a description can vary while the
described object's intrinsic state stays fixed. This witnesses lack
of entailment from a description boundary into an intrinsic
ontological boundary; it is not a universal proof that an existent
cannot be intrinsically limited. -/
theorem variable_report_respect_with_invariant_intrinsic_state :
    ∃ (intrinsic descriptionRespect : Bool → Bool),
      (∀ x y, intrinsic x = intrinsic y) ∧
      descriptionRespect false ≠ descriptionRespect true := by
  refine ⟨fun _ => true, id, ?_, ?_⟩
  · intro _ _; rfl
  · decide

#print axioms appearance_alone_does_not_entail_external
#print axioms truthful_affirmation_reveals_affirmed
#print axioms truthful_denial_reveals_denied
#print axioms truthful_report_has_determinate_match
#print axioms nonidentity_coexists_with_truthful_disclosure
#print axioms possible_coexists_with_actual_and_nonactual_appearance
#print axioms fixed_discriminations_exhaustive
#print axioms conceptual_lateness_compatible_with_external_potency
#print axioms operative_coordinates_exist_unique
#print axioms no_identical_report_with_a_different_subject
#print axioms no_identical_report_with_a_different_predicate
#print axioms no_identical_report_with_a_different_respect
#print axioms coordinate_presence_does_not_entail_report
#print axioms determinate_report_without_separate_efficient_cause
#print axioms variable_report_respect_with_invariant_intrinsic_state

end WaslFasl.CurrentWasl16_17.ScopedAudit
