import Lean
set_option autoImplicit false
-- W25's author t15 and title specify the actual renewal of a determinate existence
-- as it is taken from the direction of its actuality. This model checks the
-- identity inference at that specified role, not an ontological thesis that
-- any causal event has only one effect.
structure Occurrence where
  recipient : Nat
  event : Nat
  deriving DecidableEq
theorem recipient_distinguishes_complete_renewal (a b : Occurrence)
    (h : a.recipient ≠ b.recipient) : a ≠ b := by
  intro e
  exact h (congrArg Occurrence.recipient e)
theorem same_complete_renewal_same_recipient (a b : Occurrence)
    (h : a = b) : a.recipient = b.recipient :=
  congrArg Occurrence.recipient h
def a : Occurrence := ⟨1, 3⟩
def b : Occurrence := ⟨2, 3⟩
-- Shared event is a direct counterexample to a too-strong different-causes claim.
theorem shared_event_with_distinct_subject_directed_acts :
    a.event = b.event ∧ a ≠ b := by decide
-- One event simpliciter can have multiple recipients; token role must be
-- grounded in t15, not asserted by the Lean model.
def affects (event recipient : Nat) : Bool := event == 3 && (recipient == 1 || recipient == 2)
theorem one_causal_event_multiple_recipients :
    affects 3 1 = true ∧ affects 3 2 = true := by decide
-- A collective recipient's full act and an individual's full act need not coincide
-- even if the event supplying both is shared.
def collective : Occurrence := ⟨12,3⟩
theorem aggregate_not_identical_as_recipient : collective.event = a.event ∧ collective ≠ a := by decide
-- Distinct recipient-specific acts do not entail all actual things having acts.
def motionAt (n : Nat) : Prop := n = 1 ∨ n = 2
theorem recipient_theorem_does_not_require_all_existence_moving :
    (∀ x y : Occurrence, x.recipient ≠ y.recipient → x ≠ y) ∧ ¬ (∀ n : Nat, motionAt n) := by
  constructor
  · exact recipient_distinguishes_complete_renewal
  · intro h; have hp := h 0; rcases hp with hp | hp <;> cases hp
-- Distinction by identity independent of a separate instant index.
structure ContinuousLabel where
  occurrence : Occurrence
  connected : Bool
  deriving DecidableEq
theorem labels_differ_even_when_both_connected :
    (ContinuousLabel.mk a true).connected = true ∧
    (ContinuousLabel.mk b true).connected = true ∧
    ContinuousLabel.mk a true ≠ ContinuousLabel.mk b true := by decide
-- Predicative unity independent of numerical identity.
def generalMotion (_ : Occurrence) : Bool := true
theorem unity_predicate_does_not_erase_acts :
    generalMotion a = generalMotion b ∧ a ≠ b := by decide
#print axioms recipient_distinguishes_complete_renewal
#print axioms same_complete_renewal_same_recipient
#print axioms shared_event_with_distinct_subject_directed_acts
#print axioms one_causal_event_multiple_recipients
#print axioms aggregate_not_identical_as_recipient
#print axioms recipient_theorem_does_not_require_all_existence_moving
#print axioms labels_differ_even_when_both_connected
#print axioms unity_predicate_does_not_erase_acts
