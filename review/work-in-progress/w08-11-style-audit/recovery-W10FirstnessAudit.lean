namespace W10FirstnessAudit
variable {A : Type}
variable (Receives : A → Prop)
variable (Prior : A → A → Prop)

-- Prior p q: p is prior to q in the alleged SAME receptive
-- subjecthood direction, not an arbitrary efficient cause.
inductive Reach : A → A → Prop where
  | self (a : A) : Reach a a
  | step {p q e : A} : Prior p q → Reach q e → Reach p e

def Origin (p : A) : Prop := ∀ q, ¬ Prior q p

theorem receiver_at_ancestor
    (roleLock : ∀ p q, Prior p q → Receives q → Receives p)
    {p e : A} (route : Reach Prior p e) (endReceives : Receives e) :
    Receives p := by
  induction route with
  | self a => exact endReceives
  | step hpq hqe ih =>
    exact roleLock _ _ hpq (ih endReceives)

theorem first_receptive_from_closed_certificate
    (roleLock : ∀ p q, Prior p q → Receives q → Receives p)
    (e : A) (endReceives : Receives e)
    (q9Witness : ∃ p, Origin Prior p ∧ Reach Prior p e) :
    ∃ p, Receives p ∧ Origin Prior p := by
  obtain ⟨p, root, route⟩ := q9Witness
  exact ⟨p, receiver_at_ancestor Receives Prior roleLock route endReceives, root⟩

-- This is the strongest local inference once BOTH independent
-- witness obligations are supplied. Do not read the hypotheses as
-- axioms certified by the checker or as conclusions already proved.

def infinitePrior (p q : Nat) : Prop := q < p
def everyReceiver (_ : Nat) : Prop := True

theorem actual_reception_no_cycle_no_origin :
    everyReceiver 0 ∧
    (∀ p, ¬ infinitePrior p p) ∧
    (∀ p q, infinitePrior p q → everyReceiver q → everyReceiver p) ∧
    ¬ (∃ p, Origin infinitePrior p) := by
  refine ⟨True.intro, ?_, ?_, ?_⟩
  · intro p; exact Nat.lt_irrefl p
  · intro p q hp hq; exact True.intro
  · intro h
    obtain ⟨p, root⟩ := h
    exact root (p+1) (Nat.lt_succ_self p)

-- Q5's existence of a differentiating predicate is compatible with
-- primitive numerical distinction; it does not establish qualitative
-- individuation as the only source of difference.
def sameCapacity (_ : Bool) (_ : Nat) : Prop := True
theorem same_form_scope_and_two_bearers :
    (∀ a b f, sameCapacity a f ↔ sameCapacity b f) ∧
    (∀ a b : Bool, a ≠ b → ∃ P : Bool → Prop, P a ∧ ¬ P b) ∧
    (∃ a b : Bool, a ≠ b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b f; exact Iff.rfl
  · intro a b neq
    refine ⟨fun x => x = a, rfl, ?_⟩
    intro h
    exact neq h.symm
  · exact ⟨false, true, Bool.noConfusion⟩

-- Primitive specific capacity is compatible with no attained form
-- and an ungrounded single bearer; universal reception needs the
-- independent W11 argument.
def limitedCapacity (_ : Unit) (f : Nat) : Prop := f = 0
def attained (_ : Unit) (_ : Nat) : Prop := False
theorem receptive_without_all_forms :
    (∃ f, limitedCapacity () f) ∧
    (∀ f, ¬ attained () f) ∧
    ¬ (∀ f, limitedCapacity () f) := by
  refine ⟨⟨0, rfl⟩, ?_, ?_⟩
  · intro f h; exact h
  · intro h; exact Nat.noConfusion (h 1)

-- W13's downstream same-subject inference if W12's uniqueness
-- really has been established in the same domain (not merely
-- uniqueness of each stage's description):
theorem one_bearer_through_all_stages
    {T S : Type} (At : T → S → Prop) (t0 : T)
    (existsEach : ∀ t, ∃ s, At t s)
    (globalUnique : ∀ t u s r, At t s → At u r → s = r) :
    ∃ s, ∀ t, At t s := by
  obtain ⟨s, hs⟩ := existsEach t0
  refine ⟨s, ?_⟩
  intro t
  obtain ⟨r, hr⟩ := existsEach t
  have same := globalUnique t t0 r s hr hs
  simpa [same] using hr

#print axioms receiver_at_ancestor
#print axioms first_receptive_from_closed_certificate
#print axioms actual_reception_no_cycle_no_origin
#print axioms same_form_scope_and_two_bearers
#print axioms receptive_without_all_forms
#print axioms one_bearer_through_all_stages
end W10FirstnessAudit
