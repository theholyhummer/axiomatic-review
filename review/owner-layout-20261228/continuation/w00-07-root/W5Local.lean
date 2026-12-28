universe u v w
structure Key (S : Type u) (P : Type v) (R : Type w) where
  subject : S
  predicate : P
  respect : R

-- A single taking (the prior book's W3 t2*) independently fixes the judgment key.
theorem subject_of_same_taking {S : Type u} {P : Type v} {R : Type w}
    (a b : Key S P R) (h : a = b) : a.subject = b.subject :=
  congrArg Key.subject h

theorem different_subject_refutes_same_taking {S : Type u} {P : Type v} {R : Type w}
    (a b : Key S P R) (h : a.subject ≠ b.subject) : a ≠ b :=
  fun same => h (subject_of_same_taking a b same)

theorem same_taking_has_common_subject {S : Type u} {P : Type v} {R : Type w}
    (a b : Key S P R) (h : a = b) :
    ∃ s : S, a.subject = s ∧ b.subject = s :=
  ⟨a.subject, rfl, (subject_of_same_taking a b h).symm⟩

-- If the same bearer has actuality at the end, it cannot be the removed state
-- in the very aspect in which that state has no actuality at the end.
theorem bearer_not_removed_state {S : Type u} (presentEnd : S → Prop)
    (bearer removed : S) (hb : presentEnd bearer) (hr : ¬presentEnd removed) :
    bearer ≠ removed := by
  intro h
  cases h
  exact hr hb

theorem bearer_not_gained_state {S : Type u} (presentStart : S → Prop)
    (bearer gained : S) (hb : presentStart bearer) (hg : ¬presentStart gained) :
    bearer ≠ gained :=
  bearer_not_removed_state presentStart bearer gained hb hg

#print axioms subject_of_same_taking
#print axioms different_subject_refutes_same_taking
#print axioms same_taking_has_common_subject
#print axioms bearer_not_removed_state
#print axioms bearer_not_gained_state
