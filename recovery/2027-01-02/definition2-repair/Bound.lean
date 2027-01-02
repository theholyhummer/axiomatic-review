set_option warningAsError true
universe u v w
structure Act (Object : Type u) (Aspect : Type v) (Content : Type w) where
  subject : Object
  aspect : Aspect
  content : Content
-- The boundary delimits the taken content in its taken respect.
-- It does not comprise the subject's entire essence or external identity.
def Delimits {O : Type u} {J : Type v} {D : Type w}
    (a b : Act O J D) : Prop := b.aspect = a.aspect ∧ b.content = a.content
theorem actualActWithinBound {O : Type u} {J : Type v} {D : Type w}
    (a : Act O J D) : Delimits a a := ⟨rfl,rfl⟩
theorem preserveContentInAspect {O : Type u} {J : Type v} {D : Type w}
    (a b : Act O J D) (j : b.aspect = a.aspect) (d : b.content = a.content) :
    Delimits a b := ⟨j,d⟩
theorem changedContentLeavesBound {O : Type u} {J : Type v} {D : Type w}
    (a b : Act O J D) (h : b.content ≠ a.content) :
    ¬ Delimits a b := fun hb => h hb.2
theorem changedAspectLeavesBound {O : Type u} {J : Type v} {D : Type w}
    (a b : Act O J D) (h : b.aspect ≠ a.aspect) :
    ¬ Delimits a b := fun hb => h hb.1
theorem boundaryExcludesIncompatibleReplacement {O : Type u} {J : Type v} {D : Type w}
    (a b : Act O J D) (h : Delimits a b)
    (notSame : b.content ≠ a.content) : False := notSame h.2
theorem contentBoundMayHoldForDistinctSubjects :
  ∃ a b : Act Bool Unit Unit, Delimits a b ∧ a.subject ≠ b.subject := by
    refine ⟨⟨true,(),()⟩,⟨false,(),()⟩,⟨rfl,rfl⟩,?_⟩
    intro h
    cases h
theorem everyActHasBoundary {O : Type u} {J : Type v} {D : Type w}
    (a : Act O J D) :
    ∃ b : Act O J D → Prop,
      b a ∧ (∀ x, x.aspect = a.aspect → x.content = a.content → b x) ∧
      (∀ x, x.content ≠ a.content → ¬ b x) :=
    ⟨Delimits a,actualActWithinBound a, preserveContentInAspect a,changedContentLeavesBound a⟩
-- Genuine total decidability is not asserted for arbitrary contents.
#print axioms actualActWithinBound
#print axioms preserveContentInAspect
#print axioms changedContentLeavesBound
#print axioms changedAspectLeavesBound
#print axioms boundaryExcludesIncompatibleReplacement
#print axioms contentBoundMayHoldForDistinctSubjects
#print axioms everyActHasBoundary
