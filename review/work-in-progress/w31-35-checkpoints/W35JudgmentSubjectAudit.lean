namespace W35JudgmentSubjectAudit
variable {Subject : Type}
theorem actualReportRefutesUniversalNoSubject
    (report : Subject → Prop) (isSubject : Subject → Prop)
    (s : Subject) (role : ∀ x, report x → isSubject x)
    (actual : report s) : ¬ (∀ x, ¬ isSubject x) :=
  fun no => no s (role s actual)
theorem reportOnFluxRefutesNoPredication
    (report predicate : Subject → Prop)
    (flux : Subject) (role : ∀ x, report x → predicate x)
    (actual : report flux) : ¬ ¬ predicate flux :=
  fun no => no (role flux actual)
theorem acceptiveConditionPreservedWithAnyOtherRole
    {appearance acceptance other : Prop}
    (necessity : appearance → acceptance) (actual : appearance)
    (_other : other) : acceptance := necessity actual
end W35JudgmentSubjectAudit
#print axioms W35JudgmentSubjectAudit.actualReportRefutesUniversalNoSubject
#print axioms W35JudgmentSubjectAudit.reportOnFluxRefutesNoPredication
#print axioms W35JudgmentSubjectAudit.acceptiveConditionPreservedWithAnyOtherRole
