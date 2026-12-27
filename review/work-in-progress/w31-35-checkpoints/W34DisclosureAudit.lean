namespace W34DisclosureAudit

theorem noSameDisclosureAfterEnding {appears cognition : Prop}
    (role : cognition → appears) (ending : ¬ appears) : ¬ cognition :=
  fun c => ending (role c)

theorem everyActualModalJudgmentHasImage
    {Subject : Type} (modal appears image : Subject → Prop)
    (subjectRole : ∀ s, modal s → appears s)
    (imageRole : ∀ s, appears s → image s) :
    ∀ s, modal s → image s :=
  fun s h => imageRole s (subjectRole s h)

inductive Disclosure where | past | current
def Appears : Disclosure → Prop
  | .past => False
  | .current => True
def Cognition (d : Disclosure) : Prop := Appears d
def Signifies (d r : Disclosure) : Prop :=
  d = .current ∧ r = .past
theorem currentAboutPastWhilePastEnded :
    Cognition Disclosure.current ∧
    Signifies Disclosure.current Disclosure.past ∧
    ¬ Appears Disclosure.past :=
  ⟨True.intro, ⟨rfl,rfl⟩, fun h => h⟩
theorem sameActNotCognizedAfterEnding :
    ¬ Cognition Disclosure.past :=
  noSameDisclosureAfterEnding (fun h => h) (fun h => h)

inductive Subject where | concept | external
def InCognition : Subject → Prop
  | .concept => True
  | .external => True
def Modal : Subject → Prop := InCognition
def Image : Subject → Prop := InCognition
def ExternalActual : Subject → Prop
  | .concept => False
  | .external => True
theorem allModalAppearButNotEveryReferentExists :
    (∀ s, Modal s → Image s) ∧
    (∃ s, Modal s ∧ Image s ∧ ¬ ExternalActual s) :=
  ⟨everyActualModalJudgmentHasImage Modal InCognition Image
      (fun _ h => h) (fun _ h => h),
    ⟨Subject.concept, True.intro, True.intro, fun h => h⟩⟩

end W34DisclosureAudit
#print axioms W34DisclosureAudit.noSameDisclosureAfterEnding
#print axioms W34DisclosureAudit.everyActualModalJudgmentHasImage
#print axioms W34DisclosureAudit.currentAboutPastWhilePastEnded
#print axioms W34DisclosureAudit.sameActNotCognizedAfterEnding
#print axioms W34DisclosureAudit.allModalAppearButNotEveryReferentExists
