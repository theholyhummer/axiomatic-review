/- Rel is the same-bab/same-aspect constitutive dependency, oriented source -> dependent.
   This file validates the precise relational lemma. It does not establish the
   correspondence between this Rel and unrestricted material implication. -/
universe u
def Str {α : Type u} (r : α → α → Prop) (a b : α) : Prop := r a b ∧ ¬ r b a

theorem strictThenWeak {α : Type u} {r : α → α → Prop}
    (tr : ∀ a b c, r a b → r b c → r a c)
    {a b c} (hab : Str r a b) (hbc : r b c) :
    Str r a c := by
  constructor
  · exact tr a b c hab.1 hbc
  · intro hca
    exact hab.2 (tr b c a hbc hca)

theorem weakThenStrict {α : Type u} {r : α → α → Prop}
    (tr : ∀ a b c, r a b → r b c → r a c)
    {a b c} (hab : r a b) (hbc : Str r b c) :
    Str r a c := by
  constructor
  · exact tr a b c hab hbc.1
  · intro hca
    exact hbc.2 (tr c a b hca hab)

theorem strictIrrefl {α : Type u} {r : α → α → Prop} (a : α) :
    ¬ Str r a a := by
  intro h
  exact h.2 h.1

theorem purityFailsFromOneWorkingCondition {α : Type u}
    {r : α → α → Prop}
    (tr : ∀ a b c, r a b → r b c → r a c)
    {valid exercise : α}
    (pureForward : r valid exercise)
    (pureNoReturn : ¬ r exercise valid)
    (reverseOrdinaryDependency : r exercise valid) : False :=
  strictIrrefl valid
    (strictThenWeak tr ⟨pureForward,pureNoReturn⟩ reverseOrdinaryDependency)

-- A material coextension (with exact forward constitution) can occur and
-- still not establish any reverse constitutive source.
def g : Bool → Bool → Prop := fun a b => a = false ∧ b = true
def truthProfile (w : Bool) (_ : Bool) : Prop := w = true

theorem bothMaterialsAgree (w : Bool) :
    truthProfile w false ↔ truthProfile w true := Iff.rfl

theorem actualApplication : truthProfile true true := rfl

theorem pureOneWay : Str g false true := by
  constructor
  · exact ⟨rfl,rfl⟩
  · intro h
    exact Bool.noConfusion h.1

theorem oneWayTrans : ∀ a b c, g a b → g b c → g a c := by
  intro a b c h k
  exact ⟨h.1,k.2⟩

-- A raw actual act can ground validity, yet the valid qualification of the
-- practice may be downstream. It is illegitimate to identify raw act with
-- actual qualified practice by merely renaming the source.
inductive Item | raw | validity | qualified
def h : Item → Item → Prop
  | .raw, .validity => True
  | .raw, .qualified => True
  | .validity, .qualified => True
  | _, _ => False

theorem rawGrounds : h .raw .validity := True.intro
theorem qualifiedDepends : Str h .validity .qualified :=
  ⟨True.intro, fun q => q⟩

theorem rawIsNotQualified : ¬ h .qualified .validity := fun q => q

theorem hTrans : ∀ a b c, h a b → h b c → h a c := by
  intro a b c
  intro hab hbc
  cases a <;> cases b <;> cases c <;> first | exact hab.elim | exact hbc.elim | exact True.intro

#print axioms strictThenWeak
#print axioms weakThenStrict
#print axioms strictIrrefl
#print axioms purityFailsFromOneWorkingCondition
#print axioms bothMaterialsAgree
#print axioms actualApplication
#print axioms pureOneWay
#print axioms oneWayTrans
#print axioms rawGrounds
#print axioms qualifiedDepends
#print axioms rawIsNotQualified
#print axioms hTrans
