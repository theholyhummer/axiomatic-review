namespace W28ActorTitleBranch
theorem acceptanceCannotRequireActualTitleOfItsOwnIncomingAct
    {A F T : Prop}
    (acceptance : A)
    (notYet : A → ¬ F)
    (actualTitle : T → F) : ¬ (A → T) :=
  fun requires => notYet acceptance (actualTitle (requires acceptance))

inductive Act where | prepares | incoming
def Realized : Act → Prop | .prepares => True | .incoming => False
def ActualActorOf (act : Act) : Prop := Realized act
def Readiness : Prop := True
def ActorExists : Prop := True
def PreparationCausesReadiness : Prop := True
theorem distinctPriorActCompatibleWithReadiness :
    ActorExists ∧ PreparationCausesReadiness ∧ Readiness ∧
    ActualActorOf Act.prepares ∧ ¬ ActualActorOf Act.incoming :=
  ⟨True.intro, True.intro, True.intro, True.intro, fun h => h⟩
end W28ActorTitleBranch
#print axioms W28ActorTitleBranch.acceptanceCannotRequireActualTitleOfItsOwnIncomingAct
#print axioms W28ActorTitleBranch.distinctPriorActCompatibleWithReadiness
