namespace FirstAcceptanceBridge
variable {N : Type} (Edge : N → N → Prop)
inductive Path : N → N → Prop where
  | refl (x : N) : Path x x
  | step {r a b : N} : Path r a → Edge a b → Path r b

theorem rootRetainsAcceptance
    (Receives : N → Prop)
    (transferRole : ∀ x y, Edge x y → Receives y → Receives x)
    {r n : N} (p : Path Edge r n) (hn : Receives n) : Receives r := by
  induction p with
  | refl => exact hn
  | step p e ih => exact ih (transferRole _ _ e hn)

theorem firstReceiverFromRootedCompletePath
    (Receives Root : N → Prop)
    (transferRole : ∀ x y, Edge x y → Receives y → Receives x)
    (grounded : ∀ n, Receives n → ∃ r, Root r ∧ Path Edge r n)
    (n : N) (hn : Receives n) : ∃ r, Root r ∧ Receives r := by
  obtain ⟨r, hr, p⟩ := grounded n hn
  exact ⟨r,hr,rootRetainsAcceptance Edge Receives transferRole p hn⟩

inductive E where | substance | direct | effect
def EGround : E → E → Prop
  | .substance, .direct => True
  | .direct, .effect => True
  | _, _ => False
def EReceives : E → Prop
  | .direct => True
  | _ => False
def ERoot : E → Prop
  | .substance => True
  | _ => False
theorem terminalPathOfDirectReceiver :
    EReceives E.direct ∧ ERoot E.substance ∧
    Path EGround E.substance E.direct :=
  ⟨True.intro,True.intro,Path.step (Path.refl _) True.intro⟩
theorem terminalNeedNotShareDirectReception :
    ¬ EReceives E.substance := fun h => h
theorem terminalReceptionTransferIsExtraCondition :
    ¬ (∀ x y, EGround x y → EReceives y → EReceives x) :=
  fun h => h E.substance E.direct True.intro True.intro
theorem noSelfGround : ∀ x, ¬ EGround x x := by
  intro x h
  cases x <;> exact h
end FirstAcceptanceBridge
#print axioms FirstAcceptanceBridge.rootRetainsAcceptance
#print axioms FirstAcceptanceBridge.firstReceiverFromRootedCompletePath
#print axioms FirstAcceptanceBridge.terminalPathOfDirectReceiver
#print axioms FirstAcceptanceBridge.terminalNeedNotShareDirectReception
#print axioms FirstAcceptanceBridge.terminalReceptionTransferIsExtraCondition
#print axioms FirstAcceptanceBridge.noSelfGround
