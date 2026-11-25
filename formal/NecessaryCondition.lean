namespace WaslFasl.NecessaryCondition

def Entails {Case : Type} (antecedent consequent : Case → Prop) : Prop :=
  ∀ c, antecedent c → consequent c

theorem withdrawal {Case : Type} {condition conditioned : Case → Prop}
    (necessity : Entails conditioned condition) (c : Case) :
    ¬ condition c → ¬ conditioned c :=
  fun absent holds => absent (necessity c holds)

theorem necessity_does_not_supply_sufficiency :
    ∃ condition conditioned : Bool → Prop,
      Entails conditioned condition ∧ ¬ Entails condition conditioned := by
  refine ⟨fun _ => True, fun c => c = true, ?_, ?_⟩
  · intro _ _
    exact True.intro
  · intro converse
    exact Bool.noConfusion (converse false True.intro)

theorem necessity_is_compatible_with_sufficiency :
    ∃ condition conditioned : Bool → Prop,
      Entails conditioned condition ∧ Entails condition conditioned := by
  refine ⟨fun c => c = true, fun c => true = c, ?_, ?_⟩
  · intro _ holds
    exact holds.symm
  · intro _ holds
    exact holds.symm

#print axioms withdrawal
#print axioms necessity_does_not_supply_sufficiency
#print axioms necessity_is_compatible_with_sufficiency

end WaslFasl.NecessaryCondition
