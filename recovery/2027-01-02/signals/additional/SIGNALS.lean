set_option warningAsError true
universe u
inductive PredWorld (A : Type u) where
| matches : (A → Bool) → PredWorld A
| fails : (A → Bool) → PredWorld A
def reports {A : Type u} : PredWorld A → A → Bool
| .matches s => s
| .fails s => s
def fits {A : Type u} : PredWorld A → Bool
| .matches _ => true
| .fails _ => false
theorem arbitraryGroupPreserved {A : Type u} (s : A → Bool) :
  ∀ a, reports (.matches s) a = reports (.fails s) a := fun _ => rfl
theorem noAggregateDecision {A : Type u} (aggregate : (A → Bool) → Bool) (s : A → Bool) :
  ¬∀ w : PredWorld A, aggregate (reports w) = fits w := by
  intro h
  have a : aggregate s = true := h (.matches s)
  have b : aggregate s = false := h (.fails s)
  cases a.symm.trans b
theorem unanimityPreserved {A : Type u} :
  (∀ a : A, reports (.matches fun _ => true) a = true) ∧
  (∀ a : A, reports (.fails fun _ => true) a = true) := ⟨fun _ => rfl,fun _ => rfl⟩
def Clear {I : Type u} (blocked : I → Prop) := ∀ i, ¬ blocked i
def occurs {I : Type u} (blocked : I → Prop) (support : Prop) := Clear blocked ∧ support
theorem eachBlockerCondition {I : Type u} {blocked : I → Prop} {support : Prop}
  (h : occurs blocked support) (i : I) : ¬blocked i := h.1 i
theorem allClearButNoAction {I : Type u} :
  Clear (fun _ : I => False) ∧ ¬occurs (fun _ : I => False) False :=
  ⟨fun _ h => h,fun h => h.2⟩
theorem allClearWithAction {I : Type u} :
  Clear (fun _ : I => False) ∧ occurs (fun _ : I => False) True :=
  ⟨fun _ h => h,⟨fun _ h => h,True.intro⟩⟩
theorem sufficientWithSupport {I : Type u} {blocked : I → Prop} {support : Prop} :
  Clear blocked → support → occurs blocked support := fun h s => ⟨h,s⟩
theorem lossByBlocker {I : Type u} {blocked : I → Prop} {support : Prop}
  (i : I) (h : blocked i) : ¬ occurs blocked support := fun a => a.1 i h
#print axioms arbitraryGroupPreserved
#print axioms noAggregateDecision
#print axioms unanimityPreserved
#print axioms eachBlockerCondition
#print axioms allClearButNoAction
#print axioms allClearWithAction
#print axioms sufficientWithSupport
#print axioms lossByBlocker
