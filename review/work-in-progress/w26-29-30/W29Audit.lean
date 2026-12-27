namespace W29Audit
inductive Form where | f | g deriving DecidableEq
inductive Stage where | before | after deriving DecidableEq
def attained : Stage → Form → Prop
| .before, _ => False
| .after, .f => True
| .after, .g => False
def ready : Stage → Form → Prop
| .before, _ => True
| .after, _ => False
theorem readiness_exclusion : ∀ t f, ready t f → ¬ attained t f := by
  intro t f h
  cases t with
  | before => intro h' ; exact h'
  | after => exact False.elim h
theorem prior_universal_acceptance_and_total_loss :
    (∀ f, ready .before f) ∧ attained .after .f ∧ ¬ (∃ f, ready .after f) := by
  refine ⟨?_, True.intro, ?_⟩
  · intro f ; exact True.intro
  · intro h ; exact h.elim (fun _ hf => hf)
theorem one_fixed_subject_can_lose_capacity :
    ∃ s : Unit, (∀ f, ready .before f) ∧ attained .after .f ∧ ¬ (∃ f, ready .after f) :=
  ⟨(),prior_universal_acceptance_and_total_loss⟩
theorem preserve_essential_capacity {S : Type}
    (firstMatter : S → Stage → Prop) (generalCap : S → Stage → Prop)
    (ess : ∀ s t, firstMatter s t → generalCap s t)
    (s : S) (persist : firstMatter s .after) : generalCap s .after :=
  ess s .after persist
def continuedReady : Stage → Form → Prop
| .before, _ => True
| .after, .f => False
| .after, .g => True
theorem particular_loss_with_general_capacity :
    ¬ continuedReady .after .f ∧ continuedReady .after .g :=
  ⟨fun h => h,True.intro⟩
def sameReceptiveSubject : Unit := ()
def incoming : Form → Form := id
theorem varying_output_same_subject :
    ∃ s : Unit, incoming .f ≠ incoming .g := by
  refine ⟨sameReceptiveSubject, ?_⟩
  intro h
  cases h
#print axioms readiness_exclusion
#print axioms prior_universal_acceptance_and_total_loss
#print axioms one_fixed_subject_can_lose_capacity
#print axioms preserve_essential_capacity
#print axioms particular_loss_with_general_capacity
#print axioms varying_output_same_subject
end W29Audit