-- Scope: logical skeletons, neither metaphysical capacity nor actual cognition inferred.
def Capacity (A : Type) (S : A → Prop) := ∃ a, S a
theorem capacity_not_totalLoss {A : Type} {S : A → Prop}
    (cap : Capacity A S) : ¬ (∀ a, ¬ S a) := by
  intro loss
  obtain ⟨a, h⟩ := cap
  exact loss a h
theorem determinate_not_acquired {A : Type} {S Actual : A → Prop}
    (incomp : ∀ a, S a → ¬ Actual a) {a : A} (s : S a) : ¬ Actual a :=
  incomp a s
theorem other_capacity_after_act {A : Type} {S Actual : A → Prop}
    (cap : Capacity A S) (incomp : ∀ a, S a → ¬ Actual a)
    {a : A} (ha : Actual a) : ∃ b, S b ∧ b ≠ a := by
  obtain ⟨b, hb⟩ := cap
  refine ⟨b, hb, ?_⟩
  intro eq
  exact incomp b hb (eq.symm ▸ ha)
-- Capacity for one act, no cognition at that rank. The target is well defined.
def S (_ : Unit) : Prop := True
def Actual (_ : Unit) : Prop := False
def Cognition (_ : Unit) : Prop := False
def Motion (_ : Unit) : Prop := False
theorem separation_model : Capacity Unit S ∧
    (∀ a, S a → ¬ Actual a) ∧ ¬ (∃ a, Cognition a) ∧
    ¬ (∃ a, Motion a) := by
  refine ⟨⟨(), True.intro⟩, ?_, ?_, ?_⟩
  · intro a _ h; exact h
  · intro h; exact h.elim (fun _ x => x)
  · intro h; exact h.elim (fun _ x => x)
-- Persistent capacity in the same two ranks does not force a realized transition.
theorem persistence_not_succession :
    (∀ (_ : Bool), Capacity Unit S) ∧
    ¬ (∃ (_ : Bool), ∃ a, Actual a) := by
  refine ⟨fun _ => ⟨(), True.intro⟩, ?_⟩
  intro h
  exact h.elim (fun _ x => x.elim (fun _ y => y))
#print axioms capacity_not_totalLoss
#print axioms determinate_not_acquired
#print axioms other_capacity_after_act
#print axioms separation_model
#print axioms persistence_not_succession
def Accessible (_ _ : Bool) : Prop := True
def CogAt (_ : Bool) (_ : Unit) : Prop := False
def MayAppear (r : Bool) (a : Unit) : Prop :=
  ∃ s : Bool, Accessible r s ∧ CogAt s a
theorem modal_appearance_independent :
    (∀ _r : Bool, Capacity Unit S) ∧
    (∀ r : Bool, ¬ ∃ a : Unit, MayAppear r a) := by
  refine ⟨fun _ => ⟨(), True.intro⟩, ?_⟩
  intro _ h
  obtain ⟨_, _, _, hfalse⟩ := h
  exact hfalse
#print axioms modal_appearance_independent
