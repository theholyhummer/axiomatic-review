namespace ActualUseAuthorization
universe u
def A {α : Type u} (H : α → Prop) (N : α → α → Prop) (t : α) : Prop :=
  H t ∧ ∀ s, ¬N s t

inductive Path {α : Type u} (N : α → α → Prop) : α → α → Prop
| refl (t : α) : Path N t t
| append {s t v} : Path N s t → N t v → Path N s v

def B {α : Type u} (H : α → Prop) (N : α → α → Prop) (t : α) : Prop :=
  ∃ s, A H N s ∧ Path N s t

-- Q2 t5*/M8: permission proved from the fixed law and its actual
-- conditions, with no target-output premise.
theorem prior_permission_from_own_material {P C : Prop} (w : C) (valid : C → P) : P :=
  valid w

-- Q5 N*/4–5: actual right-bearing materials jointly witness a
-- lawful application; mere permission does not replace the earlier right.
theorem actual_grant_from_authorized_use {α : Type u} {H : α → Prop}
    {s t : α} {P C Work : Prop}
    (previous : H s) (permission : P) (condition : C) (performed : Work)
    (preserve : H s → P → C → Work → H t) : H t :=
  preserve previous permission condition performed

-- The permission PROPOSITION'S actual strict H is distinct from
-- permission itself. Normative authority must be separately proved.
theorem permission_proposition_right {α : Type u} {H : α → Prop}
    {p : α} {P C Act : Prop} (w : C) (valid : C → P) (presented : Act)
    (authority : P → Act → H p) : H p :=
  authority (valid w) presented

-- Exact role-complete source slots prove absence of earlier N work
-- in this actual permission judgement, not inferred from its name.
theorem permission_grant_direct {α : Type u} {H : α → Prop} {N : α → α → Prop}
    {p : α} {P C Act : Prop} {RightSlot : α → Prop}
    (w : C) (valid : C → P) (presented : Act) (authority : P → Act → H p)
    (roleComplete : ∀ s, N s p → RightSlot s)
    (noneWorks : ∀ s, ¬RightSlot s) : A H N p :=
  ⟨permission_proposition_right w valid presented authority,
    fun s n => noneWorks s (roleComplete s n)⟩

theorem sourced_origin_extends {α : Type u} {H : α → Prop} {N : α → α → Prop}
    {s t : α} (b : B H N s) (n : N s t) : B H N t := by
  rcases b with ⟨r, ar, p⟩
  exact ⟨r, ar, .append p n⟩

theorem actual_direct_permission_work_supplies_origin {α : Type u}
    {H : α → Prop} {N : α → α → Prop}
    {p t : α} {P C Act : Prop} {RightSlot : α → Prop}
    (w : C) (valid : C → P) (presented : Act) (authority : P → Act → H p)
    (roleComplete : ∀ s, N s p → RightSlot s)
    (noneWorks : ∀ s, ¬RightSlot s)
    (actualUseAsRight : N p t) : B H N t :=
  ⟨p,permission_grant_direct w valid presented authority roleComplete noneWorks,
    .append (.refl p) actualUseAsRight⟩

-- Only verified original-source receipts, not arbitrary proof of
-- same-content truth, can give rank descent in actual source order.
structure AuthReceipt {α : Type u} (H : α → Prop) (N : α → α → Prop)
    (rank : α → Nat) (t : α) where
  right : H t
  shape : (∀ s, ¬N s t) ∨ ∃ s, H s ∧ N s t ∧ rank s < rank t

theorem source_completed_from_rank_receipt {α : Type u}
    {H : α → Prop} {N : α → α → Prop} {rank : α → Nat}
    (actualAuth : ∀ t, H t → AuthReceipt H N rank t)
    (k : Nat) (t : α) (hr : H t) (r : rank t ≤ k) : B H N t := by
  induction k generalizing t with
  | zero =>
    rcases (actualAuth t hr).shape with noN | step
    · exact ⟨t,⟨hr,noN⟩,.refl t⟩
    · rcases step with ⟨s,hs,edge,lt⟩
      exact False.elim ((Nat.not_lt_zero (rank s)) (Nat.lt_of_lt_of_le lt r))
  | succ k ih =>
    rcases (actualAuth t hr).shape with noN | step
    · exact ⟨t,⟨hr,noN⟩,.refl t⟩
    · rcases step with ⟨s,hs,edge,lt⟩
      have rsmall : rank s ≤ k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt r)
      exact sourced_origin_extends (ih s hs rsmall) edge

theorem full_M8_from_source_faithful_rank_receipts {α : Type u}
    {H : α → Prop} {N : α → α → Prop} {rank : α → Nat}
    (actualAuth : ∀ t, H t → AuthReceipt H N rank t)
    (t : α) (hr : H t) : B H N t :=
  source_completed_from_rank_receipt actualAuth _ t hr (Nat.le_refl _)

theorem authorization_connection_with_ranks {α : Type u}
    {H : α → Prop} {N : α → α → Prop} {rank : α → Nat}
    (actualAuth : ∀ t, H t → AuthReceipt H N rank t)
    {p t : α} (hp : H p) (actualUse : N p t) : B H N t :=
  sourced_origin_extends (full_M8_from_source_faithful_rank_receipts actualAuth p hp) actualUse

-- The constructive selected-predecessor theorem also applies to a
-- well-founded order with arbitrary branching; no finite network or
-- bound on the number of operative right slots is required.
theorem source_completed_from_accessible_receipt {α : Type u}
    {H : α → Prop} {N : α → α → Prop} {R : α → α → Prop}
    (receipt : ∀ t, H t → (∀ s, ¬N s t) ∨ ∃ s, H s ∧ N s t ∧ R s t)
    {t : α} (acc : Acc R t) (ht : H t) : B H N t := by
  induction acc with
  | intro x _ ih =>
    rcases receipt x ht with noN | step
    · exact ⟨x,⟨ht,noN⟩,.refl x⟩
    · rcases step with ⟨s,hs,edge,desc⟩
      exact sourced_origin_extends (ih s desc hs) edge

theorem full_M8_from_wellfounded_source_receipts {α : Type u}
    {H : α → Prop} {N : α → α → Prop} {R : α → α → Prop}
    (receipt : ∀ t, H t → (∀ s, ¬N s t) ∨ ∃ s, H s ∧ N s t ∧ R s t)
    (wf : WellFounded R) (t : α) (ht : H t) : B H N t :=
  source_completed_from_accessible_receipt receipt (wf.apply t) ht

end ActualUseAuthorization

#print axioms ActualUseAuthorization.prior_permission_from_own_material
#print axioms ActualUseAuthorization.actual_grant_from_authorized_use
#print axioms ActualUseAuthorization.permission_proposition_right
#print axioms ActualUseAuthorization.permission_grant_direct
#print axioms ActualUseAuthorization.sourced_origin_extends
#print axioms ActualUseAuthorization.actual_direct_permission_work_supplies_origin
#print axioms ActualUseAuthorization.source_completed_from_rank_receipt
#print axioms ActualUseAuthorization.full_M8_from_source_faithful_rank_receipts
#print axioms ActualUseAuthorization.authorization_connection_with_ranks
#print axioms ActualUseAuthorization.source_completed_from_accessible_receipt
#print axioms ActualUseAuthorization.full_M8_from_wellfounded_source_receipts
