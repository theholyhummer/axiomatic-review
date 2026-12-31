namespace GuardedActualReceipt
universe u v w
def A {α : Type u} (H : α → Prop) (N : α → α → Prop) (t : α) : Prop :=
  H t ∧ ∀ s, ¬N s t

inductive Path {α : Type u} (N : α → α → Prop) : α → α → Prop
| refl (t : α) : Path N t t
| append {s t e} : Path N s t → N t e → Path N s e

def B {α : Type u} (H : α → Prop) (N : α → α → Prop) (t : α) : Prop :=
  ∃ s, A H N s ∧ Path N s t

-- Every observed local original application in an open trace has
-- CONDITIONAL authority and source-role if its actual earlier right
-- is supplied. This is not already an actual source receipt.
structure OpenReceipt {α : Type u} (H : α → Prop) (N : α → α → Prop)
    (node : Nat → α) where
  conditional : ∀ n, H (node (n+1)) → H (node n)
  sourceWhenSupplied : ∀ n, H (node (n+1)) → H (node n) → N (node (n+1)) (node n)

-- Finite inspection of arbitrary length is productive, but the
-- resulting proof explicitly retains the actual frontier right.
theorem productive_open_prefix {α : Type u} {H : α → Prop} {N : α → α → Prop}
    {node : Nat → α} (g : OpenReceipt H N node)
    (depth n : Nat) (frontier : H (node (n+depth))) :
    H (node n) ∧ Path N (node (n+depth)) (node n) := by
  induction depth generalizing n with
  | zero => exact ⟨frontier,.refl _⟩
  | succ d ih =>
    have eq : n+1+d = n+(d+1) := (Nat.succ_add n d).trans (Nat.add_succ n d).symm
    have frontier' : H (node (n+1+d)) := eq.symm ▸ frontier
    obtain ⟨hs, p⟩ := ih (n+1) frontier'
    have ht := g.conditional n hs
    have path : Path N (node (n+(d+1))) (node (n+1)) :=
      (congrArg node eq) ▸ p
    exact ⟨ht,.append path (g.sourceWhenSupplied n hs ht)⟩

-- If a finite inspected frontier itself carries a positive actual
-- direct grant, that genuine original right is connected.
theorem actual_direct_frontier_origin {α : Type u} {H : α → Prop}
    {N : α → α → Prop} {node : Nat → α} (g : OpenReceipt H N node)
    (depth n : Nat) (a : A H N (node (n+depth))) : B H N (node n) :=
  ⟨node (n+depth),a,(productive_open_prefix g depth n a.1).2⟩

-- General proof-relevant finite observations are coherent views of
-- one exact history. Their data type does not itself imply H.
structure GuardedObservations (Obs : Nat → Type v) (Prefix : Nat → Type w) where
  prefixData : (depth : Nat) → Prefix depth
  view : ∀ depth n, n < depth → Prefix depth → Obs n
  sameView : ∀ n d e (hd : n < d) (he : n < e),
    view d n hd (prefixData d) = view e n he (prefixData e)

def actualView {Obs : Nat → Type v} {Prefix : Nat → Type w}
    (g : GuardedObservations Obs Prefix) (n : Nat) : Obs n :=
  g.view (n+1) n (Nat.lt_succ_self n) (g.prefixData (n+1))

theorem any_view_is_original {Obs : Nat → Type v} {Prefix : Nat → Type w}
    (g : GuardedObservations Obs Prefix) (n d : Nat) (hd : n < d) :
    g.view d n hd (g.prefixData d) = actualView g n :=
  g.sameView n d (n+1) hd (Nat.lt_succ_self n)

-- Independent normative soundness must take inspected pair data
-- explicitly. The theorem exhibits the exact nonhypothetical inputs.
theorem actual_all_from_joint_observation_soundness {α : Type u}
    {H : α → Prop} {N : α → α → Prop} {node : Nat → α}
    {Obs : Nat → Type v} {Prefix : Nat → Type w}
    (g : GuardedObservations Obs Prefix)
    {EntireContextAdmitted : GuardedObservations Obs Prefix → Prop}
    (wholeAdmission : EntireContextAdmitted g)
    {Joint : ∀ n, Obs n → Obs (n+1) → Prop}
    (jointVerified : ∀ n d (hd : n < d) (he : n+1 < d),
      Joint n (g.view d n hd (g.prefixData d)) (g.view d (n+1) he (g.prefixData d)))
    (soundPair : ∀ n (a : Obs n) (b : Obs (n+1)),
       a = actualView g n → b = actualView g (n+1) →
       EntireContextAdmitted g → Joint n a b →
       H (node n) ∧ H (node (n+1)) ∧ N (node (n+1)) (node n)) :
    ∀ n, H (node n) ∧ H (node (n+1)) ∧ N (node (n+1)) (node n) := by
  intro n
  let d := n+2
  have hd : n < d := Nat.lt_trans (Nat.lt_succ_self n) (Nat.lt_succ_self (n+1))
  have he : n+1 < d := Nat.lt_succ_self (n+1)
  let a := g.view d n hd (g.prefixData d)
  let b := g.view d (n+1) he (g.prefixData d)
  have sa := any_view_is_original g n d hd
  have sb := any_view_is_original g (n+1) d he
  exact soundPair n a b sa sb wholeAdmission (jointVerified n d hd he)

-- A coherent actual certificate for factual status need not be
-- part of the original grant. This positive theorem instead states
-- the case in which a whole certificate really GIVES an original H.
theorem independent_whole_grant_direct {α : Type u} {H : α → Prop} {N : α → α → Prop}
    {t : α} {WholeMat Work Joint : Prop} {RightSlot : α → Prop}
    (w : WholeMat) (actualWork : Work) (jointPermission : Joint)
    (normativeGrant : WholeMat → Work → Joint → H t)
    (roleComplete : ∀ s, N s t → RightSlot s)
    (noPriorRights : ∀ s, ¬RightSlot s) : A H N t :=
  ⟨normativeGrant w actualWork jointPermission,
    fun s e => noPriorRights s (roleComplete s e)⟩

theorem actual_whole_certificate_used_as_right_supplies_root {α : Type u}
    {H : α → Prop} {N : α → α → Prop} {s t : α}
    (a : A H N s) (e : N s t) : B H N t :=
  ⟨s,a,.append (.refl s) e⟩

end GuardedActualReceipt

#print axioms GuardedActualReceipt.productive_open_prefix
#print axioms GuardedActualReceipt.actual_direct_frontier_origin
#print axioms GuardedActualReceipt.any_view_is_original
#print axioms GuardedActualReceipt.actual_all_from_joint_observation_soundness
#print axioms GuardedActualReceipt.independent_whole_grant_direct
#print axioms GuardedActualReceipt.actual_whole_certificate_used_as_right_supplies_root
