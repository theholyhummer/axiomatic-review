import Init
namespace MinimalField
universe u v
variable {J : Type u}
structure Network (J : Type u) where
  H : J → Prop
  E : J → J → Prop
  actualEdge : ∀ i j, E i j → H i ∧ H j
  classify : ∀ j, H j → (∀ i, ¬ E i j) ∨ ∃ i, E i j
variable (N : Network J)
def Origin (j : J) : Prop := N.H j ∧ ∀ i, ¬ N.E i j
inductive Path : J → J → Prop
| refl : (j : J) → Path j j
| tail {i j k : J} : Path i j → N.E j k → Path i k

def B (t : J) : Prop := ∃ i, Origin N i ∧ Path N i t

theorem pathJoin {a b c : J} (p : Path N a b) (q : Path N b c) : Path N a c := by
  induction q with
  | refl => exact p
  | tail _ e ih => exact Path.tail ih e

theorem rootCarries {i t : J} (h : B N i) (p : Path N i t) : B N t := by
  rcases h with ⟨r,a,q⟩
  exact ⟨r,a,pathJoin N q p⟩

def PresDirect (w : J → Prop) : Prop := ∀ i, Origin N i → w i

def PresTransfer (w : J → Prop) : Prop :=
  ∀ j, (∃ i,N.E i j) → (∀ i,N.E i j → w i) → w j

theorem BPresDirect : PresDirect N (B N) := fun i a => ⟨i,a,Path.refl i⟩

theorem BPresTransfer : PresTransfer N (B N) := by
  intro j ne all
  rcases ne with ⟨i,e⟩
  exact rootCarries N (all i e) (Path.tail (Path.refl i) e)

-- Actual positive field-condition factorization. Each arbitrary condition
-- comes with its originally operative chosen branch, nonright evidence and
-- a joint transport witness from ALL its supported rights. It can be a
-- wholly nonseparable condition; no independence of clauses, finiteness,
-- or proof from any particular support member alone is stipulated.
-- Actual chosen-branch validation is INPUT, never inferred from a semantic
-- alternative's truth. Parts of `actualNonright` may be arbitrary opaque
-- verified witnesses; their invariance is part of `verifiedJointTransport`.
structure ActualBranch (D0 : (J → Prop) → Prop) where
  nonRightType : Type v
  actualNonright : nonRightType
  actualBranch : Prop
  verifiedActualBranch : actualBranch
  support : J → Prop
  sourceActual : ∀ i, support i → N.H i
  verifiedJointTransport : ∀ w : J → Prop, (∀ i,support i → w i) → D0 w

structure ActualFieldFactor (D : (J → Prop) → Prop) where
  C : Type v
  guard : C → (J → Prop) → Prop
  receipt : ∀ c, ActualBranch.{u,v} N (guard c)
  actualD : D N.H
  exactFactor : ∀ w, D w ↔ PresDirect N w ∧ PresTransfer N w ∧ ∀ c,guard c w

-- Positive for arbitrary families of nonseparable conditions. This is
-- material transport through the actual selected support receipt, not picking
-- a different disjunctive proof just because it is true in B.
theorem from_actual_factorized_field_and_covered_support
    {D : (J → Prop) → Prop} {t : J}
    (f : ActualFieldFactor.{u,v} N D)
    (entails : ∀ w,D w → w t)
    (covered : ∀ c i,(f.receipt c).support i → B N i) : B N t := by
  apply entails (B N)
  apply (f.exactFactor _).2
  exact ⟨BPresDirect N,BPresTransfer N,fun c =>
    (f.receipt c).verifiedJointTransport _ (covered c)⟩

-- Empty support genuinely preserves that actual field condition under B,
-- but only with the independent verified transport witness above.
theorem actual_independent_condition_preserved
    {D0 : (J → Prop) → Prop} (r : ActualBranch.{u,v} N D0)
    (empty : ∀ i, ¬ r.support i) : D0 (B N) :=
  r.verifiedJointTransport _ (fun i h => False.elim (empty i h))

-- If a chosen actual material receipt's guard fails under B, its support
-- cannot be empty. This constructive conclusion is double-negated witness
-- existence, not a magically extracted positive right or grant.
theorem failing_actual_condition_requires_support_double_neg
    {D0 : (J → Prop) → Prop} (r : ActualBranch.{u,v} N D0)
    (fails : ¬ D0 (B N)) : ¬ ¬ ∃ i,r.support i ∧ N.H i := by
  intro no
  apply fails (actual_independent_condition_preserved N r ?_)
  intro i h
  exact no ⟨i,h,r.sourceActual i h⟩

-- If support's normative use is also verified as an actual path (not just
-- truth of H), absence of a root forces those ACTUAL supports to lack B.
-- A missing root does not make the support right a new nontransferred grant.
theorem failing_condition_needs_actual_unrooted_connected_support_double_neg
    {D0 : (J → Prop) → Prop} {t : J} (r : ActualBranch.{u,v} N D0)
    (actualUse : ∀ i,r.support i → Path N i t)
    (noRoot : ¬ B N t) (fails : ¬ D0 (B N)) :
    ¬ ¬ ∃ i,r.support i ∧ N.H i ∧ Path N i t ∧ ¬ B N i := by
  intro no
  apply failing_actual_condition_requires_support_double_neg N r fails
  intro e
  rcases e with ⟨i,h,hActual⟩
  have p := actualUse i h
  exact no ⟨i,h,hActual,p,fun root => noRoot (rootCarries N root p)⟩

-- The explicit local/classical case receipt can extract a positive index;
-- the general De Morgan step is NOT imported by the proof.
theorem classified_failing_condition_needs_actual_support
    {D0 : (J → Prop) → Prop} (r : ActualBranch.{u,v} N D0)
    (fails : ¬ D0 (B N))
    (classification : Decidable (∃ i,r.support i ∧ N.H i)) :
    ∃ i,r.support i ∧ N.H i := by
  cases classification with
  | isTrue h => exact h
  | isFalse h => exact False.elim (failing_actual_condition_requires_support_double_neg N r fails h)

-- For arbitrary condition families, a conjunction's failure gives only
-- this constructive failure statement with individual stability explicitly
-- assumed. Without such a receipt no failing index is extracted merely
-- because a field's membership claim is not preserved.
theorem rootless_field_factor_has_failed_condition_double_neg
    {D : (J → Prop) → Prop} {t : J} (f : ActualFieldFactor.{u,v} N D)
    (entails : ∀ w,D w → w t) (noRoot : ¬ B N t)
    (stable : ∀ c, (¬ ¬ f.guard c (B N)) → f.guard c (B N)) :
    ¬ ¬ ∃ c, ¬ f.guard c (B N) := by
  intro noFail
  apply noRoot
  apply entails (B N)
  apply (f.exactFactor _).2
  refine ⟨BPresDirect N,BPresTransfer N,?_⟩
  intro c
  apply stable c
  intro bad
  exact noFail ⟨c,bad⟩

-- ACTUAL disjunctive or conjunctive entitlement as evidence of right(s)
-- plus verified source connection: roots do not follow from content alone.
-- In the remaining no-root case every such verified actual witness is a
-- transferred right by the local actual classification, not a contradiction.
theorem actual_connected_disjunction_no_root_yields_transferred_member
    {t : J} (noRoot : ¬ B N t) (actual : ∃ i,N.H i ∧ Path N i t) :
    ∃ i, N.H i ∧ Path N i t ∧ ∃ j,N.H j ∧ N.E j i := by
  rcases actual with ⟨i,hi,p⟩
  rcases N.classify i hi with direct | ⟨j,e⟩
  · exact False.elim (noRoot ⟨i,⟨hi,direct⟩,p⟩)
  · exact ⟨i,hi,p,j,(N.actualEdge j i e).1,e⟩

theorem actual_connected_conjunction_no_root_every_member_transferred
    {t : J} {C : J → Prop} (noRoot : ¬ B N t)
    (actual : ∀ i,C i → N.H i ∧ Path N i t) :
    ∀ i,C i → ∃ j,N.H j ∧ N.E j i := by
  intro i member
  have h := actual i member
  rcases N.classify i h.1 with direct | ⟨j,e⟩
  · exact False.elim (noRoot ⟨i,⟨h.1,direct⟩,h.2⟩)
  · exact ⟨j,(N.actualEdge j i e).1,e⟩

-- Positive disjunctive receipt must carry VERIFIED actual direct normative
-- production at the selected SAME grant site, and actual upstream use.
-- This is fundamentally stronger than a witness of exists H as content.
structure ActualDirectOutput (t : J) where
  site : J
  actualGrant : N.H site
  noPriorRightWorked : ∀ i, ¬ N.E i site
  actualUse : Path N site t

theorem actual_disjunctive_direct_output_supplies_root
    {t : J} (actual : Nonempty (ActualDirectOutput N t)) : B N t := by
  rcases actual with ⟨r⟩
  exact ⟨r.site,⟨r.actualGrant,r.noPriorRightWorked⟩,r.actualUse⟩

-- Sharp logical limit of minimal-FIELD-CONSTRAINT extraction. This is an
-- ordinary truth/field profile, NOT a model claiming actual H. Arbitrary
-- infinite condition families need not have a minimal sufficient subset.
inductive Profile where | good | bad (bound : Nat)

def Target : Profile → Prop
| .good => True
| .bad _ => False

def Clause (n : Nat) : Profile → Prop
| .good => True
| .bad k => n ≤ k

def Entails (S : Nat → Prop) : Prop :=
  ∀ p, (∀ n,S n → Clause n p) → Target p

def Remove (S : Nat → Prop) (a : Nat) : Nat → Prop := fun n => S n ∧ n ≠ a

def StrictSubset (T S : Nat → Prop) : Prop :=
  (∀ n,T n → S n) ∧ ∃ n,S n ∧ ¬ T n

def MinimalForcing (S : Nat → Prop) : Prop :=
  Entails S ∧ ∀ T, StrictSubset T S → ¬ Entails T

theorem actual_full_family_forces : Entails (fun _ => True) := by
  intro p h
  cases p with
  | good => trivial
  | bad k => exact False.elim (Nat.not_succ_le_self k (h (k+1) trivial))

theorem remove_preserves_forcing (S : Nat → Prop) (a : Nat)
    (force : Entails S) : Entails (Remove S a) := by
  intro p h
  cases p with
  | good => trivial
  | bad k =>
    have all : ∀ n,S n → Clause n (.bad (k+a)) := by
      intro n hn
      change n ≤ k+a
      by_cases e : n = a
      · rw [e]; exact Nat.le_add_left a k
      · exact Nat.le_trans (h n ⟨hn,e⟩) (Nat.le_add_right k a)
    exact force (.bad (k+a)) all

theorem remove_is_strict (S : Nat → Prop) {a : Nat} (ha : S a) : StrictSubset (Remove S a) S :=
  ⟨fun _ h => h.1,⟨a,ha,fun h => h.2 rfl⟩⟩

theorem no_minimal_forcing_family : ¬ ∃ S : Nat → Prop,MinimalForcing S := by
  intro h
  rcases h with ⟨S,force,minimal⟩
  have no : ∀ a, ¬ S a := by
    intro a ha
    exact minimal (Remove S a) (remove_is_strict S ha) (remove_preserves_forcing S a force)
  exact force (.bad 0) (fun n h => False.elim (no n h))

-- Separate minimal-positive-support obstacle, even when actual field
-- receipts are a positive existential family (for each bound a witness).
def UnboundedSupport (S : Nat → Prop) : Prop :=
  ∀ k,∃ n,k ≤ n ∧ S n

def MinimalPositiveSupport (S : Nat → Prop) : Prop :=
  UnboundedSupport S ∧ ∀ T, StrictSubset T S → ¬ UnboundedSupport T

theorem full_positive_support : UnboundedSupport (fun _ => True) :=
  fun k => ⟨k,Nat.le_refl k,trivial⟩

theorem remove_preserves_positive_support (S : Nat → Prop) (a : Nat)
    (h : UnboundedSupport S) : UnboundedSupport (Remove S a) := by
  intro k
  rcases h (k+(a+1)) with ⟨n,hn,mem⟩
  have kn := Nat.le_trans (Nat.le_add_right k (a+1)) hn
  have an : a+1 ≤ n := Nat.le_trans (Nat.le_add_left (a+1) k) hn
  have ne : n ≠ a := by
    intro e
    rw [e] at an
    exact Nat.not_succ_le_self a an
  exact ⟨n,kn,mem,ne⟩

theorem no_minimal_positive_support : ¬ ∃ S : Nat → Prop,MinimalPositiveSupport S := by
  intro x
  rcases x with ⟨S,h,minimal⟩
  rcases h 0 with ⟨a,_,mem⟩
  exact minimal (Remove S a) (remove_is_strict S mem) (remove_preserves_positive_support S a h)

-- Even when a given field has a minimal admitted support, deletion can
-- establish only semantic indispensability, not a proof of independent H.
def MinimalAdmitted (D : (Nat → Prop) → Prop) (S : Nat → Prop) : Prop :=
  D S ∧ ∀ T, StrictSubset T S → ¬ D T

theorem minimal_support_member_semantically_indispensable
    {D : (Nat → Prop) → Prop} {S : Nat → Prop} (m : MinimalAdmitted D S)
    {a : Nat} (ha : S a) : ¬ D (Remove S a) :=
  m.2 _ (remove_is_strict S ha)

#print axioms from_actual_factorized_field_and_covered_support
#print axioms actual_independent_condition_preserved
#print axioms failing_actual_condition_requires_support_double_neg
#print axioms failing_condition_needs_actual_unrooted_connected_support_double_neg
#print axioms classified_failing_condition_needs_actual_support
#print axioms rootless_field_factor_has_failed_condition_double_neg
#print axioms actual_connected_disjunction_no_root_yields_transferred_member
#print axioms actual_connected_conjunction_no_root_every_member_transferred
#print axioms actual_disjunctive_direct_output_supplies_root
#print axioms actual_full_family_forces
#print axioms remove_preserves_forcing
#print axioms no_minimal_forcing_family
#print axioms full_positive_support
#print axioms remove_preserves_positive_support
#print axioms no_minimal_positive_support
#print axioms minimal_support_member_semantically_indispensable
end MinimalField
