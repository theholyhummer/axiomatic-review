import Init
namespace JointComparisonSeparation

inductive Side where
| accept
| reject
deriving DecidableEq

-- Separate the mathematical subject matter from the actual material
-- receipt at each coordinate. A true equality with no admitted direct
-- receipt does not receive a positive right in this comparison system.
structure World where
  bit : Nat → Bool
  brought : Nat → Bool

-- Witnessed comparison order. Pos and Neg are the two distinct ACTUAL
-- granting receipts, supplied below; no bivalence/totality is stipulated.
def Reach (P N : Prop) : Side → Side → Prop
| .accept, .reject => P
| .reject, .accept => N
| _, _ => True

def Strict (P N : Prop) (a b : Side) : Prop :=
  Reach P N a b ∧ ¬ Reach P N b a

theorem reach_refl (P N : Prop) (s : Side) : Reach P N s s := by
  cases s <;> trivial

theorem reach_trans (P N : Prop) (a b c : Side) :
    Reach P N a b → Reach P N b c → Reach P N a c := by
  cases a <;> cases b <;> cases c <;> intro h1 h2 <;> first | exact h1 | exact h2 | trivial

theorem strict_accept_iff (P N : Prop) :
    Strict P N .accept .reject ↔ P ∧ ¬ N := Iff.rfl

theorem strict_reject_iff (P N : Prop) :
    Strict P N .reject .accept ↔ N ∧ ¬ P := Iff.rfl

-- Each certified Boolean identity supplies the actual same-direction
-- material comparison. A negative equality is a positive rejection
-- receipt, not mere absence of a positive receipt.
def MatPos (w : World) (i : Nat) : Prop := w.brought i = true ∧ w.bit i = true
def MatNeg (w : World) (i : Nat) : Prop := w.brought i = true ∧ w.bit i = false

theorem material_receipts_exclusive (w : World) (i : Nat) :
    MatPos w i → ¬ MatNeg w i := by
  intro p n
  exact Bool.noConfusion (p.2.symm.trans n.2)

theorem material_positive_strict {w : World} {i : Nat} (p : MatPos w i) :
    Strict (MatPos w i) (MatNeg w i) .accept .reject :=
  ⟨p,material_receipts_exclusive w i p⟩

theorem material_negative_strict {w : World} {i : Nat} (n : MatNeg w i) :
    Strict (MatPos w i) (MatNeg w i) .reject .accept :=
  ⟨n,fun p => material_receipts_exclusive w i p n⟩

-- Q is the SAME proposition (all specified coordinates equal true).
-- These exact local material rights are certified directly, and the
-- positive joint law is a verified operation on ALL their rights.
def Q (w : World) : Prop := ∀ i, w.bit i = true
def CounterQ (w : World) : Prop := ∃ i, w.bit i = false
def SiteH (w : World) (i : Nat) : Prop :=
  Strict (MatPos w i) (MatNeg w i) .accept .reject
def SiteRejectH (w : World) (i : Nat) : Prop :=
  Strict (MatPos w i) (MatNeg w i) .reject .accept

-- Exact route requires actual joint input rights and actual authorization.
-- This system admits all coordinate receipts jointly: their witnesses
-- are reusable proof objects, not a consumable resource.
def JointAuth (_ : World) : Prop := True
def PositiveGrant (w : World) : Prop :=
  JointAuth w ∧ ∀ i, SiteH w i
def NegativeGrant (w : World) : Prop :=
  ∃ i, SiteRejectH w i

theorem positive_grant_gives_content (w : World) : PositiveGrant w → Q w :=
  fun h i => (h.2 i).1.2

theorem negative_grant_gives_counterevidence (w : World) :
    NegativeGrant w → CounterQ w := by
  intro h
  rcases h with ⟨i,hi⟩
  exact ⟨i,hi.1.2⟩

theorem actual_joint_law (w : World) (auth : JointAuth w)
    (allActualInputs : ∀ i, SiteH w i) :
    PositiveGrant w ∧ Q w :=
  ⟨⟨auth,allActualInputs⟩,fun i => (allActualInputs i).1.2⟩

theorem actual_negative_law (w : World) (i : Nat)
    (actualCounterInput : SiteRejectH w i) :
    NegativeGrant w ∧ CounterQ w :=
  ⟨⟨i,actualCounterInput⟩,⟨i,actualCounterInput.1.2⟩⟩

theorem target_grants_exclusive (w : World) :
    PositiveGrant w → ¬ NegativeGrant w := by
  intro p n
  rcases n with ⟨i,hi⟩
  exact (p.2 i).2 hi.1

def TargetH (w : World) : Prop :=
  Strict (PositiveGrant w) (NegativeGrant w) .accept .reject
def TargetRejectH (w : World) : Prop :=
  Strict (PositiveGrant w) (NegativeGrant w) .reject .accept

theorem positive_grant_actual_strict {w : World} (p : PositiveGrant w) :
    TargetH w := ⟨p,target_grants_exclusive w p⟩

theorem negative_grant_actual_strict {w : World} (n : NegativeGrant w) :
    TargetRejectH w := ⟨n,fun p=>target_grants_exclusive w p n⟩

-- Preservation of the exact positive joint right under ALL actual source
-- rights + actual law permission; no inference from Q truth alone.
theorem M1_positive_preservation (w : World) (auth : JointAuth w)
    (allActualInputs : ∀ i, SiteH w i) : TargetH w :=
  positive_grant_actual_strict (actual_joint_law w auth allActualInputs).1

theorem M1_negative_preservation (w : World) {i : Nat}
    (actualCounterInput : SiteRejectH w i) : TargetRejectH w :=
  negative_grant_actual_strict (actual_negative_law w i actualCounterInput).1

-- Two genuinely opposed comparison extensions, in a single BEFORE-FIXED
-- field of all Boolean-coordinate assignments. No arbitrary deletion,
-- no inference of rejection from missing positive rights.
def allPositive : World := ⟨fun _ => true,fun _ => true⟩
def actualNegativeAt (k : Nat) : World :=
  ⟨fun i => if i = k then false else true,fun _ => true⟩

theorem all_positive_actual_inputs (i : Nat) : SiteH allPositive i :=
  material_positive_strict ⟨rfl,rfl⟩

theorem positive_actual_extension : TargetH allPositive :=
  M1_positive_preservation _ trivial all_positive_actual_inputs

theorem contrary_actual_input (k : Nat) :
    SiteRejectH (actualNegativeAt k) k :=
  material_negative_strict ⟨rfl,if_pos rfl⟩

theorem negative_actual_extension (k : Nat) : TargetRejectH (actualNegativeAt k) :=
  M1_negative_preservation _ (contrary_actual_input k)

theorem negative_extension_excludes_positive (k : Nat) :
    ¬ TargetH (actualNegativeAt k) :=
  fun p => p.2 (negative_actual_extension k).1

-- Every finite observation of original coordinate materials has a fresh
-- coordinate, not a hypothetical deletion of a working right.
def sumIndex : List Nat → Nat
| [] => 0
| i :: xs => i + (sumIndex xs)

theorem member_le_sumIndex (xs : List Nat) {i : Nat} (h : i ∈ xs) :
    i ≤ sumIndex xs := by
  induction xs with
  | nil => nomatch h
  | cons j xs ih =>
    change i ≤ j + (sumIndex xs)
    cases h with
    | head => exact Nat.le_add_right _ _
    | tail _ m => exact Nat.le_trans (ih m) (Nat.le_add_left _ _)

def fresh (xs : List Nat) : Nat := sumIndex xs + 1

theorem fresh_not_mem (xs : List Nat) : fresh xs ∉ xs := by
  intro h
  exact Nat.not_succ_le_self (sumIndex xs) (member_le_sumIndex xs h)

def Agree (xs : List Nat) (w v : World) : Prop :=
  ∀ i, i ∈ xs → w.bit i = v.bit i ∧ w.brought i = v.brought i

theorem finite_agrees_with_actual_negative (xs : List Nat) :
    Agree xs allPositive (actualNegativeAt (fresh xs)) := by
  intro i m
  have ne : i ≠ fresh xs := fun e=>fresh_not_mem xs (e ▸ m)
  exact ⟨(if_neg ne).symm,rfl⟩

-- Agreement includes BOTH actual positive and negative rights of all
-- finitely observed original material slots, not just equal fact values.
theorem agreement_preserves_site_rights {xs : List Nat} {w v : World}
    (agr : Agree xs w v) {i : Nat} (m : i ∈ xs) :
    (SiteH w i ↔ SiteH v i) ∧ (SiteRejectH w i ↔ SiteRejectH v i) := by
  rcases agr i m with ⟨e,b⟩
  constructor
  · constructor
    · intro h
      exact ⟨⟨b.symm.trans h.1.1,e.symm.trans h.1.2⟩,fun n=>h.2 ⟨b.trans n.1,e.trans n.2⟩⟩
    · intro h
      exact ⟨⟨b.trans h.1.1,e.trans h.1.2⟩,fun n=>h.2 ⟨b.symm.trans n.1,e.symm.trans n.2⟩⟩
  · constructor
    · intro h
      exact ⟨⟨b.symm.trans h.1.1,e.symm.trans h.1.2⟩,fun n=>h.2 ⟨b.trans n.1,e.trans n.2⟩⟩
    · intro h
      exact ⟨⟨b.trans h.1.1,e.trans h.1.2⟩,fun n=>h.2 ⟨b.symm.trans n.1,e.symm.trans n.2⟩⟩

-- This same system separates truth from positive normative receipt.
def trueWithoutReceipt : World := ⟨fun _ => true,fun _ => false⟩
theorem true_content_without_actual_right :
    Q trueWithoutReceipt ∧ ¬ TargetH trueWithoutReceipt := by
  refine ⟨fun _=>rfl,?_⟩
  intro h
  exact Bool.noConfusion ((h.1.2 0).1.1)

-- A finite cylinder strong enough to separate the original actual
-- positive comparison from all genuinely negative comparisons.
def FiniteDecisive (w : World) : Prop :=
  ∃ xs : List Nat, ∀ v, Agree xs w v → ¬ TargetRejectH v

theorem no_finite_decisive_positive_comparison :
    ¬ FiniteDecisive allPositive := by
  intro fin
  rcases fin with ⟨xs,sep⟩
  exact sep _ (finite_agrees_with_actual_negative xs)
    (negative_actual_extension (fresh xs))

theorem strict_positive_but_no_finite_discriminator :
    TargetH allPositive ∧ ¬ FiniteDecisive allPositive :=
  ⟨positive_actual_extension,no_finite_decisive_positive_comparison⟩

-- ANY finite-support proposed comparison test (not only conjunction of
-- the coordinates) fails to distinguish the positive extension.
theorem any_finite_supported_test_fails (D : World → Prop)
    (xs : List Nat)
    (support : ∀ v, Agree xs allPositive v → D allPositive → D v)
    (accepted : D allPositive)
    (soundNegativeExclusion : ∀ v, D v → ¬ TargetRejectH v) : False :=
  soundNegativeExclusion _ (support _ (finite_agrees_with_actual_negative xs) accepted)
    (negative_actual_extension (fresh xs))

-- The full joint comparison's actual positive-material use is exact.
-- Target occurrence names are distinct even for the same content.
inductive Occ where
| priorPos : Nat → Occ
| priorNeg : Nat → Occ
| targetPos
| targetNeg : Nat → Occ
deriving DecidableEq

def H (w : World) : Occ → Prop
| .priorPos i => SiteH w i
| .priorNeg i => SiteRejectH w i
| .targetPos => TargetH w
| .targetNeg i => SiteRejectH w i ∧ TargetRejectH w

def N (w : World) : Occ → Occ → Prop
| .priorPos _, .targetPos => TargetH w
| .priorNeg i, .targetNeg j => i=j ∧ SiteRejectH w i
| _, _ => False

theorem actual_source_rights (w : World) {s t : Occ} (e : N w s t) :
    H w s ∧ H w t := by
  cases s <;> cases t <;> simp [N,H] at e ⊢
  · exact ⟨e.1.2 _,e⟩
  · rcases e with ⟨rfl,h⟩
    exact ⟨h,h,M1_negative_preservation w h⟩

def Origin (w : World) (a : Occ) : Prop :=
  H w a ∧ ∀ s, ¬ N w s a
inductive Path (w : World) : Occ → Occ → Prop
| edge {s t} : N w s t → Path w s t
| join {s t u} : Path w s t → Path w t u → Path w s u

def B (w : World) (t : Occ) : Prop :=
  ∃ a, Origin w a ∧ (a=t ∨ Path w a t)

theorem prior_positive_origin (w : World) (i : Nat) (h : SiteH w i) :
    Origin w (.priorPos i) := by
  refine ⟨h,?_⟩
  intro s
  cases s <;> exact fun h => h

theorem prior_negative_origin (w : World) (i : Nat) (h : SiteRejectH w i) :
    Origin w (.priorNeg i) := by
  refine ⟨h,?_⟩
  intro s
  cases s <;> exact fun h => h

theorem actual_joint_target_uses_every_prior_positive {w : World}
    (h : TargetH w) (i : Nat) :
    N w (.priorPos i) .targetPos ∧ H w (.priorPos i) :=
  ⟨h,h.1.2 i⟩

theorem actual_target_positive_not_direct {w : World}
    (h : TargetH w) : ¬ Origin w .targetPos :=
  fun dir => dir.2 (.priorPos 0) h

theorem actual_H_has_connected_origin (w : World) (t : Occ) (h : H w t) :
    B w t := by
  cases t with
  | priorPos i => exact ⟨_,prior_positive_origin w i h,Or.inl rfl⟩
  | priorNeg i => exact ⟨_,prior_negative_origin w i h,Or.inl rfl⟩
  | targetPos =>
    exact ⟨_,prior_positive_origin w 0 (h.1.2 0),Or.inr (Path.edge h)⟩
  | targetNeg i =>
    exact ⟨_,prior_negative_origin w i h.1,Or.inr (Path.edge ⟨rfl,h.1⟩)⟩

-- The original comparison is fully rooted EVEN THOUGH no finite material
-- support decides it globally. Thus that finite-support proposal is not
-- necessary for M8 and this is expressly not a countermodel to M8.
theorem connected_root_without_finite_separation :
    B allPositive .targetPos ∧ ¬ FiniteDecisive allPositive :=
  ⟨actual_H_has_connected_origin _ _ positive_actual_extension,no_finite_decisive_positive_comparison⟩

-- Positive route independent of finite support: an actual direct
-- comparison source whose H truly works in the exact target path suffices.
theorem exact_direct_comparison_source_suffices {J : Type} (H0 : J → Prop)
    (N0 : J → J → Prop) {s t : J}
    (positiveSource : H0 s) (priorFree : ∀ a, ¬ N0 a s)
    (actualWorkingEdge : N0 s t) :
    ∃ a, H0 a ∧ (∀ b, ¬ N0 b a) ∧ N0 a t :=
  ⟨s,positiveSource,priorFree,actualWorkingEdge⟩

#print axioms reach_refl
#print axioms reach_trans
#print axioms strict_accept_iff
#print axioms strict_reject_iff
#print axioms material_receipts_exclusive
#print axioms material_positive_strict
#print axioms material_negative_strict
#print axioms positive_grant_gives_content
#print axioms negative_grant_gives_counterevidence
#print axioms actual_joint_law
#print axioms actual_negative_law
#print axioms target_grants_exclusive
#print axioms positive_grant_actual_strict
#print axioms negative_grant_actual_strict
#print axioms M1_positive_preservation
#print axioms M1_negative_preservation
#print axioms all_positive_actual_inputs
#print axioms positive_actual_extension
#print axioms contrary_actual_input
#print axioms negative_actual_extension
#print axioms negative_extension_excludes_positive
#print axioms member_le_sumIndex
#print axioms fresh_not_mem
#print axioms finite_agrees_with_actual_negative
#print axioms agreement_preserves_site_rights
#print axioms true_content_without_actual_right
#print axioms no_finite_decisive_positive_comparison
#print axioms strict_positive_but_no_finite_discriminator
#print axioms any_finite_supported_test_fails
#print axioms actual_source_rights
#print axioms prior_positive_origin
#print axioms prior_negative_origin
#print axioms actual_joint_target_uses_every_prior_positive
#print axioms actual_target_positive_not_direct
#print axioms actual_H_has_connected_origin
#print axioms connected_root_without_finite_separation
#print axioms exact_direct_comparison_source_suffices
end JointComparisonSeparation
