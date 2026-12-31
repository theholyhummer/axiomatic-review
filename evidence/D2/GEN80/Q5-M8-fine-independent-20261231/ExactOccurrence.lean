import Init
namespace ExactOccurrence
universe u v w
variable {J : Type u} {S : Type v}
structure Network (J : Type u) where
  H : J → Prop
  N : J → J → Prop
  actualEdge : ∀ i j,N i j → H i ∧ H j
variable (G : Network J)
def Origin (x : J) : Prop := G.H x ∧ ∀ s, ¬ G.N s x
inductive Path : J → J → Prop
| refl (j : J) : Path j j
| tail {a b c : J} : Path a b → G.N b c → Path a c

def B (t : J) : Prop := ∃ a,Origin G a ∧ Path G a t

theorem joinPath {a b c : J} (p : Path G a b) (q : Path G b c) : Path G a c := by
  induction q with
  | refl => exact p
  | tail _ e ih => exact Path.tail ih e

theorem rootCarries {a t : J} (root : B G a) (p : Path G a t) : B G t := by
  rcases root with ⟨r,hr,q⟩
  exact ⟨r,hr,joinPath G q p⟩

def SameState (part : S → S → Prop) (a b : S) : Prop := part a b ∧ part b a
def Proper (part : S → S → Prop) (a b : S) : Prop := part a b ∧ ¬ part b a

-- Verification of the *truth of the actual H-fact* and obtaining of its
-- state are explicit. They are not the same predicate as the original
-- grant's operative role. The occurrence map and SOURCE-part embedding are
-- substantive VERIFIED requirements, not consequences of Fine's semantics.
structure Representation (G : Network J) (S : Type v) where
  part : S → S → Prop
  refl : ∀ s,part s s
  trans : ∀ a b c,part a b → part b c → part a c
  state : J → S
  exactVerifies : S → J → Prop
  obtains : S → Prop
  actualExact : ∀ x,G.H x → obtains (state x) ∧ exactVerifies (state x) x
  occurrenceFaithful : ∀ i j,G.H i → G.H j → SameState part (state i) (state j) → i = j
  sourceProper : ∀ i j,G.N i j → Proper part (state i) (state j)

-- Strictness can be proved without a globally well-founded order: verify
-- ordinary part-preservation, occurrence fidelity and actual DISTINCT sites.
theorem strict_source_part_from_occurrence_identity
    (part : S → S → Prop) (state : J → S)
    (faithful : ∀ i j,G.H i → G.H j → SameState part (state i) (state j) → i = j)
    (preserves : ∀ i j,G.N i j → part (state i) (state j))
    (distinct : ∀ i j,G.N i j → i ≠ j) {i j : J} (e : G.N i j) :
    Proper part (state i) (state j) := by
  have fwd := preserves i j e
  have endpoints := G.actualEdge i j e
  exact ⟨fwd,fun back => distinct i j e (faithful i j endpoints.1 endpoints.2 ⟨fwd,back⟩)⟩

-- Complete state spaces admit infima as semantic objects. This receipt
-- additionally asserts actual ATTAINMENT by an ORIGINAL grant occurrence
-- in the target cone. A lower bound suffices; no minimal atom, global
-- well-foundedness, or finiteness assumed.
theorem actual_attained_lower_envelope_has_connected_origin
    (R : Representation G S) {t r : J} (hr : G.H r) (actuallyUsed : Path G r t)
    (lower : ∀ x,G.H x → Path G x t → R.part (R.state r) (R.state x)) : B G t := by
  refine ⟨r,⟨hr,?_⟩,actuallyUsed⟩
  intro s e
  have up : Path G s t := joinPath G (Path.tail (Path.refl s) e) actuallyUsed
  exact (R.sourceProper s r e).2 (lower s (G.actualEdge _ _ e).1 up)

-- Arbitrary family fusion in the part order. All reasoning is pointwise;
-- no imported extensionality or arbitrary choice is needed.
def Fusion (part : S → S → Prop) {K : Type w} (piece : K → S) (whole : S) : Prop :=
  (∀ k,part (piece k) whole) ∧ (∀ z,(∀ k,part (piece k) z) → part whole z)

def CompletelyIrreducible (part : S → S → Prop) (s : S) : Prop :=
  ∀ (K : Type w) (piece : K → S),Nonempty K → Fusion part piece s → ∃ k,part s (piece k)

-- Exact material tags, fixed from the actual grant, not inferred because
-- a state happens to exactly verify its conclusion. Nonright material can
-- be large/opaque and semantically productive only collectively.
inductive Piece (R : Representation G S) (x : J) : Type (max u v)
| prior (s : J) (actual : G.N s x)
| nonright (m : S) (actuallyWorked : Prop) (receipt : actuallyWorked)

def pieceState (R : Representation G S) {x : J} : Piece G R x → S
| .prior s _ => R.state s
| .nonright m _ _ => m

structure ActualFusionReceipt (R : Representation G S) (x : J) where
  K : Type w
  nonempty : Nonempty K
  material : K → Piece G R x
  exactFusion : Fusion R.part (fun k => pieceState G R (material k)) (R.state x)
  -- The ORIGINAL actual material receipt, including every operative source
  -- in that receipt. Mere semantic fusion is never enough to assert this.
  actualWholeWitness : Prop
  verifiedWholeWitness : actualWholeWitness
  sourceCoverage : ∀ s,G.N s x → ∃ k,SameState R.part
    (pieceState G R (material k)) (R.state s)

-- Fresh constructive factorization: an irreducible whole with verified
-- actual fusion receipt has an ORIGINAL nonright piece whole-equivalent
-- as state. We cannot choose a prior-right piece because the verified
-- actual source representation makes it a strict proper part.
-- This does NOT say the nonright piece is by itself normatively productive.
theorem irreducible_actual_whole_contains_whole_equivalent_nonright
    {R : Representation G S} {x : J} (r : ActualFusionReceipt.{u,v,w} G R x)
    (irred : CompletelyIrreducible.{v,w} R.part (R.state x)) :
    ∃ (k : r.K) (m : S) (worked : Prop) (receipt : worked),
      r.material k = Piece.nonright m worked receipt ∧ SameState R.part m (R.state x) := by
  rcases irred r.K (fun k => pieceState G R (r.material k)) r.nonempty r.exactFusion with ⟨k,back⟩
  have fwd := r.exactFusion.1 k
  change R.part (pieceState G R (r.material k)) (R.state x) at fwd
  cases h : r.material k with
  | prior s source =>
    rw [h] at back
    exact False.elim ((R.sourceProper s x source).2 back)
  | nonright m worked receipt =>
    rw [h] at back fwd
    exact ⟨k,m,worked,receipt,h,⟨fwd,back⟩⟩

-- Stronger positive sufficient grant-level criterion when every original
-- piece in an actual transferred grant is verified strict proper. No state
-- atom is required, only irreducibility of that actual ancestor's exact
-- state with respect to the given productive material decomposition.
theorem irreducible_whole_excludes_verified_all_proper_fusion
    {R : Representation G S} {x : J} (r : ActualFusionReceipt.{u,v,w} G R x)
    (irred : CompletelyIrreducible.{v,w} R.part (R.state x))
    (allProper : ∀ k,Proper R.part (pieceState G R (r.material k)) (R.state x)) : False := by
  rcases irred r.K (fun k => pieceState G R (r.material k)) r.nonempty r.exactFusion with ⟨k,back⟩
  exact (allProper k).2 back

theorem actual_irreducible_ancestor_with_proper_transfer_receipt_supplies_origin
    (R : Representation G S) {x t : J} (actual : G.H x) (used : Path G x t)
    (irred : CompletelyIrreducible.{v,w} R.part (R.state x))
    (transferReceipt : ∀ s,G.N s x → ∃ r : ActualFusionReceipt.{u,v,w} G R x,
      ∀ k,Proper R.part (pieceState G R (r.material k)) (R.state x)) : B G t := by
  refine ⟨x,⟨actual,?_⟩,used⟩
  intro s e
  rcases transferReceipt s e with ⟨r,allProper⟩
  exact irreducible_whole_excludes_verified_all_proper_fusion G r irred allProper

-- An actual whole-equivalent material truthmaker can supply H as an
-- original positive grant only when a SEPARATE productive-role receipt
-- certifies this. The receipt records the actually used source-free
-- occurrence and connection, not another proof of equal content.
structure ProductiveReceipt (R : Representation G S) (material : S) (x : J) where
  output : J
  exactOutputMaterial : SameState R.part material (R.state output)
  actualGrant : G.H output
  noPriorWorked : ∀ s,¬ G.N s output
  originalUse : Path G output x
  actualIndependence : Prop
  verifiedIndependence : actualIndependence

theorem independently_productive_original_material_gives_origin
    {R : Representation G S} {material : S} {x t : J}
    (r : ProductiveReceipt G R material x) (used : Path G x t) : B G t :=
  ⟨r.output,⟨r.actualGrant,r.noPriorWorked⟩,joinPath G r.originalUse used⟩

-- SEMANTICS-ONLY sharp test: a complete, infinitely distributive atomless
-- (on inhabited non-null states) part-lattice of upward-closed subsets of
-- Nat. `Same` is extensional equality by mutual inclusion, not Lean
-- function equality; thus no propext/funext is imported. In the standard
-- extensional state interpretation, these are ordinary sets. The test
-- makes NO claim that symbolic truth of normative labels is actual H.
structure UpState where
  mem : Nat → Prop
  closedUp : ∀ a b,mem a → a ≤ b → mem b

def Incl (a b : UpState) : Prop := ∀ n,a.mem n → b.mem n
def EqUp (a b : UpState) : Prop := Incl a b ∧ Incl b a

def Tail (n : Nat) : UpState := ⟨fun k => n ≤ k,fun _ _ h le => Nat.le_trans h le⟩
def Bottom : UpState := ⟨fun _ => False,fun _ _ h _ => False.elim h⟩
def Top : UpState := ⟨fun _ => True,fun _ _ _ _ => trivial⟩
def UJoin {K : Type w} (F : K → UpState) : UpState := by
  refine ⟨fun n=>∃ k,(F k).mem n,?_⟩
  intro a b h le
  rcases h with ⟨k,h⟩
  exact ⟨k,(F k).closedUp a b h le⟩
def UMeet {K : Type w} (F : K → UpState) : UpState :=
  ⟨fun n=>∀ k,(F k).mem n,fun a b h le k => (F k).closedUp a b (h k) le⟩
def MeetTwo (a b : UpState) : UpState :=
  ⟨fun n=>a.mem n ∧ b.mem n,fun i j h le => ⟨a.closedUp i j h.1 le,b.closedUp i j h.2 le⟩⟩

theorem arbitrary_union_is_fusion {K : Type w} (F : K → UpState) :
    Fusion Incl F (UJoin F) :=
  ⟨fun k _ h => ⟨k,h⟩,fun _ ub n h => by
    rcases h with ⟨k,hm⟩
    exact ub k n hm⟩

theorem arbitrary_intersection_is_lower_envelope {K : Type w} (F : K → UpState) :
    (∀ k,Incl (UMeet F) (F k)) ∧ ∀ z,(∀ k,Incl z (F k)) → Incl z (UMeet F) :=
  ⟨fun k _ h => h k,fun _ lower n h k => lower k n h⟩

theorem infinite_distributivity {K : Type w} (a : UpState) (F : K → UpState) :
    EqUp (MeetTwo a (UJoin F)) (UJoin (fun k => MeetTwo a (F k))) := by
  constructor
  · intro n h
    rcases h.2 with ⟨k,hk⟩
    exact ⟨k,h.1,hk⟩
  · intro n h
    rcases h with ⟨k,ha,hk⟩
    exact ⟨ha,⟨k,hk⟩⟩

theorem tail_has_proper_successor (n : Nat) : Proper Incl (Tail (n+1)) (Tail n) := by
  refine ⟨fun k h=>Nat.le_trans (Nat.le_succ n) h,?_⟩
  intro reverse
  exact Nat.not_succ_le_self n (reverse n (Nat.le_refl n))

theorem every_inhabited_upstate_has_inhabited_proper_part (s : UpState)
    (h : ∃ n,s.mem n) : ∃ t : UpState,(∃ n,t.mem n) ∧ Proper Incl t s := by
  rcases h with ⟨a,ha⟩
  refine ⟨Tail (a+1),⟨a+1,Nat.le_refl _⟩,?_,?_⟩
  · intro n hn
    exact s.closedUp a n ha (Nat.le_trans (Nat.le_succ a) hn)
  · intro reverse
    exact Nat.not_succ_le_self a (reverse a ha)

-- Even though there are no inhabited atoms, tails are COMPLETELY
-- join-irreducible in the semantic sense: n itself must occur in some
-- member of any fusion equaling Tail(n), then its whole tail occurs there.
theorem each_tail_completely_join_irreducible (n : Nat) :
    CompletelyIrreducible.{0,w} Incl (Tail n) := by
  intro K F _ fus
  have wholeIn : Incl (Tail n) (UJoin F) := fus.2 _ (arbitrary_union_is_fusion F).1
  rcases wholeIn n (Nat.le_refl n) with ⟨k,kn⟩
  exact ⟨k,fun m hm => (F k).closedUp n m kn hm⟩

theorem tail_occurrence_distinction {i j : Nat} (same : EqUp (Tail i) (Tail j)) : i = j := by
  apply Nat.le_antisymm
  · exact same.2 j (Nat.le_refl j)
  · exact same.1 i (Nat.le_refl i)

theorem tail_family_meet_is_bottom : EqUp (UMeet Tail) Bottom := by
  constructor
  · intro n h
    exact Nat.not_succ_le_self n (h (n+1))
  · intro n h
    exact False.elim h

theorem tail_image_never_attains_common_lower_envelope (i : Nat) :
    ¬ (∀ j,Incl (Tail i) (Tail j)) := by
  intro lower
  exact (tail_has_proper_successor i).2 (lower (i+1))

-- Exact verification of a symbolic occurrence-indexed atomic proposition:
-- precisely its own tail state, up to extensional equality. This is a
-- regular (fusion-closed and convex), nonempty verifier assignment.
def Verify (n : Nat) (s : UpState) : Prop := EqUp s (Tail n)

theorem own_tail_exactly_verifies (n : Nat) : Verify n (Tail n) :=
  ⟨fun _ h => h,fun _ h => h⟩

theorem exact_verifier_fusion_closed {K : Type w} {n : Nat} (F : K → UpState)
    (ne : Nonempty K) (all : ∀ k,Verify n (F k)) : Verify n (UJoin F) := by
  constructor
  · intro m h
    rcases h with ⟨k,hk⟩
    exact (all k).1 m hk
  · intro m h
    rcases ne with ⟨k⟩
    exact ⟨k,(all k).2 m h⟩

theorem exact_verifier_convex {n : Nat} {s m t : UpState}
    (sV : Verify n s) (tV : Verify n t) (sm : Incl s m) (mt : Incl m t) : Verify n m :=
  ⟨fun k h => tV.1 k (mt k h),fun k h => sm k (sV.2 k h)⟩

theorem exact_verification_distinguishes_occurrence_indices {n m : Nat}
    {s : UpState} (vn : Verify n s) (vm : Verify m s) : n = m := by
  apply tail_occurrence_distinction
  exact ⟨fun k h=>vm.1 k (vn.2 k h),fun k h=>vn.1 k (vm.2 k h)⟩

-- This is a purely symbolic source-index pattern, NOT actual H grants.
-- It tests implication from source-order embedding and exact truthmaking
-- axioms alone. EVERY label has a proper prior semantic state and its own
-- irreducible exact verifier; none attains the common lower envelope.
def SymbolicSource (i j : Nat) : Prop := i = j+1

theorem symbolic_source_reflects_strict_part {i j : Nat} (e : SymbolicSource i j) :
    Proper Incl (Tail i) (Tail j) := by
  cases e
  exact tail_has_proper_successor j

theorem every_symbolic_label_has_prior_distinct_irreducible_verifier (j : Nat) :
    ∃ i,SymbolicSource i j ∧ Verify i (Tail i) ∧ Proper Incl (Tail i) (Tail j) ∧
      CompletelyIrreducible.{0,w} Incl (Tail i) :=
  ⟨j+1,rfl,own_tail_exactly_verifies _,tail_has_proper_successor _,each_tail_completely_join_irreducible _⟩

#print axioms strict_source_part_from_occurrence_identity
#print axioms actual_attained_lower_envelope_has_connected_origin
#print axioms irreducible_actual_whole_contains_whole_equivalent_nonright
#print axioms irreducible_whole_excludes_verified_all_proper_fusion
#print axioms actual_irreducible_ancestor_with_proper_transfer_receipt_supplies_origin
#print axioms independently_productive_original_material_gives_origin
#print axioms arbitrary_union_is_fusion
#print axioms arbitrary_intersection_is_lower_envelope
#print axioms infinite_distributivity
#print axioms tail_has_proper_successor
#print axioms every_inhabited_upstate_has_inhabited_proper_part
#print axioms each_tail_completely_join_irreducible
#print axioms tail_occurrence_distinction
#print axioms tail_family_meet_is_bottom
#print axioms tail_image_never_attains_common_lower_envelope
#print axioms own_tail_exactly_verifies
#print axioms exact_verifier_fusion_closed
#print axioms exact_verifier_convex
#print axioms exact_verification_distinguishes_occurrence_indices
#print axioms symbolic_source_reflects_strict_part
#print axioms every_symbolic_label_has_prior_distinct_irreducible_verifier
end ExactOccurrence
