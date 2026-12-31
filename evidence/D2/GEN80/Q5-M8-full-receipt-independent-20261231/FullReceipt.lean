import Init
namespace FullReceipt
universe u v w z

-- The original actual rights and original actual working edges.
structure Network (J : Type u) where
  H : J → Prop
  N : J → J → Prop
  endpoints : ∀ s t,N s t → H s ∧ H t

variable {J : Type u} (G : Network J)

inductive Path : J → J → Prop
| refl (x : J) : Path x x
| cons {x y z : J} : G.N x y → Path y z → Path x z

def A (x : J) : Prop := G.H x ∧ ∀ s,¬G.N s x
def B (t : J) : Prop := ∃ r,A G r ∧ Path G r t
def Classified (t : J) : Prop := (∀ s,¬G.N s t) ∨ ∃ s,G.N s t

theorem compose {a b c : J} (p : Path G a b) (q : Path G b c) : Path G a c := by
  induction p with
  | refl => exact q
  | cons e _ ih => exact Path.cons e (ih q)

theorem propagate_root {s t : J} (root : B G s) (p : Path G s t) : B G t := by
  rcases root with ⟨r,h,p0⟩
  exact ⟨r,h,compose G p0 p⟩

-- Exact original local receipt is not a schematic H bit. The data
-- type R x is the independently verified OWN original grant operation,
-- its original material, permission, actual receipt, context, and
-- source-role identity. It is deliberately not assumed inductive.
variable (R : J → Type v)
structure LocalReceipt (x : J) where
  originalOperation : R x
  positiveRight : G.H x

-- Actual use relational data is indexed by full exact grant receipts:
-- require a proof-relevant receipt of the source's right working in
-- this original target application, not only eligibility/truth.
variable (Work : ∀ {s t : J}, LocalReceipt G R s → LocalReceipt G R t → Type w)

-- Complete actual certified ORIGINAL source-cone account.
-- Every occurrence on a real original path has its own full operation
-- receipt, and every actual original incoming N on that cone has a
-- recorded actual use receipt of EXACTLY those corresponding records.
-- No recursive ownership, inductive generation, or accessibility
-- assumed by this structure. This is general for already-verified
-- original accounts, NOT a new countermodel nor a creation of H.
structure ConeAccount (t : J) where
  localAt : ∀ {x},Path G x t → LocalReceipt G R x
  actualUse : ∀ {s x} (p : Path G x t) (e : G.N s x),
    Work (localAt (Path.cons e p)) (localAt p)

variable {R Work}

-- A complete source-cone receipt can be obtained by an exact
-- restriction of the original target account. All the source's own
-- operations and recursively upstream working receipts remain
-- available as part of its source cone; no invented derivation,
-- no finite enumeration, no new positive right.
def restrict {s t : J} (acct : ConeAccount G R Work t)
    (path : Path G s t) : ConeAccount G R Work s where
  localAt := fun p=>acct.localAt (compose G p path)
  actualUse := fun p e=>acct.actualUse (compose G p path) e

theorem restrict_preserves_original_operation {s t x : J}
    (acct : ConeAccount G R Work t) (p : Path G s t) (q : Path G x s) :
    ((restrict G acct p).localAt q).originalOperation =
    (acct.localAt (compose G q p)).originalOperation := rfl

theorem restrict_preserves_own_positive_witness {s t x : J}
    (acct : ConeAccount G R Work t) (p : Path G s t) (q : Path G x s) : G.H x :=
  ((restrict G acct p).localAt q).positiveRight

-- Strengthened source operand: whole verified ORIGINAL source-cone
-- account, including own original operation and all material receipts.
-- It is itself the exact original working source certificate, connected
-- to the actual original target material receipt by the typed Work data.
structure FullOperand {s t : J} (acct : ConeAccount G R Work t) (e : G.N s t) where
  sourceAccount : ConeAccount G R Work s
  sameOwn : sourceAccount.localAt (Path.refl s) =
    acct.localAt (Path.cons e (Path.refl t))
  actualSourceWork : Work (sourceAccount.localAt (Path.refl s)) (acct.localAt (Path.refl t))

def fullOperand {s t : J} (acct : ConeAccount G R Work t) (e : G.N s t) :
    FullOperand G acct e :=
  ⟨restrict G acct (Path.cons e (Path.refl t)),rfl,acct.actualUse (Path.refl t) e⟩

theorem full_operand_actual_right {s t : J} (acct : ConeAccount G R Work t)
    (e : G.N s t) : G.H s :=
  ((fullOperand G acct e).sourceAccount.localAt (Path.refl s)).positiveRight

theorem full_operand_has_exact_original_source_operation {s t : J}
    (acct : ConeAccount G R Work t) (e : G.N s t) :
    ((fullOperand G acct e).sourceAccount.localAt (Path.refl s)).originalOperation =
      (acct.localAt (Path.cons e (Path.refl t))).originalOperation := by
  rw [(fullOperand G acct e).sameOwn]

-- A full operand of a full operand is available, including the exact
-- actual prior-prior ORIGINAL operation. This is a finite lookup or
-- restriction operation on the same actual whole account, not a
-- nested inductively generated proof tree.
def priorOfFullOperand {r s t : J} (acct : ConeAccount G R Work t)
    (e : G.N s t) (f : G.N r s) :
    FullOperand G (fullOperand G acct e).sourceAccount f :=
  fullOperand G (fullOperand G acct e).sourceAccount f

theorem doubly_restricted_exact_original_operation {r s t x : J}
    (acct : ConeAccount G R Work t) (e : G.N s t) (f : G.N r s)
    (q : Path G x r) :
    ((priorOfFullOperand G acct e f).sourceAccount.localAt q).originalOperation =
    (acct.localAt (compose G (compose G q (Path.cons f (Path.refl s)))
      (Path.cons e (Path.refl t)))).originalOperation := rfl

-- The original source cone really is a proper restriction whenever
-- the original edge does not return. This is shape information,
-- NOT an accessibility/rank theorem for certificate objects.
def Cone (o x : J) : Prop := Path G x o
theorem source_cone_inclusion {s t : J} (e : G.N s t) :
    ∀ x,Cone G s x → Cone G t x :=
  fun _ p=>compose G p (Path.cons e (Path.refl t))

theorem strict_cone_restriction {s t : J} (e : G.N s t) (noReturn : ¬Path G t s) :
    (∀ x,Cone G s x → Cone G t x) ∧ ∃ x,Cone G t x ∧ ¬Cone G s x :=
  ⟨source_cone_inclusion G e,⟨t,Path.refl t,noReturn⟩⟩

-- Positive receipt theorem: genuinely accessible owned certificate
-- descent. No global source well-foundedness, finite proof size, or
-- all-branches termination presumed. One selected original source
-- full receipt inside an accessible certificate suffices.
variable {C : Type z}
variable (owner : C → J) (sub : C → C → Prop)

structure OwnedInterface where
  actual : ∀ c,G.H (owner c)
  classified : ∀ c,Classified G (owner c)
  selectedOwned :
    ∀ c,(∃ s,G.N s (owner c)) →
      ∃ d,sub d c ∧ G.N (owner d) (owner c)

theorem root_from_accessible_full_receipt (I : OwnedInterface G owner sub)
    (c : C) (acc : Acc sub c) : B G (owner c) := by
  induction acc with
  | intro c _ ih =>
    rcases I.classified c with direct | transferred
    · exact ⟨owner c,⟨I.actual c,direct⟩,Path.refl _⟩
    · rcases I.selectedOwned c transferred with ⟨d,proper,edge⟩
      exact propagate_root G (ih d proper) (Path.cons edge (Path.refl _))

theorem root_for_target_from_one_accessible_original_ancestor
    (I : OwnedInterface G owner sub) (c : C) (acc : Acc sub c)
    {t : J} (p : Path G (owner c) t) : B G t :=
  propagate_root G (root_from_accessible_full_receipt G owner sub I c acc) p

-- Strong membership-based version: if actual whole receipt objects are
-- in an independently well-founded membership/structural relation,
-- and the actual transferred case literally OWNS the preceding
-- full receipt as a proper member/subobject, this closes the target.
-- The independently warranted structural accessibility is essential.
theorem root_from_wellFounded_owned_certificate_structure
    (I : OwnedInterface G owner sub) (wf : WellFounded sub) (c : C) : B G (owner c) :=
  root_from_accessible_full_receipt G owner sub I c (wf.apply c)

-- Generated witness type allows ARBITRARY-ARITY branches, not only
-- finite proof trees. All joint actual materials remain verified in
-- the separate receipt data; for existence of one A path we need
-- only one chosen worked-right branch in each transferred constructor.
-- This is the positive theorem of an explicit OWNED receipt calculus,
-- not an assertion all native whole receipts are so generated.
variable (R)
inductive NestedReceipt : J → Type (max u (v+1))
| direct {x : J} (receipt : LocalReceipt G R x) (noPrior : ∀ s,¬G.N s x) :
    NestedReceipt x
| transferred {x : J} (receipt : LocalReceipt G R x)
    (Input : Type v) (choose : Input) (source : Input → J)
    (actualEdge : ∀ i,G.N (source i) x)
    (owned : ∀ i,NestedReceipt (source i)) :
    NestedReceipt x

theorem independently_generated_arbitrary_arity_receipt_root {x : J}
    (c : NestedReceipt G R x) : B G x := by
  induction c with
  | direct rec noPrior => exact ⟨_,⟨rec.positiveRight,noPrior⟩,Path.refl _⟩
  | transferred _ I choose source edge _ ih =>
      exact propagate_root G (ih choose) (Path.cons (edge choose) (Path.refl _))

-- Still weaker: just one actual owned subreceipt per transferred
-- level, with all other actual joint materials opaque and preserved
-- in the original local receipt. This does not model proof of
-- validity from one source; it models only the B-path certificate.
inductive SelectedReceipt : J → Type (max u v)
| direct {x : J} (receipt : LocalReceipt G R x) (noPrior : ∀ s,¬G.N s x) :
    SelectedReceipt x
| transferred {s t : J} (receipt : LocalReceipt G R t)
    (actualEdge : G.N s t) (owned : SelectedReceipt s) :
    SelectedReceipt t

theorem independently_generated_selected_receipt_root {x : J}
    (c : SelectedReceipt G R x) : B G x := by
  induction c with
  | direct r noPrior => exact ⟨_,⟨r.positiveRight,noPrior⟩,Path.refl _⟩
  | transferred _ edge _ ih =>
    exact propagate_root G ih (Path.cons edge (Path.refl _))

-- NATIVE D1A4001F shape issue. Proper inclusion of a scope of references
-- is not well-founded. This is a structural mathematical fact only,
-- not a model labeling arbitrary nodes actual normative H.
def Tail (k i : Nat) : Prop := k ≤ i
theorem strict_tail_scope (n : Nat) :
    (∀ i,Tail (n+1) i → Tail n i) ∧ ∃ i,Tail n i ∧ ¬Tail (n+1) i :=
  ⟨fun _ h=>Nat.le_trans (Nat.le_succ n) h,⟨n,Nat.le_refl _,Nat.not_succ_le_self n⟩⟩

theorem inaccessible_successor_scope (n : Nat) :
    ¬Acc (fun a b : Nat=>b < a) n := by
  intro ac
  induction ac with
  | intro n _ ih => exact ih (n+1) (Nat.lt_succ_self n)

end FullReceipt

#print axioms FullReceipt.compose
#print axioms FullReceipt.propagate_root
#print axioms FullReceipt.restrict_preserves_original_operation
#print axioms FullReceipt.restrict_preserves_own_positive_witness
#print axioms FullReceipt.fullOperand
#print axioms FullReceipt.full_operand_actual_right
#print axioms FullReceipt.full_operand_has_exact_original_source_operation
#print axioms FullReceipt.priorOfFullOperand
#print axioms FullReceipt.doubly_restricted_exact_original_operation
#print axioms FullReceipt.source_cone_inclusion
#print axioms FullReceipt.strict_cone_restriction
#print axioms FullReceipt.root_from_accessible_full_receipt
#print axioms FullReceipt.root_for_target_from_one_accessible_original_ancestor
#print axioms FullReceipt.root_from_wellFounded_owned_certificate_structure
#print axioms FullReceipt.independently_generated_arbitrary_arity_receipt_root
#print axioms FullReceipt.independently_generated_selected_receipt_root
#print axioms FullReceipt.strict_tail_scope
#print axioms FullReceipt.inaccessible_successor_scope
