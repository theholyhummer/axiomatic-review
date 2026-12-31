import Init
namespace OracleSource
universe u v w
variable {J : Type u}

-- Abstract uniform relative coding construction, using the usual
-- parameter theorem (s-m-n) and a code for the indicated effective
-- transformed evaluation. This formalizes the fixed index construction,
-- not universal arithmetization of the actual manuscript.
structure OracleNumbering (O : Type v) where
  Eval : O → Nat → Nat → Nat → Prop
  Eval2 : O → Nat → Nat → Nat → Nat → Prop
  specialize : Nat → Nat → Nat
  parameter : ∀ o p a x y,Eval o (specialize p a) x y ↔ Eval2 o p a x y

theorem uniform_relative_fixed_index {O : Type v} (n : OracleNumbering O)
    (F : Nat → Nat) (d : Nat)
    (transformed : ∀ o a x y,n.Eval2 o d a x y ↔ n.Eval o (F (n.specialize a a)) x y) :
    ∃ e,∀ o x y,n.Eval o e x y ↔ n.Eval o (F e) x y :=
  ⟨n.specialize d d,fun o x y=>(n.parameter o d d x y).trans (transformed o d x y)⟩

-- Equality of partial evaluations never implies a positive/halting output.
theorem fixed_index_does_not_supply_halting {O : Type v} (n : OracleNumbering O)
    (F : Nat → Nat) (e : Nat) (fixed : ∀ o x y,n.Eval o e x y ↔ n.Eval o (F e) x y)
    (o : O) (x : Nat) (noOutput : ∀ y,¬n.Eval o (F e) x y) : ∀ y,¬n.Eval o e x y :=
  fun y h=>noOutput y ((fixed o x y).1 h)

-- Finite oracle transcripts: a proof/computation replay in the SAME fixed
-- account requires the same actual replies to its queried tokens.
def TranscriptValid {Q : Type u} (answer : Q → Bool) (trace : List (Q × Bool)) : Prop :=
  ∀ q b,(q,b) ∈ trace → answer q = b

def TranscriptAgreement {Q : Type u} (a b : Q → Bool) (trace : List (Q × Bool)) : Prop :=
  ∀ q v,(q,v) ∈ trace → a q = b q

theorem finite_transcript_preserved_by_query_agreement {Q : Type u}
    (a b : Q → Bool) (trace : List (Q × Bool)) (agree : TranscriptAgreement a b trace) :
    TranscriptValid a trace ↔ TranscriptValid b trace :=
  ⟨fun h q v m=>(agree q v m).symm.trans (h q v m),
    fun h q v m=>(agree q v m).trans (h q v m)⟩

theorem changed_reply_blocks_old_trace_replay {Q : Type u}
    (old new : Q → Bool) (trace : List (Q × Bool)) (hNew : TranscriptValid new trace)
    (q : Q) (b : Bool) (asked : (q,b) ∈ trace) (changed : old q ≠ new q) :
    ¬ TranscriptValid old trace :=
  fun hOld=>changed ((hOld q b asked).trans (hNew q b asked).symm)

-- Pure INFORMATION bound, not a model of actual normative H: finitely many
-- edge-oracle replies cannot uniformly certify absence of all incoming
-- edges over an unrestricted domain of Nat edge-oracles.
abbrev EdgeOracle := Nat → Nat → Bool
def AgreeEdges (a b : EdgeOracle) (trace : List (Nat × Nat)) : Prop :=
  ∀ i j,(i,j) ∈ trace → a i j = b i j
def NoIncoming (a : EdgeOracle) (t : Nat) : Prop := ∀ i,a i t = false

def boundFirst : List (Nat × Nat) → Nat
| [] => 0
| p::ps => p.1 + boundFirst ps

theorem listed_first_bounded (trace : List (Nat × Nat)) (i j : Nat)
    (h : (i,j) ∈ trace) : i ≤ boundFirst trace := by
  induction h with
  | head as => exact Nat.le_add_right _ _
  | tail b mem ih => exact Nat.le_trans ih (Nat.le_add_left _ _)

def overrideEdge (a : EdgeOracle) (source target : Nat) : EdgeOracle :=
  fun i j => if i=source ∧ j=target then true else a i j

theorem override_unqueried_incoming_edge (a : EdgeOracle) (t : Nat) (trace : List (Nat × Nat)) :
    ∃ b : EdgeOracle,AgreeEdges a b trace ∧ ¬ NoIncoming b t := by
  let fresh := boundFirst trace + 1
  refine ⟨overrideEdge a fresh t,?_,?_⟩
  · intro i j m
    have le := listed_first_bounded trace i j m
    have ne : i ≠ fresh := by
      intro eq
      rw [eq] at le
      exact Nat.not_succ_le_self (boundFirst trace) le
    change a i j = (if i=fresh ∧ j=t then true else a i j)
    rw [if_neg (fun h=>ne h.1)]
  · intro empty
    have q := empty fresh
    change (if fresh=fresh ∧ t=t then true else a fresh t) = false at q
    rw [if_pos ⟨rfl,rfl⟩] at q
    cases q

theorem finite_atomic_edge_trace_no_uniform_root_certificate (a : EdgeOracle) (t : Nat)
    (trace : List (Nat × Nat)) :
    ¬ (∀ b : EdgeOracle,AgreeEdges a b trace → NoIncoming b t) := by
  intro verify
  rcases override_unqueried_incoming_edge a t trace with ⟨b,agree,notRoot⟩
  exact notRoot (verify b agree)

-- NORMATIVE SOURCE formalization. H and N are actual original grants,
-- independently certified; no bit answer by itself is a normative right.
structure Network (J : Type u) where
  H : J → Prop
  N : J → J → Prop
  actualEdge : ∀ i j,N i j → H i ∧ H j
variable (G : Network J)
inductive Path : J → J → Prop
| refl (x : J) : Path x x
| cons {a b c : J} : G.N a b → Path b c → Path a c
inductive Anc : J → J → Prop
| edge {a b : J} : G.N a b → Anc a b
| join {a b c : J} : Anc a b → Anc b c → Anc a c

def A (x : J) : Prop := G.H x ∧ ∀ s,¬G.N s x
def B (t : J) : Prop := ∃ r,A G r ∧ Path G r t
def GrantClass : Prop := ∀ x,G.H x → (∀ s,¬G.N s x) ∨ ∃ s,G.N s x

theorem path_compose {a b c : J} (p : Path G a b) (q : Path G b c) : Path G a c := by
  induction p with
  | refl => exact q
  | cons e _ ih => exact Path.cons e (ih q)

theorem root_transport {i t : J} (h : B G i) (e : G.N i t) : B G t := by
  rcases h with ⟨r,ar,p⟩
  exact ⟨r,ar,path_compose G p (Path.cons e (Path.refl t))⟩

theorem actual_ancestor {i j : J} (p : Anc G i j) : G.H i ∧ G.H j := by
  induction p with
  | edge e => exact G.actualEdge _ _ e
  | join _ _ h1 h2 => exact ⟨h1.1,h2.2⟩

-- Conventional Nat oracle coding of the FULL relevant original domain.
-- Actual arbitrary/opaque material need not have this representation.
-- An injection is a substantive requirement, not just arbitrary naming.
structure Coding (J : Type u) where
  label : J → Nat
  decode : Nat → Option J
  roundtrip : ∀ x,decode (label x) = some x

theorem faithful_coding_injective (C : Coding J) {x y : J} (e : C.label x = C.label y) : x = y := by
  have h := congrArg C.decode e
  rw [C.roundtrip,C.roundtrip] at h
  exact Option.some.inj h

-- Fixed proof-bearing oracle: rootYes is NOT truth of B. Every positive
-- root token contains the actual source-free ORIGINAL grant receipt (H and
-- absence of all original incoming N), not finite failure to find an edge.
-- Edge tokens certify the EXACT original operative role; not bare graph
-- connectivity or a different proof of the same proposition. Boolean query
-- alone does not certify anything; rootSound/edgeSound are material proofs.
structure CertifiedSourceOracle (G : Network J) (C : Coding J) where
  rootYes : Nat → Bool
  edgeYes : Nat → Nat → Bool
  rootSound : ∀ n,rootYes n = true → ∃ x,C.decode n = some x ∧ A G x
  rootComplete : ∀ x,A G x → rootYes (C.label x) = true
  edgeSound : ∀ n m,edgeYes n m = true →
    ∃ x y,C.decode n = some x ∧ C.decode m = some y ∧ G.N x y
  edgeComplete : ∀ x y,G.N x y → edgeYes (C.label x) (C.label y) = true

inductive CodePath {C : Coding J} (O : CertifiedSourceOracle G C) : Nat → Nat → Prop
| refl (n : Nat) : CodePath O n n
| cons {a b c : Nat} : O.edgeYes a b = true → CodePath O b c → CodePath O a c

theorem decode_verified_path {C : Coding J} (O : CertifiedSourceOracle G C)
    {a b : Nat} (p : CodePath G O a b) (x : J) (dx : C.decode a = some x) :
    ∃ y,C.decode b = some y ∧ Path G x y := by
  induction p generalizing x with
  | refl n => exact ⟨x,dx,Path.refl x⟩
  | cons e _ ih =>
    rcases O.edgeSound _ _ e with ⟨i,j,di,dj,n⟩
    have eq : x=i := Option.some.inj (dx.symm.trans di)
    subst i
    rcases ih j dj with ⟨y,dy,path⟩
    exact ⟨y,dy,Path.cons n path⟩

theorem encode_actual_path {C : Coding J} (O : CertifiedSourceOracle G C)
    {x y : J} (p : Path G x y) : CodePath G O (C.label x) (C.label y) := by
  induction p with
  | refl => exact CodePath.refl _
  | cons e _ ih => exact CodePath.cons (O.edgeComplete _ _ e) ih

def walkCheck (edge : Nat → Nat → Bool) (a t : Nat) : List Nat → Bool
| []=>decide (a=t)
| b::rest=>edge a b && walkCheck edge b t rest

def candidateCheck {C : Coding J} (O : CertifiedSourceOracle G C) (t : J) : List Nat → Bool
| [] => false
| r::rest => O.rootYes r && walkCheck O.edgeYes r (C.label t) rest

theorem bool_and_true_parts {a b : Bool} (h : (a && b)=true) : a=true ∧ b=true := by
  cases a <;> cases b <;> cases h <;> exact ⟨rfl,rfl⟩

theorem bool_and_true_build {a b : Bool} (ha : a=true) (hb : b=true) : (a && b)=true := by
  rw [ha,hb]
  rfl

theorem walk_check_sound {C : Coding J} (O : CertifiedSourceOracle G C)
    (rest : List Nat) (a t : Nat) (ok : walkCheck O.edgeYes a t rest = true) : CodePath G O a t := by
  induction rest generalizing a with
  | nil =>
    have eq : a=t := of_decide_eq_true ok
    subst t
    exact CodePath.refl _
  | cons b rest ih =>
    have h : O.edgeYes a b = true ∧ walkCheck O.edgeYes b t rest = true := bool_and_true_parts ok
    exact CodePath.cons h.1 (ih b h.2)

theorem walk_check_complete {C : Coding J} (O : CertifiedSourceOracle G C)
    {a t : Nat} (p : CodePath G O a t) : ∃ rest,walkCheck O.edgeYes a t rest = true := by
  induction p with
  | refl => exact ⟨[],decide_eq_true rfl⟩
  | @cons a b c e p ih =>
    rcases ih with ⟨rs,ok⟩
    exact ⟨b::rs,bool_and_true_build e ok⟩

theorem candidate_check_sound {C : Coding J} (O : CertifiedSourceOracle G C) (t : J)
    (candidate : List Nat) (ok : candidateCheck G O t candidate = true) : B G t := by
  cases candidate with
  | nil => cases ok
  | cons r rs =>
    have h : O.rootYes r = true ∧ walkCheck O.edgeYes r (C.label t) rs = true := bool_and_true_parts ok
    rcases O.rootSound r h.1 with ⟨x,dx,ax⟩
    rcases decode_verified_path G O (walk_check_sound G O rs r (C.label t) h.2) x dx with ⟨y,dy,path⟩
    have eq : y=t := Option.some.inj (dy.symm.trans (C.roundtrip t))
    subst y
    exact ⟨x,ax,path⟩

theorem candidate_check_complete {C : Coding J} (O : CertifiedSourceOracle G C)
    (t : J) (h : B G t) : ∃ candidate,candidateCheck G O t candidate = true := by
  rcases h with ⟨r,ar,p⟩
  rcases walk_check_complete G O (encode_actual_path G O p) with ⟨rs,ok⟩
  exact ⟨C.label r::rs,bool_and_true_build (O.rootComplete r ar) ok⟩

-- Effective bounded search of an enumeration of finite proof/path codes.
-- Positive return iff some actual certified root path exists. No proof of
-- total termination at all actual H targets is implied.
def search (check : Nat → Bool) : Nat → Option Nat
| 0 => if check 0 then some 0 else none
| n+1 => match search check n with
  | some k => some k
  | none => if check (n+1) then some (n+1) else none

theorem bounded_search_sound (check : Nat → Bool) (fuel : Nat) {k : Nat}
    (h : search check fuel = some k) : check k = true := by
  induction fuel generalizing k with
  | zero =>
    cases chk : check 0 with
    | false =>
      rw [search,chk] at h
      cases h
    | true =>
      rw [search,chk] at h
      cases h
      exact chk
  | succ n ih =>
    cases hs : search check n with
    | none =>
      cases chk : check (n+1) with
      | false =>
        rw [search,hs,chk] at h
        cases h
      | true =>
        rw [search,hs,chk] at h
        cases h
        exact chk
    | some l =>
      rw [search,hs] at h
      cases h
      exact ih hs

theorem bounded_search_none_excludes_checked_candidates (check : Nat → Bool) (fuel : Nat)
    (h : search check fuel = none) (k : Nat) (le : k ≤ fuel) : check k = false := by
  induction fuel generalizing k with
  | zero =>
    have eq : k=0 := Nat.eq_zero_of_le_zero le
    subst k
    cases hc : check 0 with
    | false => rfl
    | true =>
      rw [search,hc] at h
      cases h
  | succ n ih =>
    cases hs : search check n with
    | some l =>
      rw [search,hs] at h
      cases h
    | none =>
      cases hc : check (n+1) with
      | true =>
        rw [search,hs,hc] at h
        cases h
      | false =>
        rcases Nat.lt_or_eq_of_le le with lt | eq
        · exact ih hs k (Nat.le_of_lt_succ lt)
        · subst k
          exact hc

theorem actual_valid_candidate_will_be_found (check : Nat → Bool) (i : Nat) (h : check i = true) :
    ∃ k,search check i = some k := by
  cases hs : search check i with
  | none =>
    have bad := bounded_search_none_excludes_checked_candidates check i hs i (Nat.le_refl i)
    rw [h] at bad
    cases bad
  | some k => exact ⟨k,rfl⟩

-- A surjective effective enumeration of ALL finite candidate lists is an
-- independent elementary coding receipt. The checker accesses ORIGINAL
-- verified root/edge tokens, not an oracle answering B.
theorem certified_root_semisearch_iff_original_B {C : Coding J}
    (O : CertifiedSourceOracle G C) (t : J) (enumerate : Nat → List Nat)
    (cover : ∀ xs,∃ n,enumerate n = xs) :
    (∃ fuel k,search (fun n=>candidateCheck G O t (enumerate n)) fuel = some k) ↔ B G t := by
  constructor
  · intro h
    rcases h with ⟨fuel,k,found⟩
    exact candidate_check_sound G O t (enumerate k) (bounded_search_sound _ fuel found)
  · intro h
    rcases candidate_check_complete G O t h with ⟨xs,ok⟩
    rcases cover xs with ⟨n,eq⟩
    have hc : candidateCheck G O t (enumerate n) = true := by rw [eq];exact ok
    rcases actual_valid_candidate_will_be_found (fun n=>candidateCheck G O t (enumerate n)) n hc with ⟨k,found⟩
    exact ⟨n,k,found⟩

-- Finite proof traces of a FIXED, proof-bearing primitive material oracle.
-- `Meaning` is used EXTERNALLY to verify accepted operations, not a global
-- truth predicate internal to the syntax/template. The actual primitive
-- leaf and each preservation law must be independently certified.
structure OracleAccount (J : Type u) where
  Q : Type v
  Formula : Type w
  answer : Q → Bool
  Meaning : J → Formula → Prop
  Leaf : J → Q → Formula → Prop
  Unary : J → Formula → Formula → Prop
  Binary : J → Formula → Formula → Formula → Prop
  verifiedLeaf : ∀ x q f,answer q = true → Leaf x q f → Meaning x f
  verifiedUnary : ∀ x f g,Unary x f g → Meaning x f → Meaning x g
  verifiedBinary : ∀ x f g h,Binary x f g h → Meaning x f → Meaning x g → Meaning x h

inductive Trace (T : OracleAccount J) : J → T.Formula → Prop
| query {x q f} : T.answer q=true → T.Leaf x q f → Trace T x f
| unary {x f g} : T.Unary x f g → Trace T x f → Trace T x g
| binary {x f g h} : T.Binary x f g h → Trace T x f → Trace T x g → Trace T x h

theorem oracle_trace_external_verification (T : OracleAccount J) {x : J} {f : T.Formula}
    (receipt : Trace T x f) : T.Meaning x f := by
  induction receipt with
  | query ans leaf => exact T.verifiedLeaf _ _ _ ans leaf
  | unary law _ ih => exact T.verifiedUnary _ _ _ law ih
  | binary law _ _ ih1 ih2 => exact T.verifiedBinary _ _ _ _ law ih1 ih2

-- A fixed finite proof-code validator is sound when its accepted codes
-- decode to these ORIGINAL certified material traces. Reverse encoding of
-- an arbitrary actual opaque semantic receipt is not assumed.
structure FixedProofCodes (T : OracleAccount J) where
  FormulaAt : Nat → J → T.Formula
  Accepts : Nat → J → Nat → Prop
  decodeAccepted : ∀ e x p,Accepts e x p → Trace T x (FormulaAt e x)

def Prov {T : OracleAccount J} (C : FixedProofCodes T) (e : Nat) (x : J) : Prop :=
  ∃ p,C.Accepts e x p

def Z {T : OracleAccount J} (C : FixedProofCodes T) (e : Nat) (x : J) : Prop :=
  T.Meaning x (C.FormulaAt e x)

theorem fixed_oracle_external_proof_soundness {T : OracleAccount J} (C : FixedProofCodes T)
    (e : Nat) (x : J) (p : Prov C e x) : Z C e x := by
  rcases p with ⟨code,accepted⟩
  exact oracle_trace_external_verification T (C.decodeAccepted e x code accepted)

-- Formal proof-template realization for this SAME proof-code predicate and
-- exact original strict-source relation. A fixed index from the recursion
-- theorem alone supplies no such source-faithful material interpretation.
def Box (R : J → J → Prop) (x : J) (P : J → Prop) : Prop := ∀ y,R y x → P y

theorem B_progress (cl : GrantClass G) (x : J) (hx : G.H x) :
    Box (Anc G) x (B G) → B G x := by
  intro bx
  rcases cl x hx with dir | tr
  · exact ⟨x,⟨hx,dir⟩,Path.refl x⟩
  · rcases tr with ⟨s,edge⟩
    exact root_transport G (bx s (Anc.edge edge)) edge

-- New oracle synthesis: external soundness of the chosen proof predicate
-- is DERIVED by verified oracle traces, not postulated as global reflection.
-- Local diagonal and actual progress then construct the one theorem Z.
theorem verified_oracle_soundness_constructs_single_Z
    (cl : GrantClass G) {t : J} {T : OracleAccount J} (C : FixedProofCodes T) (e : Nat)
    (diagonal : ∀ y,Anc G y t → (Z C e y ↔ (Box (Anc G) y (Prov C e) → B G y))) :
    Box (Anc G) t (Z C e) := by
  intro y yt
  apply (diagonal y yt).2
  intro bp
  apply B_progress G cl y (actual_ancestor G yt).1
  intro i iy
  have it := Anc.join iy yt
  have zi := fixed_oracle_external_proof_soundness C e i (bp i iy)
  exact (diagonal i it).1 zi (fun j ji=>bp j (Anc.join ji iy))

-- Exact one-theorem prior-language internalization: same FIXED checker
-- accepts the proof of the just constructed theorem. This receipt is not
-- delivered by the external trace soundness theorem or by an oracle bit.
theorem actual_root_from_same_oracle_internalized_single_Z
    (cl : GrantClass G) {t : J} (actual : G.H t) {T : OracleAccount J}
    (C : FixedProofCodes T) (e : Nat)
    (diagonal : ∀ y,Anc G y t → (Z C e y ↔ (Box (Anc G) y (Prov C e) → B G y)))
    (internalizeOne : Box (Anc G) t (Z C e) → Box (Anc G) t (Prov C e)) : B G t := by
  have boxZ := verified_oracle_soundness_constructs_single_Z G cl C e diagonal
  have boxP := internalizeOne boxZ
  apply B_progress G cl t actual
  intro y yt
  exact (diagonal y yt).1 (boxZ y yt) (fun i iy=>boxP i (Anc.join iy yt))

-- Concrete alternative receipt: independently given construction of an
-- accepted TRACE of the single theorem in the SAME frozen material account,
-- plus serialization/encoding receipt for that trace into its fixed codes.
-- That positive compiler yields the same full original result, without
-- demanding completeness for any other true proposition.
theorem actual_root_from_same_oracle_trace_compiler
    (cl : GrantClass G) {t : J} (actual : G.H t) {T : OracleAccount J}
    (C : FixedProofCodes T) (e : Nat)
    (diagonal : ∀ y,Anc G y t → (Z C e y ↔ (Box (Anc G) y (Prov C e) → B G y)))
    (constructTrace : Box (Anc G) t (Z C e) → ∀ y,Anc G y t → Trace T y (C.FormulaAt e y))
    (serializeThis : ∀ y,Anc G y t → Trace T y (C.FormulaAt e y) → Prov C e y) : B G t :=
  actual_root_from_same_oracle_internalized_single_Z G cl actual C e diagonal
    (fun bz y p=>serializeThis y p (constructTrace bz y p))

#print axioms uniform_relative_fixed_index
#print axioms fixed_index_does_not_supply_halting
#print axioms finite_transcript_preserved_by_query_agreement
#print axioms changed_reply_blocks_old_trace_replay
#print axioms listed_first_bounded
#print axioms override_unqueried_incoming_edge
#print axioms finite_atomic_edge_trace_no_uniform_root_certificate
#print axioms path_compose
#print axioms root_transport
#print axioms actual_ancestor
#print axioms faithful_coding_injective
#print axioms decode_verified_path
#print axioms encode_actual_path
#print axioms bool_and_true_parts
#print axioms bool_and_true_build
#print axioms walk_check_sound
#print axioms walk_check_complete
#print axioms candidate_check_sound
#print axioms candidate_check_complete
#print axioms bounded_search_sound
#print axioms bounded_search_none_excludes_checked_candidates
#print axioms actual_valid_candidate_will_be_found
#print axioms certified_root_semisearch_iff_original_B
#print axioms oracle_trace_external_verification
#print axioms fixed_oracle_external_proof_soundness
#print axioms B_progress
#print axioms verified_oracle_soundness_constructs_single_Z
#print axioms actual_root_from_same_oracle_internalized_single_Z
#print axioms actual_root_from_same_oracle_trace_compiler
end OracleSource
