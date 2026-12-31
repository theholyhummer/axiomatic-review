import Init
namespace SourceRecognition
universe u v w z
variable {J : Type u} {V : Type v} {W : J → Type w}
structure Network (J : Type u) where
  H : J → Prop
  N : J → J → Prop
  actualEdge : ∀ i j,N i j → H i ∧ H j
variable (G : Network J)
inductive Anc : J → J → Prop
| edge {i j : J} : G.N i j → Anc i j
| join {i j k : J} : Anc i j → Anc j k → Anc i k

def A (x : J) : Prop := G.H x ∧ ∀ i,¬ G.N i x
def B (x : J) : Prop := ∃ i,A G i ∧ (i=x ∨ Anc G i x)
def GrantClass : Prop := ∀ x,G.H x → (∀ s,¬ G.N s x) ∨ (∃ s,G.N s x)

theorem actual_ancestor {i j : J} (p : Anc G i j) : G.H i ∧ G.H j := by
  induction p with
  | edge e => exact G.actualEdge _ _ e
  | join _ _ ih1 ih2 => exact ⟨ih1.1,ih2.2⟩

theorem root_transport_original_edge {s t : J} (hs : B G s) (e : G.N s t) : B G t := by
  rcases hs with ⟨r,ar,eq | path⟩
  · subst r
    exact ⟨s,ar,Or.inr (Anc.edge e)⟩
  · exact ⟨r,ar,Or.inr (Anc.join path (Anc.edge e))⟩

-- Q2 M10 /2, /7-10; Q5 N* /1-6; Q4 t3 and M6 original replay.
-- The selected source's typed witness is given by the actual receipt. The
-- whole input and context predicates may be arbitrary/opaque, and include
-- joint conditions; they are NOT assumed independent of the selected H.
-- `attributed` means EXACT SAME grant occurrence, never bare rightAt v t.
structure OriginalTransfer (G : Network J) (V : Type v) (W : J → Type w) (t : J) where
  K : Type z
  nonempty : Nonempty K
  source : K → J
  originalWitness : ∀ k,W (source k)
  sourceEdge : ∀ k,G.N (source k) t
  now : V
  rightAt : V → J → Prop
  actualMatch : ∀ x,G.H x ↔ rightAt now x
  exactContext : V → Prop
  permission : V → Prop
  fullInputs : V → Prop
  attributed : V → Prop
  ctxNow : exactContext now
  permNow : permission now
  inputsNow : fullInputs now
  attrNow : attributed now
  materialRequires : ∀ v k,fullInputs v → rightAt v (source k)
  attributionRequires : ∀ v k,attributed v → rightAt v (source k)
  replay : ∀ v,exactContext v → permission v → fullInputs v → attributed v
  normativePreservation : ∀ v,exactContext v → permission v → fullInputs v → rightAt v t

-- Extract ONE actual source and its original witness, permission and
-- deletion test, without unfolding or enumerating other input branches.
theorem select_one_original_source {t : J} (d : OriginalTransfer.{u,v,w,z} G V W t) :
    ∃ (k : d.K) (token : W (d.source k)),token = d.originalWitness k ∧
      G.H (d.source k) ∧ G.H t ∧ G.N (d.source k) t ∧ d.permission d.now ∧
      (∀ v,¬d.rightAt v (d.source k) → ¬d.attributed v) := by
  rcases d.nonempty with ⟨k⟩
  have e := d.sourceEdge k
  have actual := G.actualEdge _ _ e
  exact ⟨k,d.originalWitness k,rfl,actual.1,actual.2,e,d.permNow,
    fun v absent attr => absent (d.attributionRequires v k attr)⟩

-- Direct truth-witness of the fact that the source right is ACTUAL, in the
-- same original occurrence. No right of recognizing this meta-fact created.
theorem source_actual_witness_excludes_decisive_denial {t : J}
    (d : OriginalTransfer.{u,v,w,z} G V W t) (k : d.K) :
    ¬ (G.H (d.source k) → False) :=
  fun deny => deny (G.actualEdge _ _ (d.sourceEdge k)).1

-- One-hole full-input continuation. No independent remainder is presumed:
-- the original complete witness, including all other/right-sensitive joint
-- guards, is supplied as ONE opaque predicate. The continuation may depend
-- on the selected right and is not extrapolated to a deleted-right field.
def Continuation {t : J} (d : OriginalTransfer.{u,v,w,z} G V W t) (k : d.K) (v : V) : Prop :=
  d.rightAt v (d.source k) → d.fullInputs v

theorem original_actual_continuation {t : J}
    (d : OriginalTransfer.{u,v,w,z} G V W t) (k : d.K) : Continuation G d k d.now :=
  fun _ => d.inputsNow

theorem deletion_destroys_exact_attribution_only {t : J}
    (d : OriginalTransfer.{u,v,w,z} G V W t) (k : d.K) (v : V)
    (delete : ¬ d.rightAt v (d.source k)) : ¬ d.attributed v :=
  fun attr => delete (d.attributionRequires v k attr)

-- Exact local factorization of SAME ORIGINAL grant attribution conditional
-- on a verified context, permission and complete-input continuation.
-- This is not a proof that a new/deleted evaluation satisfying those
-- conditions exists; that is exactly the residual field obligation.
theorem one_source_original_attribution_factorization {t : J}
    (d : OriginalTransfer.{u,v,w,z} G V W t) (k : d.K) (v : V)
    (ctx : d.exactContext v) (perm : d.permission v) (cont : Continuation G d k v) :
    d.attributed v ↔ d.rightAt v (d.source k) :=
  ⟨fun attr => d.attributionRequires v k attr,
    fun sr => d.replay v ctx perm (cont sr)⟩

theorem restore_exact_application_and_its_right {t : J}
    (d : OriginalTransfer.{u,v,w,z} G V W t) (k : d.K) (v : V)
    (ctx : d.exactContext v) (perm : d.permission v) (cont : Continuation G d k v)
    (sr : d.rightAt v (d.source k)) : d.attributed v ∧ d.rightAt v t :=
  ⟨d.replay v ctx perm (cont sr),d.normativePreservation v ctx perm (cont sr)⟩

-- A material witness for q and a separate actual proof-right of recognizing
-- q are different occurrences. The following interfaces record exactly
-- the actual binding and operative granting ROLE, not mere truth of q.
structure ActualRoles (G : Network J) where
  Binds : J → Prop
  WorkRight : J → J → Prop
  m1 : ∀ x,Binds x → G.H x
  edgeWorks : ∀ i j,G.N i j → WorkRight i j
  actualWorkingGrant : ∀ i j,G.H i → G.H j → WorkRight i j → G.N i j

structure DirectRecognitionGrant (G : Network J) (roles : ActualRoles G)
    (W : J → Type w) (Recognizes : J → J → Prop) (t : J) where
  source : J
  originalSource : G.N source t
  sourceWitness : W source
  recognition : J
  ofExactSource : Recognizes recognition source
  actualRecognitionBinding : roles.Binds recognition
  -- Actual recognition grant from material with no prior RIGHTS working
  -- as granting premises, not merely a direct witness of its content.
  sourceFreeRecognitionMaterial : ∀ p,¬ roles.WorkRight p recognition
  -- This very recognition RIGHT works in the original grant, not merely
  -- the witness/state, a new proof, a law-description or an external report.
  originalRecognitionRightUse : roles.WorkRight recognition t

theorem direct_recognition_material_supplies_actual_root
    {roles : ActualRoles G} {Recognizes : J → J → Prop} {t : J}
    (r : DirectRecognitionGrant G roles W Recognizes t) : B G t := by
  have hr := roles.m1 r.recognition r.actualRecognitionBinding
  have ht := (G.actualEdge _ _ r.originalSource).2
  have hA : A G r.recognition := ⟨hr,fun p e =>
    r.sourceFreeRecognitionMaterial p (roles.edgeWorks p r.recognition e)⟩
  exact ⟨r.recognition,hA,Or.inr (Anc.edge (roles.actualWorkingGrant _ _ hr ht
    r.originalRecognitionRightUse))⟩

-- Full original title conditional ONLY on verified actual direct
-- recognition receipts for every transferred grant in scope; no graph
-- well-foundedness. The universal receipt existence is NOT established.
theorem full_title_from_original_recognition_receipts
    (roles : ActualRoles G) (Recognizes : J → J → Prop)
    (cl : GrantClass G)
    (all : ∀ x,(∃ i,G.N i x) → Nonempty (DirectRecognitionGrant G roles W Recognizes x)) :
    ∀ x,G.H x → B G x := by
  intro x hx
  rcases cl x hx with direct | tr
  · exact ⟨x,⟨hx,direct⟩,Or.inl rfl⟩
  · rcases all x tr with ⟨rec⟩
    exact direct_recognition_material_supplies_actual_root G rec

-- Exact retrospective-recognition trap: deriving the permission/right of
-- recognizing from t's granted RIGHT, then reinserting it as an original
-- prior grant, creates a closed actual path. Pure external proof has no N.
-- The acyclicity premise is the native anti-return test for actual N only.
theorem retrospective_recognition_cannot_be_original_prior
    (noReturn : ∀ x,¬ Anc G x x) {t r : J}
    (recognitionActuallyDerivedFromOutput : Anc G t r)
    (recognitionActuallyGrantsOutput : G.N r t) : False :=
  noReturn t (Anc.join recognitionActuallyDerivedFromOutput (Anc.edge recognitionActuallyGrantsOutput))

-- -------- Prior-language DIAGONAL construction attempt --------
-- Source->target orientation; modal box quantifies over ORIGINAL strict
-- (nonempty path) source occurrences. No actual rights inferred from syntax.
def Box (R : J → J → Prop) (x : J) (P : J → Prop) : Prop := ∀ y,R y x → P y
def Trans (R : J → J → Prop) : Prop := ∀ a b c,R a b → R b c → R a c
def Phi (R : J → J → Prop) (P Z : J → Prop) (x : J) : Prop := Box R x Z → P x
def Phi2 (R : J → J → Prop) (P Z : J → Prop) (x : J) : Prop := Phi R P (Phi R P Z) x

theorem B_progress (cl : GrantClass G) (x : J) (hx : G.H x) :
    Box (Anc G) x (B G) → B G x := by
  intro bx
  rcases cl x hx with direct | tr
  · exact ⟨x,⟨hx,direct⟩,Or.inl rfl⟩
  · rcases tr with ⟨s,e⟩
    exact root_transport_original_edge G (bx s (Anc.edge e)) e

-- Concrete prior-language constructions: B and True; no added predicate,
-- code or truth schema. Under actual progress they are an exact two-cycle,
-- and False maps to True. Φ² fixes B and True, with B least and True greatest
-- pointwise on actual occurrences. No argument that the pair collapses.
theorem actual_Phi_B_is_top (cl : GrantClass G) (x : J) (hx : G.H x) :
    Phi (Anc G) (B G) (B G) x ↔ True :=
  ⟨fun _ => trivial,fun _ => B_progress G cl x hx⟩

theorem actual_Phi_top_is_B (x : J) : Phi (Anc G) (B G) (fun _ => True) x ↔ B G x :=
  ⟨fun h => h (fun _ _ => trivial),fun b _ => b⟩

theorem actual_Phi_false_is_top (cl : GrantClass G) (x : J) (hx : G.H x) :
    Phi (Anc G) (B G) (fun _ => False) x ↔ True :=
  ⟨fun _ => trivial,fun _ boxFalse => B_progress G cl x hx (fun y e=>False.elim (boxFalse y e))⟩

theorem actual_Phi2_B_fixed (cl : GrantClass G) (x : J) :
    Phi2 (Anc G) (B G) (B G) x ↔ B G x :=
  ⟨fun h => h (fun y p => B_progress G cl y (actual_ancestor G p).1),fun b _ => b⟩

theorem actual_Phi2_top_fixed (cl : GrantClass G) (x : J) (hx : G.H x) :
    Phi2 (Anc G) (B G) (fun _ => True) x ↔ True := by
  constructor
  · exact fun _=>trivial
  · intro _ h
    exact B_progress G cl x hx (fun y p => (actual_Phi_top_is_B G y).1 (h y p))

theorem actual_Phi2_false_is_B (cl : GrantClass G) (x : J) :
    Phi2 (Anc G) (B G) (fun _ => False) x ↔ B G x :=
  ⟨fun h=>h (fun y p=>(actual_Phi_false_is_top G cl y (actual_ancestor G p).1).2 trivial),fun b _=>b⟩

theorem B_is_least_among_actual_Phi2_fixed (S : J → Prop)
    (fixed : ∀ x,G.H x → (S x ↔ Phi2 (Anc G) (B G) S x)) :
    ∀ x,G.H x → B G x → S x :=
  fun x hx b => (fixed x hx).2 (fun _ => b)

theorem actual_two_cycle_collapse_iff_all_B (cl : GrantClass G) :
    (∀ x,G.H x → (Phi (Anc G) (B G) (B G) x ↔ B G x)) ↔ (∀ x,G.H x → B G x) :=
  ⟨fun h x hx => (h x hx).1 (B_progress G cl x hx),
    fun h x hx => ⟨fun _=>h x hx,fun _=>B_progress G cl x hx⟩⟩

-- Local restricted coding: ONE open template D(c,x), quote d, self-
-- substitution to closed code z. AllSources is a restricted interpretation
-- of the modal predicate on codes. No unrestricted truth predicate and
-- no global reflection. The crucial faithful evaluation law is ONLY for
-- that diagonal code at actual STRICT ancestors of the target.
structure LocalPriorCoding (R : J → J → Prop) (P : J → Prop) (t : J) where
  Code : Type v
  Template : Type w
  D : Template
  quote : Template → Code
  instantiate : Template → Code → Code
  diag : Code → Code
  Eval : Code → J → Prop
  OpenEval : Template → Code → J → Prop
  AllSources : Code → J → Prop
  selfSubstitution : diag (quote D) = instantiate D (quote D)
  substitutionCorrect : ∀ y,R y t →
    (Eval (instantiate D (quote D)) y ↔ OpenEval D (quote D) y)
  templateMeaning : ∀ y,R y t →
    (OpenEval D (quote D) y ↔ (AllSources (diag (quote D)) y → P y))
  sameOriginalSourceRealization : ∀ y,R y t →
    (AllSources (diag (quote D)) y ↔ Box R y (Eval (diag (quote D))))

theorem prior_code_diagonal_construction {R : J → J → Prop} {P : J → Prop} {t : J}
    (c : LocalPriorCoding.{u,v,w} R P t) :
    ∃ Z : J → Prop,∀ y,R y t → (Z y ↔ Phi R P Z y) := by
  refine ⟨c.Eval (c.diag (c.quote c.D)),?_⟩
  intro y p
  constructor
  · intro h bz
    have closed : c.Eval (c.instantiate c.D (c.quote c.D)) y := by
      rw [←c.selfSubstitution]
      exact h
    have opened := (c.substitutionCorrect y p).1 closed
    exact (c.templateMeaning y p).1 opened ((c.sameOriginalSourceRealization y p).2 bz)
  · intro hp
    have opened := (c.templateMeaning y p).2 (fun all => hp ((c.sameOriginalSourceRealization y p).1 all))
    have closed := (c.substitutionCorrect y p).2 opened
    rw [←c.selfSubstitution] at closed
    exact closed

-- Exact local proof without invoking GL as a pre-existing axiom.
theorem diagonal_local_reflection (R : J → J → Prop) (trans : Trans R)
    (P Z : J → Prop) (t : J)
    (fixed : ∀ y,R y t → (Z y ↔ Phi R P Z y)) :
    Box R t (fun y=>Box R y P→P y) → Box R t P := by
  intro progress
  have nested : ∀ x,R x t → Box R x Z → Box R x P := by
    intro x xt zx y yx
    exact (fixed y (trans y x t yx xt)).1 (zx y yx) (fun z zy=>zx z (trans z y x zy yx))
  have zt : Box R t Z := fun x xt => (fixed x xt).2 (fun zx=>progress x xt (nested x xt zx))
  exact fun y yt => (fixed y yt).1 (zt y yt) (fun z zy=>zt z (trans z y t zy yt))

theorem actual_root_from_faithful_prior_code (cl : GrantClass G) {t : J} (ht : G.H t)
    (code : LocalPriorCoding.{u,v,w} (Anc G) (B G) t) : B G t := by
  rcases prior_code_diagonal_construction code with ⟨Z,fixed⟩
  have progress : Box (Anc G) t (fun y=>Box (Anc G) y (B G)→B G y) :=
    fun y e=>B_progress G cl y (actual_ancestor G e).1
  have boxB := diagonal_local_reflection (Anc G) (fun _ _ _ p q=>Anc.join p q) (B G) Z t fixed progress
  exact B_progress G cl t ht boxB

-- Sharp conditional obstruction to a faithful prior code, without building
-- another model. When a transitive relation has an actual serial bad
-- subset S, a local template evaluator satisfying the above laws for
-- P=not S cannot exist. This is stronger than inability to find a name.
-- The theorem alone does NOT assert that native actual H has such an S.
theorem no_faithful_prior_diagonal_on_serial_bad_subset (R : J → J → Prop)
    (trans : Trans R) (S : J → Prop) (t : J) (bad : S t)
    (serial : ∀ x,S x → ∃ y,R y x ∧ S y) :
    ¬ Nonempty (LocalPriorCoding.{u,v,w} R (fun x => ¬ S x) t) := by
  intro haveCode
  rcases haveCode with ⟨code⟩
  rcases prior_code_diagonal_construction code with ⟨Z,fixed⟩
  have progress : Box R t (fun y=>Box R y (fun x=>¬ S x)→¬ S y) := by
    intro y _ boxP sy
    rcases serial y sy with ⟨q,e,sq⟩
    exact boxP q e sq
  have boxP := diagonal_local_reflection R trans (fun x=>¬S x) Z t fixed progress
  rcases serial t bad with ⟨q,e,sq⟩
  exact boxP q e sq

-- Stronger alternative: a FORMAL PROOF predicate in the open diagonal
-- template. Meaning is only the external interpretation of the chosen
-- formula at the actual occurrence; the template contains ProvAt, not
-- a truth/evaluation predicate. Diagonal substitution can be supplied by
-- ordinary arithmetic coding if the syntax/context predicates are really
-- representable. The ORIGINAL-source reflection is a SEPARATE proof.
structure LocalProofSyntax (R : J → J → Prop) (P : J → Prop) (t : J) where
  Code : Type v
  Template : Type w
  D : Template
  quote : Template → Code
  instantiate : Template → Code → Code
  diag : Code → Code
  ProvAt : Code → J → Prop
  Meaning : Code → J → Prop
  OpenMeaning : Template → Code → J → Prop
  selfSubstitution : diag (quote D) = instantiate D (quote D)
  substitutionCorrect : ∀ y,R y t →
    (Meaning (instantiate D (quote D)) y ↔ OpenMeaning D (quote D) y)
  templateMeaning : ∀ y,R y t →
    (OpenMeaning D (quote D) y ↔ (Box R y (ProvAt (diag (quote D))) → P y))

def diagonalCode {R : J → J → Prop} {P : J → Prop} {t : J}
    (c : LocalProofSyntax.{u,v,w} R P t) : c.Code := c.diag (c.quote c.D)

theorem proof_predicate_diagonal_equation {R : J → J → Prop} {P : J → Prop} {t : J}
    (c : LocalProofSyntax.{u,v,w} R P t) : ∀ y,R y t →
    (c.Meaning (diagonalCode c) y ↔ (Box R y (c.ProvAt (diagonalCode c)) → P y)) := by
  intro y p
  have sub := c.substitutionCorrect y p
  rw [←c.selfSubstitution] at sub
  exact sub.trans (c.templateMeaning y p)

-- Two EXACT boxed implications needed. Soundness propagates an actual
-- faithful formal proof to Z in the original state; completeness turns
-- actual Z there into a proof in the appropriate ORIGINAL account. Proof of
-- equal content in an alternative account cannot serve this role.
-- The interface only needs these implications at strict ancestors of t,
-- and only for the chosen diagonal code. No universal T/reflection scheme.
structure LocalProofReflection {R : J → J → Prop} {P : J → Prop} {t : J}
    (c : LocalProofSyntax.{u,v,w} R P t) where
  sound : ∀ y,R y t → Box R y (c.ProvAt (diagonalCode c)) → Box R y (c.Meaning (diagonalCode c))
  complete : ∀ y,R y t → Box R y (c.Meaning (diagonalCode c)) → Box R y (c.ProvAt (diagonalCode c))

theorem proof_diagonal_to_actual_formula_diagonal {R : J → J → Prop} {P : J → Prop} {t : J}
    (c : LocalProofSyntax.{u,v,w} R P t) (reflect : LocalProofReflection c) :
    ∃ Z : J → Prop,∀ y,R y t → (Z y ↔ Phi R P Z y) := by
  refine ⟨c.Meaning (diagonalCode c),?_⟩
  intro y p
  exact ⟨fun hz bz => (proof_predicate_diagonal_equation c y p).1 hz (reflect.complete y p bz),
    fun h => (proof_predicate_diagonal_equation c y p).2 (fun bp=>h (reflect.sound y p bp))⟩

-- An adequate POINTWISE source-specific realization suffices by transitive
-- strict ancestry. No assertion that arbitrary formal proofs are actual
-- grants or that every true predicate has an actual proof in that context.
theorem pointwise_actual_proof_reflection_gives_boxed {R : J → J → Prop}
    {P : J → Prop} {t : J} (c : LocalProofSyntax.{u,v,w} R P t) (trans : Trans R)
    (pointwise : ∀ y,R y t → (c.ProvAt (diagonalCode c) y ↔ c.Meaning (diagonalCode c) y)) :
    LocalProofReflection c :=
  ⟨fun y yt bp z zy => (pointwise z (trans z y t zy yt)).1 (bp z zy),
    fun y yt bz z zy => (pointwise z (trans z y t zy yt)).2 (bz z zy)⟩

theorem actual_root_from_formal_proof_diagonal_plus_exact_reflection
    (cl : GrantClass G) {t : J} (ht : G.H t)
    (c : LocalProofSyntax.{u,v,w} (Anc G) (B G) t) (reflect : LocalProofReflection c) : B G t := by
  rcases proof_diagonal_to_actual_formula_diagonal c reflect with ⟨Z,fixed⟩
  have progress : Box (Anc G) t (fun y=>Box (Anc G) y (B G)→B G y) :=
    fun y e=>B_progress G cl y (actual_ancestor G e).1
  have boxB := diagonal_local_reflection (Anc G) (fun _ _ _ p q=>Anc.join p q) (B G) Z t fixed progress
  exact B_progress G cl t ht boxB

-- Direction check at semantic predicate level, without asserting any model
-- of normative H or any real formal calculus whose proofs are True/False.
-- Z=P, Prov=True satisfies the proof-template equation and completeness,
-- independently of P. On a serial relation Z=True, Prov=False satisfies
-- it and soundness, independently of P. One direction of the bridge alone
-- does not transform the template into Z↔(Box Z→P).
theorem proof_template_completeness_direction_alone_identity (R : J → J → Prop) (P : J → Prop) :
    (∀ y,P y ↔ (Box R y (fun _=>True) → P y)) ∧ (∀ y,P y → True) :=
  ⟨fun _=>⟨fun p _=>p,fun h=>h (fun _ _=>trivial)⟩,fun _ _=>trivial⟩

theorem proof_template_soundness_direction_alone_serial_identity (R : J → J → Prop) (P : J → Prop)
    (serial : ∀ y,∃ z,R z y) :
    (∀ y,True ↔ (Box R y (fun _=>False) → P y)) ∧ (∀ _ : J,False → True) := by
  constructor
  · intro y
    refine ⟨fun _ bp=>?_,fun _=>trivial⟩
    rcases serial y with ⟨z,e⟩
    exact False.elim (bp z e)
  · exact fun _ _=>trivial

-- Sharper one-theorem route (no FULL truth-to-proof completeness): external
-- soundness for this one formal code and actual B-progress/transitivity
-- construct a proof of Z at each strict source. To close, the very theorem
-- just constructed must be internalized into the SAME fixed ProvAt account.
theorem proof_template_external_soundness_constructs_Z
    (cl : GrantClass G) {t : J}
    (c : LocalProofSyntax.{u,v,w} (Anc G) (B G) t)
    (sound : ∀ y,Anc G y t → (c.ProvAt (diagonalCode c) y → c.Meaning (diagonalCode c) y)) :
    Box (Anc G) t (c.Meaning (diagonalCode c)) := by
  intro y yt
  apply (proof_predicate_diagonal_equation c y yt).2
  intro bp
  apply B_progress G cl y (actual_ancestor G yt).1
  intro i iy
  have it := Anc.join iy yt
  have zi := sound i it (bp i iy)
  exact (proof_predicate_diagonal_equation c i it).1 zi (fun j ji=>bp j (Anc.join ji iy))

-- The premise is a compiler/verification receipt specifically for the
-- one constructed theorem Z on the cone, not every actual truth. A fixed
-- prior proof predicate must count the proof resulting from the compiler.
theorem actual_root_from_internalized_constructed_Z_only
    (cl : GrantClass G) {t : J} (ht : G.H t)
    (c : LocalProofSyntax.{u,v,w} (Anc G) (B G) t)
    (sound : ∀ y,Anc G y t → (c.ProvAt (diagonalCode c) y → c.Meaning (diagonalCode c) y))
    (internalizeThis : Box (Anc G) t (c.Meaning (diagonalCode c)) →
      Box (Anc G) t (c.ProvAt (diagonalCode c))) : B G t := by
  have boxZ := proof_template_external_soundness_constructs_Z G cl c sound
  have boxP := internalizeThis boxZ
  apply B_progress G cl t ht
  intro y yt
  exact (proof_predicate_diagonal_equation c y yt).1 (boxZ y yt)
    (fun i iy => boxP i (Anc.join iy yt))

-- A new/expanded proof checker for that one theorem is insufficient unless
-- a verified prior-language compiler puts this EXACT occurrence-indexed
-- theorem into the SAME earlier proof predicate. Q3 t6/t7 make this premise
-- substantive; matching formula or a later valid proof do not supply it.
theorem actual_root_from_conservative_compiler_of_one_Z
    (cl : GrantClass G) {t : J} (ht : G.H t)
    (c : LocalProofSyntax.{u,v,w} (Anc G) (B G) t)
    (sound : ∀ y,Anc G y t → (c.ProvAt (diagonalCode c) y → c.Meaning (diagonalCode c) y))
    (ExtendedProvesZ : J → Prop)
    (newInternalize : Box (Anc G) t (c.Meaning (diagonalCode c)) → Box (Anc G) t ExtendedProvesZ)
    (verifiedSamePriorCompile : ∀ y,Anc G y t → ExtendedProvesZ y → c.ProvAt (diagonalCode c) y) : B G t :=
  actual_root_from_internalized_constructed_Z_only G cl ht c sound
    (fun bz y yt => verifiedSamePriorCompile y yt (newInternalize bz y yt))

#print axioms actual_ancestor
#print axioms root_transport_original_edge
#print axioms select_one_original_source
#print axioms source_actual_witness_excludes_decisive_denial
#print axioms original_actual_continuation
#print axioms deletion_destroys_exact_attribution_only
#print axioms one_source_original_attribution_factorization
#print axioms restore_exact_application_and_its_right
#print axioms direct_recognition_material_supplies_actual_root
#print axioms full_title_from_original_recognition_receipts
#print axioms retrospective_recognition_cannot_be_original_prior
#print axioms B_progress
#print axioms actual_Phi_B_is_top
#print axioms actual_Phi_top_is_B
#print axioms actual_Phi_false_is_top
#print axioms actual_Phi2_B_fixed
#print axioms actual_Phi2_top_fixed
#print axioms actual_Phi2_false_is_B
#print axioms B_is_least_among_actual_Phi2_fixed
#print axioms actual_two_cycle_collapse_iff_all_B
#print axioms prior_code_diagonal_construction
#print axioms diagonal_local_reflection
#print axioms actual_root_from_faithful_prior_code
#print axioms no_faithful_prior_diagonal_on_serial_bad_subset
#print axioms proof_predicate_diagonal_equation
#print axioms proof_diagonal_to_actual_formula_diagonal
#print axioms pointwise_actual_proof_reflection_gives_boxed
#print axioms actual_root_from_formal_proof_diagonal_plus_exact_reflection
#print axioms proof_template_completeness_direction_alone_identity
#print axioms proof_template_soundness_direction_alone_serial_identity
#print axioms proof_template_external_soundness_constructs_Z
#print axioms actual_root_from_internalized_constructed_Z_only
#print axioms actual_root_from_conservative_compiler_of_one_Z
end SourceRecognition
