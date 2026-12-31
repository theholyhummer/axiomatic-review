/- Proof-object accessibility vs source-role-complete representation.
   Concatenate after the exact Q5-M8-SOURCE-INTERVENTION.lean.
   Source GEN81 e861517e2127a4eb530017039e3703a6e172e8ffd8b38f2de0c980a972f149e8.
   This is independent scientific evidence; no manuscript wording change. -/
namespace D2ProofObject
open D2Intervention
variable {P : Type} (N : Net P)
abbrev Packed := Sigma N.W

-- Exact positive proof object, together with actual grant occurrence.
def SourceObject (child parent : Packed N) : Prop :=
  ∃ e : N.Prior child.1 parent.1,
    child.2 = N.actualSource parent.1 parent.2 child.1 e

def actualChild (parent : Packed N) (q : P) (e : N.Prior q parent.1) :
    Packed N := ⟨q,N.actualSource parent.1 parent.2 q e⟩

theorem child_is_exact_operated_object (parent : Packed N) (q : P)
    (e : N.Prior q parent.1) :
    SourceObject N (actualChild N parent q e) parent := ⟨e,rfl⟩

-- Any accessible actual evidence object, with the exact local law
-- equality, produces the full source-role certificate. Arbitrary source
-- family arity is permitted and no graph rank is required.
noncomputable def from_accessibility
    (sameLaw : ∀ p (w : N.W p), N.applyGrant p (N.actualSource p w) = w)
    (x : Packed N) (a : Acc (SourceObject N) x) :
    ExactCertificate N x.1 x.2 := by
  induction a with
  | intro x _ ih =>
    cases N.mode x.1 with
    | inl direct => exact ExactCertificate.initial x.1 x.2 direct.down
    | inr src =>
      refine ExactCertificate.transfer x.1 x.2 src (sameLaw x.1 x.2) ?_
      intro q e
      exact ih (actualChild N x q e)
        (child_is_exact_operated_object N x q e)

theorem certificate_gives_accessibility (p : P) (w : N.W p)
    (cert : ExactCertificate N p w) :
    Acc (SourceObject N) (⟨p,w⟩ : Packed N) := by
  induction cert with
  | initial p w direct =>
    apply Acc.intro
    intro y hy
    obtain ⟨e,_⟩ := hy
    exact False.elim (direct y.1 e)
  | transfer p w src sameLaw cs ih =>
    apply Acc.intro
    intro y hy
    cases y with
    | mk q v =>
      obtain ⟨e,hv⟩ := hy
      change v = N.actualSource p w q e at hv
      have ee : (⟨q,v⟩ : Packed N) = actualChild N ⟨p,w⟩ q e :=
        congrArg (fun u : N.W q => (⟨q,u⟩ : Packed N)) hv
      exact ee.symm ▸ ih q e

theorem representation_exact_iff_object_accessibility
    (sameLaw : ∀ p (w : N.W p), N.applyGrant p (N.actualSource p w) = w)
    (p : P) (w : N.W p) :
    Nonempty (ExactCertificate N p w) ↔
      Acc (SourceObject N) (⟨p,w⟩ : Packed N) := by
  constructor
  · rintro ⟨c⟩
    exact certificate_gives_accessibility N p w c
  · intro a
    exact ⟨from_accessibility N sameLaw ⟨p,w⟩ a⟩

-- Accessibility alone implies the at-least-one-root title, even if
-- exact reconstruction of all witness components has not been shown.
theorem root_from_accessible_actual_object
    (x : Packed N) (a : Acc (SourceObject N) x) : Reach N x.1 := by
  induction a with
  | intro x _ ih =>
    cases N.mode x.1 with
    | inl d => exact Reach.origin ⟨⟨x.2⟩,d.down⟩
    | inr s =>
      exact Reach.step
        (ih (actualChild N x s.val s.property)
          (child_is_exact_operated_object N x s.val s.property))
        s.property

theorem opaque_grant_with_one_accessible_actual_material
    (x : Packed N) (q : P) (e : N.Prior q x.1)
    (a : Acc (SourceObject N) (actualChild N x q e)) :
    Reach N x.1 :=
  Reach.step (root_from_accessible_actual_object N (actualChild N x q e) a) e

-- Very weak sufficient proof-object condition: at each actual proof
-- object either the grant is direct or one actually used prior object
-- is demonstrably smaller in a well-founded proof-object relation.
-- Other source branches may be opaque or non-accessible.
theorem one_actual_proper_material_is_enough
    {M : Type} (r : M → M → Prop) (wf : WellFounded r)
    (size : Packed N → M)
    (oneProper : ∀ x : Packed N,
      (∀ q, ¬ N.Prior q x.1) ∨
        ∃ q, ∃ e : N.Prior q x.1, r (size (actualChild N x q e)) (size x))
    (x : Packed N) : Reach N x.1 := by
  have descend : ∀ m, ∀ y : Packed N, size y = m → Reach N y.1 := by
    intro m
    induction m using wf.induction with
    | h m ih =>
      intro y he
      cases oneProper y with
      | inl d => exact Reach.origin ⟨⟨y.2⟩,d⟩
      | inr prop =>
        obtain ⟨q,e,small⟩ := prop
        have step : r (size (actualChild N y q e)) m := he ▸ small
        exact Reach.step
          (ih (size (actualChild N y q e)) step (actualChild N y q e) rfl) e
  exact descend (size x) x rfl

theorem full_title_from_actual_object_accessibility
    (a : ∀ p (w : N.W p), Acc (SourceObject N) (⟨p,w⟩ : Packed N)) :
    ∀ p, Actual N p → Reach N p := by
  intro p hp
  obtain ⟨w⟩ := hp
  exact root_from_accessible_actual_object N ⟨p,w⟩ (a p w)

theorem accessibility_from_proof_object_measure
    {M : Type} (r : M → M → Prop) (wf : WellFounded r)
    (size : Packed N → M)
    (properActualSubobject : ∀ x y, SourceObject N y x → r (size y) (size x))
    (x : Packed N) : Acc (SourceObject N) x := by
  have allSub : ∀ m, ∀ y : Packed N, size y = m → Acc (SourceObject N) y := by
    intro m
    induction m using wf.induction with
    | h m ih =>
      intro y hy
      apply Acc.intro
      intro z hz
      have sm := properActualSubobject y z hz
      have sr : r (size z) m := hy ▸ sm
      exact ih (size z) sr z rfl
  exact allSub (size x) x rfl

end D2ProofObject
namespace D2ObjectStress
open D2Q5M8 D2Intervention D2ProofObject
open D2Q5M8.Point

-- Strengthening the EXISTING actual normative model to distinct
-- proof-carrying Type-valued evidence objects, not mere ranks.
-- The object has positive normative right and named actual source-right
-- witnesses, actual source-content data and opaque composite content.
structure Evidence (p : Point) where
  datum : Nat
  currentRight : H positive p
  contentProof : Content positive p
  actualMaterials : ∀ q, Prior q p → H positive q
  materialContents : ∀ q, Prior q p → Content positive q
  compositeContents : ∀ q, Content positive q

def primary : (p : Point) → {q : Point // Prior q p}
  | .chain n => ⟨chain (n+1), Prior.chainEdge n⟩
  | .guard => ⟨chain 1, Prior.oneToGuard⟩

def right_sources (p : Point) (w : H positive p) :
    ∀ q, Prior q p → H positive q :=
  (source_rights_equiv positive positive_coherent p).mp
    ((right_iff_license positive p).mp w)

-- The right and content of the selected source are recovered from the
-- named actual material fields of the parent, not from a new grant.
def extractEvidence (p : Point) (w : Evidence p)
    (q : Point) (e : Prior q p) : Evidence q :=
  let actualRight := w.actualMaterials q e
  ⟨w.datum,actualRight,w.materialContents q e,right_sources q actualRight,
    fun r _ => w.compositeContents r,w.compositeContents⟩

-- The local normative grant acts on the complete source-right family.
-- Its content is obtained by the actual proof-bearing operation.
def operateEvidence (p : Point)
    (ms : ∀ q, Prior q p → Evidence q) : Evidence p :=
  let hr := fun q e => (ms q e).currentRight
  let hc := fun q e => (ms q e).contentProof
  ⟨(ms (primary p).val (primary p).property).datum,
    local_law_preserves_right positive positive_coherent p hr,
    content_from_sources positive p hr hc,hr,hc,
    (ms (primary p).val (primary p).property).compositeContents⟩

def evidenceNet : Net Point where
  W := Evidence
  Prior := Prior
  applyGrant := operateEvidence
  actualSource := extractEvidence
  mode p := Sum.inr (primary p)

-- Exact Type-valued witness equality, not mere content equality.
-- Lean's proof fields are proof-irrelevant, but the datum is not.
theorem exact_operated_witness_identity (p : Point) (w : Evidence p) :
    evidenceNet.applyGrant p (evidenceNet.actualSource p w) = w := by
  cases w
  rfl

theorem actual_source_recovers_named_positive_material (p : Point)
    (w : Evidence p) (q : Point) (e : Prior q p) :
    (extractEvidence p w q e).currentRight = w.actualMaterials q e := rfl

theorem actual_source_recovers_named_content (p : Point)
    (w : Evidence p) (q : Point) (e : Prior q p) :
    (extractEvidence p w q e).contentProof = w.materialContents q e := rfl

theorem actual_source_preserves_data (p : Point)
    (w : Evidence p) (q : Point) (e : Prior q p) :
    (extractEvidence p w q e).datum = w.datum := rfl

-- Descriptions of witness values in the metalanguage, NOT new
-- independently operative root grants inside the modeled network.
def describedActualEvidence (p : Point) (k : Nat) : Evidence p :=
  ⟨k,positive_right p,positive_content p,(positive_all_grants p).2.1,
    (positive_all_grants p).2.2.1,positive_content⟩

theorem actual_objects_are_distinct (p : Point) :
    describedActualEvidence p 0 ≠ describedActualEvidence p 1 := by
  intro h
  have eq : (0 : Nat) = 1 := congrArg (fun x : Evidence p => x.datum) h
  contradiction

theorem every_positive_object_has_exact_actual_source (x : Packed evidenceNet) :
    ∃ y : Packed evidenceNet, SourceObject evidenceNet y x :=
  ⟨actualChild evidenceNet x (primary x.1).val (primary x.1).property,
    child_is_exact_operated_object evidenceNet x
      (primary x.1).val (primary x.1).property⟩

theorem no_accessible_actual_proof_object (x : Packed evidenceNet) :
    ¬ Acc (SourceObject evidenceNet) x := by
  intro a
  induction a with
  | intro x _ ih =>
    obtain ⟨y,h⟩ := every_positive_object_has_exact_actual_source x
    exact ih y h

theorem no_exact_source_role_complete_representation (p : Point) (w : Evidence p) :
    ¬ Nonempty (ExactCertificate evidenceNet p w) := by
  intro c
  exact no_accessible_actual_proof_object (⟨p,w⟩ : Packed evidenceNet)
    ((representation_exact_iff_object_accessibility evidenceNet
      exact_operated_witness_identity p w).mp c)

theorem no_original_evidence_point (p : Point) :
    ¬ Original evidenceNet p := by
  intro o
  exact o.2 (primary p).val (primary p).property

theorem no_root_for_positive_evidence_point (p : Point) :
    ¬ Reach evidenceNet p := by
  intro reach
  induction reach with
  | origin h => exact no_original_evidence_point _ h
  | step _ _ ih => exact ih

theorem no_one_proper_material_measure
    {M : Type} (r : M → M → Prop) (wf : WellFounded r)
    (size : Packed evidenceNet → M) :
    ¬ (∀ x : Packed evidenceNet,
      (∀ q, ¬ evidenceNet.Prior q x.1) ∨
        ∃ q, ∃ e : evidenceNet.Prior q x.1,
          r (size (actualChild evidenceNet x q e)) (size x)) := by
  intro prop
  let x : Packed evidenceNet := ⟨chain 0,describedActualEvidence (chain 0) 0⟩
  exact no_root_for_positive_evidence_point x.1
    (one_actual_proper_material_is_enough evidenceNet r wf size prop x)

theorem positive_actual_objects_and_exact_reconstruction_not_accessibility
    (p : Point) :
    (∃ w : Evidence p,
      evidenceNet.applyGrant p (evidenceNet.actualSource p w) = w ∧
      ¬ Acc (SourceObject evidenceNet) (⟨p,w⟩ : Packed evidenceNet)) :=
  ⟨describedActualEvidence p 0,exact_operated_witness_identity p _,
    no_accessible_actual_proof_object _⟩

end D2ObjectStress

#print axioms D2ProofObject.child_is_exact_operated_object
#print axioms D2ProofObject.from_accessibility
#print axioms D2ProofObject.certificate_gives_accessibility
#print axioms D2ProofObject.representation_exact_iff_object_accessibility
#print axioms D2ProofObject.root_from_accessible_actual_object
#print axioms D2ProofObject.opaque_grant_with_one_accessible_actual_material
#print axioms D2ProofObject.one_actual_proper_material_is_enough
#print axioms D2ProofObject.full_title_from_actual_object_accessibility
#print axioms D2ProofObject.accessibility_from_proof_object_measure
#print axioms D2ObjectStress.right_sources
#print axioms D2ObjectStress.extractEvidence
#print axioms D2ObjectStress.operateEvidence
#print axioms D2ObjectStress.exact_operated_witness_identity
#print axioms D2ObjectStress.actual_source_recovers_named_positive_material
#print axioms D2ObjectStress.actual_source_recovers_named_content
#print axioms D2ObjectStress.actual_source_preserves_data
#print axioms D2ObjectStress.actual_objects_are_distinct
#print axioms D2ObjectStress.every_positive_object_has_exact_actual_source
#print axioms D2ObjectStress.no_accessible_actual_proof_object
#print axioms D2ObjectStress.no_exact_source_role_complete_representation
#print axioms D2ObjectStress.no_original_evidence_point
#print axioms D2ObjectStress.no_root_for_positive_evidence_point
#print axioms D2ObjectStress.no_one_proper_material_measure
#print axioms D2ObjectStress.positive_actual_objects_and_exact_reconstruction_not_accessibility
