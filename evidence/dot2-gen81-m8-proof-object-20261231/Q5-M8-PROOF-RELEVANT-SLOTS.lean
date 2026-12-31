/- Additional proof-relevant actual source-slot stress test.
   Concatenate after Q5-M8-SOURCE-INTERVENTION.lean and Q5-M8-PROOF-OBJECT.lean.
   Each selected source's entire positive-right/content TOKEN is retained
   as Type-valued data by the operative grant, not only its Prop truth.
   Absence of an inductively smaller *whole source object*, including its
   own provenance, is the precise remaining condition. -/
namespace D2ProofRelevantSlots
open D2Q5M8 D2Intervention D2ProofObject D2ObjectStress
open D2Q5M8.Point

structure Token (p : Point) where
  payload : Nat
  right : H positive p
  content : Content positive p

structure RoleEvidence (p : Point) where
  current : Token p
  slots : ∀ q, Prior q p → Token q
  primaryMatch : current.payload =
    (slots (primary p).val (primary p).property).payload
  compositeContents : ∀ q, Content positive q

def sourceObject (p : Point) (w : RoleEvidence p)
    (q : Point) (e : Prior q p) : RoleEvidence q :=
  let token := w.slots q e
  let rights := right_sources q token.right
  ⟨token,fun r a => ⟨token.payload,rights r a,w.compositeContents r⟩,
    rfl,w.compositeContents⟩

def grantObject (p : Point) (ms : ∀ q, Prior q p → RoleEvidence q) :
    RoleEvidence p :=
  let rights := fun q e => (ms q e).current.right
  let contents := fun q e => (ms q e).current.content
  let selected := (ms (primary p).val (primary p).property).current
  ⟨⟨selected.payload,
    local_law_preserves_right positive positive_coherent p rights,
    content_from_sources positive p rights contents⟩,
    fun q e => (ms q e).current,rfl,
    (ms (primary p).val (primary p).property).compositeContents⟩

def roleNet : Net Point where
  W := RoleEvidence
  Prior := Prior
  applyGrant := grantObject
  actualSource := sourceObject
  mode p := Sum.inr (primary p)

-- Recover the exact proof-relevant token of this named source.
theorem source_role_token_exact (p : Point) (w : RoleEvidence p)
    (q : Point) (e : Prior q p) :
    (sourceObject p w q e).current = w.slots q e := rfl

-- EVERY actual input token, with its own datum and positive witnesses,
-- is kept in the output's named material slot. No other proof supplied
-- for that proposition is substituted.
theorem grant_retains_every_actual_token (p : Point)
    (ms : ∀ q, Prior q p → RoleEvidence q)
    (q : Point) (e : Prior q p) :
    (grantObject p ms).slots q e = (ms q e).current := rfl

theorem exact_role_object_reconstruction (p : Point) (w : RoleEvidence p) :
    roleNet.applyGrant p (roleNet.actualSource p w) = w := by
  cases w with
  | mk current slots matchp contents =>
    cases current with
    | mk datum right content =>
      change datum = (slots (primary p).val (primary p).property).payload at matchp
      subst datum
      rfl

def describedRoleEvidence (p : Point) (k : Nat) : RoleEvidence p :=
  ⟨⟨k,positive_right p,positive_content p⟩,
    fun q e => ⟨k,(positive_all_grants p).2.1 q e,
      (positive_all_grants p).2.2.1 q e⟩,
    rfl,positive_content⟩

theorem token_data_not_proof_irrelevant (p : Point) :
    (describedRoleEvidence p 0).current ≠ (describedRoleEvidence p 1).current := by
  intro he
  have eq : (0 : Nat) = 1 := congrArg (fun x : Token p => x.payload) he
  contradiction

theorem every_role_proof_has_actual_child (x : Packed roleNet) :
    ∃ y : Packed roleNet, SourceObject roleNet y x :=
  ⟨actualChild roleNet x (primary x.1).val (primary x.1).property,
    child_is_exact_operated_object roleNet x
      (primary x.1).val (primary x.1).property⟩

theorem role_proof_objects_not_accessible (x : Packed roleNet) :
    ¬ Acc (SourceObject roleNet) x := by
  intro h
  induction h with
  | intro y _ ih =>
    obtain ⟨z,edge⟩ := every_role_proof_has_actual_child y
    exact ih z edge

theorem no_role_certificate_conversion (p : Point) (w : RoleEvidence p) :
    ¬ Nonempty (ExactCertificate roleNet p w) := by
  intro c
  exact role_proof_objects_not_accessible (⟨p,w⟩ : Packed roleNet)
    ((representation_exact_iff_object_accessibility roleNet
      exact_role_object_reconstruction p w).mp c)

theorem actual_positive_proof_relevant_tokens_not_source_accessibility (p : Point) :
    ∃ w : RoleEvidence p,
      H positive p ∧
      roleNet.applyGrant p (roleNet.actualSource p w) = w ∧
      ¬ Acc (SourceObject roleNet) (⟨p,w⟩ : Packed roleNet) :=
  ⟨describedRoleEvidence p 0,positive_right p,
    exact_role_object_reconstruction p _,
    role_proof_objects_not_accessible _⟩

end D2ProofRelevantSlots
#print axioms D2ProofRelevantSlots.source_role_token_exact
#print axioms D2ProofRelevantSlots.grant_retains_every_actual_token
#print axioms D2ProofRelevantSlots.exact_role_object_reconstruction
#print axioms D2ProofRelevantSlots.token_data_not_proof_irrelevant
#print axioms D2ProofRelevantSlots.every_role_proof_has_actual_child
#print axioms D2ProofRelevantSlots.role_proof_objects_not_accessible
#print axioms D2ProofRelevantSlots.no_role_certificate_conversion
#print axioms D2ProofRelevantSlots.actual_positive_proof_relevant_tokens_not_source_accessibility
