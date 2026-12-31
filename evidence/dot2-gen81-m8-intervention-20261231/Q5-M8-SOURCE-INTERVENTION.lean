/- Source-specific intervention in actual attribution, not a semantic
   reinterpretation or a new field-membership assumption.
   Source basis: actual GEN81 Word e861517e2127a4eb530017039e3703a6e172e8ffd8b38f2de0c980a972f149e8.
   The old independent acyclic model is imported only to stress-test the
   newly distinguished intervention operation. No manuscript edits.
-/
import PriorAcyclic

namespace D2Intervention

structure Net (P : Type) where
  W : P → Type
  Prior : P → P → Prop
  -- Actual normative witness acquired from the local law acting on its
  -- complete right-bearing source witnesses.
  applyGrant : ∀ p, (∀ q, Prior q p → W q) → W p
  -- Recover the prior *actually operative* witness at a selected source.
  actualSource : ∀ p, W p → ∀ q, Prior q p → W q
  -- In the operative network the actual mode has been identified:
  -- direct, or transfer with a specific actual predecessor witness slot.
  mode : ∀ p, PLift (∀ q, ¬ Prior q p) ⊕ {q : P // Prior q p}

variable {P : Type} (N : Net P)

-- A mask restricts only source roles. It does not alter the actual profile,
-- the content of facts, the actual field membership, or the law witness.
abbrev Mask (P : Type) := P → Prop
def fullMask : Mask P := fun _ => True
def emptyMask : Mask P := fun _ => False

-- Same specific granting occurrence, actual evidence and all required
-- right-bearing source positions still enabled.
structure Attribution (N : Net P) (K : Mask P) (p : P) where
  evidence : N.W p
  materials : ∀ q, N.Prior q p → N.W q
  enabled : ∀ q, N.Prior q p → K q

def Actual (N : Net P) (p : P) : Prop := Nonempty (N.W p)

def Ascribed (N : Net P) (K : Mask P) (p : P) : Prop :=
  Nonempty (Attribution N K p)

def original_attribution (p : P) (w : N.W p) : Attribution N fullMask p :=
  ⟨w, N.actualSource p w, fun _ _ => True.intro⟩

-- Reconstruction uses the exact actual source witnesses by the local law;
-- it does not obtain a right merely by the new mask's permission.
def rebuild_attribution (K : Mask P) (p : P)
    (ms : ∀ q, N.Prior q p → N.W q)
    (en : ∀ q, N.Prior q p → K q) : Attribution N K p :=
  ⟨N.applyGrant p ms,ms,en⟩

theorem original_ascription (p : P) (h : Actual N p) :
    Ascribed N fullMask p := by
  obtain ⟨w⟩ := h
  exact ⟨original_attribution N p w⟩

theorem ascription_implies_actual (K : Mask P) (p : P)
    (h : Ascribed N K p) : Actual N p := by
  obtain ⟨a⟩ := h
  exact ⟨a.evidence⟩

-- n*/6: this named actual source-grant at this named occurrence is lost.
-- No statement about a new semantic valuation is needed.
theorem withhold_one_active_source (K : Mask P) (q p : P)
    (edge : N.Prior q p) (disabled : ¬ K q) :
    ¬ Ascribed N K p := by
  rintro ⟨a⟩
  exact disabled (a.enabled q edge)

theorem all_transfers_blocked_by_empty_mask (p : P)
    (h : ∃ q, N.Prior q p) : ¬ Ascribed N emptyMask p := by
  obtain ⟨q,e⟩ := h
  exact withhold_one_active_source N emptyMask q p e (fun h => h)

-- Keep the actual witness and exact source roles; an intervention that
-- preserves all of this occurrence's selected uses is conservative locally.
theorem retention_of_all_selected_uses (K : Mask P) (p : P)
    (w : N.W p) (en : ∀ q, N.Prior q p → K q) :
    Ascribed N K p :=
  ⟨⟨w,N.actualSource p w,en⟩⟩

theorem attribution_exact_condition (K : Mask P) (p : P)
    (a : Actual N p) :
    Ascribed N K p ↔ ∀ q, N.Prior q p → K q := by
  constructor
  · rintro ⟨ap⟩
    exact ap.enabled
  · intro h
    obtain ⟨w⟩ := a
    exact retention_of_all_selected_uses N K p w h

-- Positive root is actual normative evidence in that occurrence
-- together with absence of every incoming source-right operation.
def Original (N : Net P) (p : P) : Prop :=
  Actual N p ∧ ∀ q, ¬ N.Prior q p

theorem empty_ascription_iff_origin (p : P) :
    Ascribed N emptyMask p ↔ Original N p := by
  constructor
  · rintro ⟨a⟩
    exact ⟨⟨a.evidence⟩, fun q e => a.enabled q e⟩
  · intro h
    obtain ⟨w⟩ := h.1
    exact retention_of_all_selected_uses N emptyMask p w
      (fun q e => h.2 q e)

inductive Reach (N : Net P) : P → Prop where
  | origin {p} : Original N p → Reach N p
  | step {q p} : Reach N q → N.Prior q p → Reach N p

-- A direct positive survival observation at any actual source plus one
-- exact operative continuation provides the root-connected right.
theorem positive_source_survives_and_connects (q p : P)
    (s : Ascribed N emptyMask q) (edge : N.Prior q p) :
    Reach N p :=
  Reach.step (Reach.origin ((empty_ascription_iff_origin N q).mp s)) edge

-- Local tested conservation criterion, using an intervention mask that
-- admits only positively verified root-connected source uses.
theorem selective_intervention_gives_root (K : Mask P) (p : P)
    (tested : Ascribed N K p)
    (keep_grounded : ∀ q, N.Prior q p → K q → Reach N q) :
    Reach N p := by
  obtain ⟨a⟩ := tested
  cases N.mode p with
  | inl no =>
    exact Reach.origin ⟨⟨a.evidence⟩,no.down⟩
  | inr source =>
    exact Reach.step (keep_grounded source.val source.property
      (a.enabled source.val source.property)) source.property

theorem root_mask_ascription_gives_root (p : P)
    (a : Ascribed N (Reach N) p) : Reach N p :=
  selective_intervention_gives_root N (Reach N) p a (fun _ _ h => h)

-- This is the exact new bridge: global conservation in attribution
-- under the root-only role mask is equivalent to the original whole
-- foundational conclusion, given actual operative-source evidence.
-- Therefore it cannot be a merely verbal substitute for that conclusion.
theorem global_conservation_iff_full_root_claim :
    (∀ p, Actual N p → Ascribed N (Reach N) p) ↔
    (∀ p, Actual N p → Reach N p) := by
  constructor
  · intro hk p ap
    exact root_mask_ascription_gives_root N p (hk p ap)
  · intro rooted p ap
    obtain ⟨w⟩ := ap
    exact retention_of_all_selected_uses N (Reach N) p w
      (fun q e => rooted q ⟨N.actualSource p w q e⟩)

-- Stronger form: both the original grant witness and the individual
-- actual source witness objects are fixed, not merely the point label.
-- No alternative available proof is substituted after intervention.
structure ExactAttribution (N : Net P) (K : Mask P) (p : P) (w : N.W p) where
  materials : ∀ q, N.Prior q p → N.W q
  sameMaterial : ∀ q e, materials q e = N.actualSource p w q e
  enabled : ∀ q, N.Prior q p → K q

def exact_attribution_from_enabled (K : Mask P) (p : P) (w : N.W p)
    (en : ∀ q, N.Prior q p → K q) : ExactAttribution N K p w :=
  ⟨N.actualSource p w,fun _ _ => rfl,en⟩

theorem exact_attribution_iff_source_roles (K : Mask P) (p : P)
    (w : N.W p) :
    Nonempty (ExactAttribution N K p w) ↔ ∀ q, N.Prior q p → K q := by
  constructor
  · rintro ⟨a⟩
    exact a.enabled
  · intro h
    exact ⟨exact_attribution_from_enabled N K p w h⟩

theorem exact_attribution_to_ascription (K : Mask P) (p : P)
    (w : N.W p) (a : ExactAttribution N K p w) :
    Ascribed N K p :=
  ⟨⟨w,a.materials,a.enabled⟩⟩

theorem full_exact_conservation_iff_root_claim :
    (∀ p (w : N.W p), Nonempty (ExactAttribution N (Reach N) p w)) ↔
    (∀ p, Actual N p → Reach N p) := by
  constructor
  · intro hk p ap
    obtain ⟨w⟩ := ap
    obtain ⟨a⟩ := hk p w
    exact root_mask_ascription_gives_root N p
      (exact_attribution_to_ascription N (Reach N) p w a)
  · intro rooted p w
    exact ⟨exact_attribution_from_enabled N (Reach N) p w
      (fun q e => rooted q ⟨N.actualSource p w q e⟩)⟩

-- A checkable sufficient condition from the *actual proof-bearing
-- evaluator*, rather than an assumed truth-value profile. Its family of
-- required inputs can be arbitrary, not only finite branching.
inductive Certificate (N : Net P) : P → Type where
  | initial (p : P) (w : N.W p) (direct : ∀ q, ¬ N.Prior q p) :
      Certificate N p
  | transfer (p : P) (source : {q : P // N.Prior q p})
      (children : ∀ q, N.Prior q p → Certificate N q) :
      Certificate N p

def evaluate (p : P) (c : Certificate N p) : N.W p :=
  match c with
  | .initial _ w _ => w
  | .transfer r _ children => N.applyGrant r (fun q e => evaluate q (children q e))

-- An explicit certificate of source-sensitive conservation. The proof
-- evaluates actual right witnesses, not structural graph tokens.
structure ClosedMask (N : Net P) (K : Mask P) : Prop where
  initial : ∀ p, Original N p → K p
  transfer : ∀ p, {q : P // N.Prior q p} → (∀ q, N.Prior q p → K q) → K p

def certificate_under_mask (K : Mask P) (closed : ClosedMask N K)
    (p : P) (c : Certificate N p) :
    Attribution N K p × PLift (K p) :=
  match c with
  | .initial r w direct =>
    ⟨⟨w,fun q e => False.elim (direct q e),
       fun q e => False.elim (direct q e)⟩,
     ⟨closed.initial r ⟨⟨w⟩,direct⟩⟩⟩
  | .transfer r source cs =>
    let out := fun q e => certificate_under_mask K closed q (cs q e)
    let materials := fun q e => (out q e).1.evidence
    let enabled := fun q e => (out q e).2.down
    ⟨rebuild_attribution N K r materials enabled,
      ⟨closed.transfer r source enabled⟩⟩

theorem root_mask_is_closed : ClosedMask N (Reach N) := by
  constructor
  · intro p r
    exact Reach.origin r
  · intro p src h
    exact Reach.step (h src.val src.property) src.property

theorem certificate_conserves_same_attribution (p : P)
    (cert : Certificate N p) :
    Ascribed N (Reach N) p ∧ Reach N p := by
  let out := certificate_under_mask N (Reach N) (root_mask_is_closed N) p cert
  exact ⟨⟨out.1⟩,out.2.down⟩

theorem actual_certificate_bridge (p : P) (cert : Certificate N p) :
    Reach N p :=
  (certificate_conserves_same_attribution N p cert).2

-- If the source-sensitive evaluator is provided for every actual witness,
-- the full title follows without assuming that every source graph is finite.
theorem full_title_from_certificate_conversion
    (convert : ∀ p, N.W p → Certificate N p) :
    ∀ p, Actual N p → Reach N p := by
  intro p ap
  obtain ⟨w⟩ := ap
  exact actual_certificate_bridge N p (convert p w)

-- Exact proof-bearing conversion may be certified for a given
-- occurrence without an extensional equality axiom: the constructor
-- records its actual witness and actual source objects, and the law
-- operating on those objects reconstructs that very witness.
inductive ExactCertificate (N : Net P) : (p : P) → N.W p → Type where
  | initial (p : P) (w : N.W p) (direct : ∀ q, ¬ N.Prior q p) :
      ExactCertificate N p w
  | transfer (p : P) (w : N.W p) (src : {q : P // N.Prior q p})
      (sameLaw : N.applyGrant p (N.actualSource p w) = w)
      (children : ∀ q e, ExactCertificate N q (N.actualSource p w q e)) :
      ExactCertificate N p w

def exact_certificate_under_mask (K : Mask P) (closed : ClosedMask N K)
    (p : P) (w : N.W p) (cert : ExactCertificate N p w) :
    ExactAttribution N K p w × PLift (K p) :=
  match cert with
  | .initial r v direct =>
    ⟨exact_attribution_from_enabled N K r v
       (fun q e => False.elim (direct q e)),
     ⟨closed.initial r ⟨⟨v⟩,direct⟩⟩⟩
  | .transfer r v src _ cs =>
    let out := fun q e => exact_certificate_under_mask K closed q
      (N.actualSource r v q e) (cs q e)
    let enabled := fun q e => (out q e).2.down
    ⟨exact_attribution_from_enabled N K r v enabled,
      ⟨closed.transfer r src enabled⟩⟩

theorem exact_certificate_conserves_original_evidence (p : P) (w : N.W p)
    (cert : ExactCertificate N p w) :
    Nonempty (ExactAttribution N (Reach N) p w) ∧ Reach N p := by
  let out := exact_certificate_under_mask N (Reach N) (root_mask_is_closed N)
    p w cert
  exact ⟨⟨out.1⟩,out.2.down⟩

theorem full_title_from_exact_certificate_conversion
    (convert : ∀ p (w : N.W p), ExactCertificate N p w) :
    ∀ p, Actual N p → Reach N p := by
  intro p ap
  obtain ⟨w⟩ := ap
  exact (exact_certificate_conserves_original_evidence N p w (convert p w)).2

-- The field condition does not enter this criterion as a new semantic
-- valuation. A positive field-condition witness can constitute an origin
-- only if it is itself a source-free *normative grant in the exact route*.
theorem actual_admission_witness_root_if_normatively_independent
    (q p : P) (grant : Attribution N emptyMask q)
    (works : N.Prior q p) : Reach N p :=
  positive_source_survives_and_connects N q p ⟨grant⟩ works

end D2Intervention

namespace D2PriorIntervention
open D2Q5M8 D2Intervention
open D2Q5M8.Point

-- Existing actual co-normalized structure from the prior verified file.
-- No new graph laid down here. Interpret a role mask as withholding
-- source-specific actual grants while leaving positive profile intact.
def actualNet : Net Point where
  W p := PLift (H positive p)
  Prior := Prior
  applyGrant p input :=
    ⟨local_law_preserves_right positive positive_coherent p
      (fun q e => (input q e).down)⟩
  actualSource p _ q e := ⟨(positive_all_grants p).2.1 q e⟩
  mode p :=
    match p with
    | .chain n => Sum.inr ⟨chain (n+1), Prior.chainEdge n⟩
    | .guard => Sum.inr ⟨chain 1,Prior.oneToGuard⟩

theorem every_actual_right (p : Point) : Actual actualNet p :=
  ⟨⟨positive_right p⟩⟩

theorem actual_sources_operated (p : Point) : Ascribed actualNet fullMask p :=
  original_ascription actualNet p (every_actual_right p)

theorem actual_context_preserved_in_role_intervention :
    Coherent positive ∧ Admitted positive ∧ (∀p, ActualGrant positive p) :=
  ⟨positive_coherent,positive_admitted,positive_all_grants⟩

theorem empty_role_intervention_disables_all_grants (p : Point) :
    ¬ Ascribed actualNet emptyMask p :=
  all_transfers_blocked_by_empty_mask actualNet p (every_point_has_source p)

theorem no_actual_origin (p : Point) : ¬ Original actualNet p := by
  intro h
  obtain ⟨q,e⟩ := every_point_has_source p
  exact h.2 q e

theorem no_root_path (p : Point) : ¬ Reach actualNet p := by
  intro h
  induction h with
  | origin h => exact no_actual_origin _ h
  | step _ _ ih => exact ih

theorem root_mask_cannot_conserve_attribution (p : Point) :
    ¬ Ascribed actualNet (Reach actualNet) p :=
  fun h => no_root_path p (root_mask_ascription_gives_root actualNet p h)

-- Explicit attribution-intervention result: the very same actual
-- admitted profile and actual H continue to be facts; withdrawing its
-- source roles invalidates the specified grant. There is no semantic
-- all-zero profile here and no inference from H to active attribution
-- after withholding its constitutive material.
theorem actual_right_and_admitted_context_do_not_conserve_withheld_source_use (p : Point) :
    Coherent positive ∧ Admitted positive ∧
    Actual actualNet p ∧ Ascribed actualNet fullMask p ∧
    ¬ Ascribed actualNet emptyMask p ∧ ¬ Ascribed actualNet (Reach actualNet) p :=
  ⟨positive_coherent,positive_admitted,every_actual_right p,
    actual_sources_operated p,empty_role_intervention_disables_all_grants p,
    root_mask_cannot_conserve_attribution p⟩

theorem actual_exact_evidence_not_conserved_under_root_mask (p : Point)
    (w : actualNet.W p) :
    ¬ Nonempty (ExactAttribution actualNet (Reach actualNet) p w) := by
  rintro ⟨a⟩
  exact root_mask_cannot_conserve_attribution p
    (exact_attribution_to_ascription actualNet (Reach actualNet) p w a)

theorem actual_certificate_conversion_is_unavailable (p : Point) :
    ¬ Nonempty (Certificate actualNet p) := by
  rintro ⟨c⟩
  exact no_root_path p (actual_certificate_bridge actualNet p c)

end D2PriorIntervention

#print axioms D2Intervention.original_attribution
#print axioms D2Intervention.rebuild_attribution
#print axioms D2Intervention.original_ascription
#print axioms D2Intervention.ascription_implies_actual
#print axioms D2Intervention.withhold_one_active_source
#print axioms D2Intervention.all_transfers_blocked_by_empty_mask
#print axioms D2Intervention.retention_of_all_selected_uses
#print axioms D2Intervention.attribution_exact_condition
#print axioms D2Intervention.empty_ascription_iff_origin
#print axioms D2Intervention.positive_source_survives_and_connects
#print axioms D2Intervention.selective_intervention_gives_root
#print axioms D2Intervention.root_mask_ascription_gives_root
#print axioms D2Intervention.global_conservation_iff_full_root_claim
#print axioms D2Intervention.exact_attribution_from_enabled
#print axioms D2Intervention.exact_attribution_iff_source_roles
#print axioms D2Intervention.exact_attribution_to_ascription
#print axioms D2Intervention.full_exact_conservation_iff_root_claim
#print axioms D2Intervention.exact_certificate_under_mask
#print axioms D2Intervention.exact_certificate_conserves_original_evidence
#print axioms D2Intervention.full_title_from_exact_certificate_conversion
#print axioms D2Intervention.evaluate
#print axioms D2Intervention.certificate_under_mask
#print axioms D2Intervention.root_mask_is_closed
#print axioms D2Intervention.certificate_conserves_same_attribution
#print axioms D2Intervention.actual_certificate_bridge
#print axioms D2Intervention.full_title_from_certificate_conversion
#print axioms D2Intervention.actual_admission_witness_root_if_normatively_independent
#print axioms D2PriorIntervention.every_actual_right
#print axioms D2PriorIntervention.actual_sources_operated
#print axioms D2PriorIntervention.actual_context_preserved_in_role_intervention
#print axioms D2PriorIntervention.empty_role_intervention_disables_all_grants
#print axioms D2PriorIntervention.no_actual_origin
#print axioms D2PriorIntervention.no_root_path
#print axioms D2PriorIntervention.root_mask_cannot_conserve_attribution
#print axioms D2PriorIntervention.actual_right_and_admitted_context_do_not_conserve_withheld_source_use
#print axioms D2PriorIntervention.actual_exact_evidence_not_conserved_under_root_mask
#print axioms D2PriorIntervention.actual_certificate_conversion_is_unavailable
