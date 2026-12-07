import BookProofs
import Q7StrictReaudit

namespace WaslFasl.Q7ExactResolution

namespace Q74

/-- The present Q7.4 materials do not entail independence from total awareness:
the repository countermodel realizes report-independence together with exact
constitution of the criterion by total awareness. -/
theorem unconditional_total_awareness_independence_is_refuted :
    ∃ (report totalAwareness criterion : Bool → Prop),
      report true ∧ report false ∧
      totalAwareness true ∧ ¬ totalAwareness false ∧
      criterion true ∧ ¬ criterion false ∧
      (∀ w, criterion w ↔ totalAwareness w) :=
  WaslFasl.Q7StrictReaudit.report_independence_still_allows_total_awareness_constitution

/-- Exact positive route one: a criterion that survives in a case where total
awareness is absent is not constituted by total awareness. -/
theorem withdrawal_witness_closes_independence
    {World : Type} (criterion totalAwareness : World → Prop) (w : World)
    (holds : criterion w) (absent : ¬ totalAwareness w) :
    ¬ WaslFasl.ChapterOneEarlyPropositions.Q74Final.ConstitutedBy
      criterion totalAwareness :=
  WaslFasl.ChapterOneEarlyPropositions.Q74Final.
    preserved_criterion_with_absent_total_awareness_refutes_constitution
      criterion totalAwareness w holds absent

/-- Exact positive route two: preservation of the complete awareness-material
with a changed verdict excludes determination of the verdict by that material. -/
theorem same_material_changed_verdict_closes_determination
    {World Material : Type}
    (material : World → Material) (verdict : World → Bool)
    (first second : World)
    (sameMaterial : material first = material second)
    (differentVerdict : verdict first ≠ verdict second) :
    ¬ ∃ determine : Material → Bool, ∀ w, verdict w = determine (material w) :=
  WaslFasl.ChapterOneEarlyPropositions.Q74Final.
    preserved_total_material_with_different_verdict_refutes_determination
      material verdict first second sameMaterial differentVerdict

end Q74

namespace Q75Q76

/-- The unrestricted terminal-bearer inference is refuted by the same strict
actual regress model that refutes the unrestricted regress half of Q5. -/
theorem unconditional_terminal_bearer_is_refuted :
    ∃ (prior : Nat → Nat → Prop) (actual : Nat → Prop),
      (∀ a b c, prior a b → prior b c → prior a c) ∧
      (∀ a, ¬ prior a a) ∧
      actual 0 ∧
      (∀ x, actual x → ∃ y, prior y x ∧ actual y) ∧
      ¬ (∃ root, actual root ∧ ∀ y, ¬ prior y root) :=
  WaslFasl.Q7StrictReaudit.local_actual_support_still_allows_no_terminal_bearer

/-- Actual inherence itself supplies an immediate bearer. This is the
unconditional positive core that survives the regress countermodel. -/
theorem actual_inherence_has_direct_bearer
    {Subject : Type} {inheres : Subject → Prop}
    (actual : ∃ subject, inheres subject) :
    ∃ subject, inheres subject :=
  actual

/-- A terminal bearer follows from well-founded actual support and the
exhaustive basis-or-predecessor division. -/
theorem founded_support_reaches_terminal_bearer
    {Object : Type} (supports : Object → Object → Prop) (actual : Object → Prop)
    (wf : WellFounded supports)
    (division : ∀ x, actual x →
      (∀ y, ¬ supports y x) ∨ ∃ y, supports y x ∧ actual y) :
    ∀ x, actual x → ∃ bearer, actual bearer ∧ ∀ y, ¬ supports y bearer :=
  WaslFasl.ChapterOneEarlyPropositions.Q7BearerFinal.
    well_founded_support_reaches_terminal_bearer supports actual wf division

/-- A completed generation certificate reaches a basis by induction on that
certificate. This is a second exact conditional closure and is not inferred
from local actuality alone. -/
theorem generated_support_reaches_terminal_basis
    {Object : Type} {basis : Object → Prop} {supports : Object → Object → Prop}
    {target : Object}
    (generated : WaslFasl.PriorTwo.Generated basis supports target) :
    ∃ source, basis source :=
  WaslFasl.ChapterOneEarlyPropositions.Q7BearerFinal.
    generated_support_reaches_terminal_basis generated

end Q75Q76

end WaslFasl.Q7ExactResolution
