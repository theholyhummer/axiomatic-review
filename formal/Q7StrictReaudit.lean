import BookProofs
import Q5Q23InternalClosure
import Q7Q74FullClosure

namespace WaslFasl.Q7StrictReaudit

/-- The current Q7.5/Q7.6 closure certificate is definitionally the generated
closure used in Q5.  It is therefore an additional completion certificate and
is not obtained merely from local actual support. -/
theorem complete_constitutive_ground_is_generated
    {Node : Type} {basis : Node → Prop} {transfer : Node → Node → Prop}
    {target : Node} :
    WaslFasl.InternalQ5Q23Closure.Q5.CompleteConstitutiveGround
      basis transfer target ↔
    WaslFasl.PriorTwo.Generated basis transfer target :=
  Iff.rfl

/-- Local actual support, transitivity, and irreflexivity are jointly
compatible with absence of any terminal bearer.  Thus actuality plus local
support does not supply the generated/well-founded certificate used by the
current full-closure file. -/
theorem local_actual_support_still_allows_no_terminal_bearer :
    ∃ (prior : Nat → Nat → Prop) (actual : Nat → Prop),
      (∀ a b c, prior a b → prior b c → prior a c) ∧
      (∀ a, ¬ prior a a) ∧
      actual 0 ∧
      (∀ x, actual x → ∃ y, prior y x ∧ actual y) ∧
      ¬ (∃ root, actual root ∧ ∀ y, ¬ prior y root) :=
  WaslFasl.ChapterOneEarlyPropositions.Q7BearerFinal.local_support_does_not_force_terminal_bearer

/-- Independence of the truth criterion from an individual report remains
compatible with constitution by total awareness.  A proof of Q7.4 therefore
needs the further common strict-dependency bridge used by the later cycle
argument; report-independence alone is insufficient. -/
theorem report_independence_still_allows_total_awareness_constitution :
    ∃ (report totalAwareness criterion : Bool → Prop),
      report true ∧ report false ∧
      totalAwareness true ∧ ¬ totalAwareness false ∧
      criterion true ∧ ¬ criterion false ∧
      (∀ w, criterion w ↔ totalAwareness w) :=
  WaslFasl.ChapterOneEarlyPropositions.Q74Final.report_independence_does_not_force_total_awareness_independence

#print axioms complete_constitutive_ground_is_generated
#print axioms local_actual_support_still_allows_no_terminal_bearer
#print axioms report_independence_still_allows_total_awareness_constitution

end WaslFasl.Q7StrictReaudit
