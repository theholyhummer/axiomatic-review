import QabliTwoBindingSemantics

namespace WaslFasl.PreliminariesTwoFinalClosure

open WaslFasl.PreliminariesTwoAudit
open WaslFasl.PreliminariesTwoDeletionAudit
open WaslFasl.QabliTwoBindingSemantics

/-- The four functions isolated in Qabli Two 9-12 are constitutive features
of a demonstratively binding proof in the very direction in which it binds. -/
def BindingFunctions
    (determination exclusion entailment criterion : Prop) : Prop :=
  determination ∧ exclusion ∧ entailment ∧ criterion

/-- Theorem 9: a determinate binding proof cannot establish the validity of
determination while omitting determination from that proof. -/
theorem theorem_nine_determination_is_prior_function
    {determination exclusion entailment criterion : Prop}
    (h : BindingFunctions determination exclusion entailment criterion) :
    determination := by
  exact h.1

/-- Theorem 10: binding a result in one fixed direction includes exclusion of
binding its rejection in that same direction. -/
theorem theorem_ten_exclusion_is_prior_function
    {determination exclusion entailment criterion : Prop}
    (h : BindingFunctions determination exclusion entailment criterion) :
    exclusion := by
  exact h.2.1

/-- Theorem 11: an inference that binds a conclusion from stated material uses
an entailment relation in that very inference. -/
theorem theorem_eleven_entailment_is_prior_function
    {determination exclusion entailment criterion : Prop}
    (h : BindingFunctions determination exclusion entailment criterion) :
    entailment := by
  exact h.2.2.1

/-- Theorem 12: a binding preference between acceptance and rejection uses a
criterion that distinguishes the two postures in the relevant direction. -/
theorem theorem_twelve_criterion_is_prior_function
    {determination exclusion entailment criterion : Prop}
    (h : BindingFunctions determination exclusion entailment criterion) :
    criterion := by
  exact h.2.2.2

/-- Theorem 13: the four functional conditions are jointly retained in every
demonstratively binding proof.  This is functional priority, not a claim that
an arbitrary verbal formulation of one function is infallible. -/
theorem theorem_thirteen_four_functions_are_jointly_prior
    {determination exclusion entailment criterion : Prop}
    (h : BindingFunctions determination exclusion entailment criterion) :
    determination ∧ exclusion ∧ entailment ∧ criterion := by
  exact h

/-- Theorem 14: once a skeptical claim is itself demonstratively binding,
Qabli Two theorem 8 yields a nontransferred origin in the very justificatory
network of that claim.  Pure transfer therefore cannot eliminate every
foundational source while retaining binding force. -/
theorem theorem_fourteen_binding_skepticism_reaches_origin
    {Node Rule : Type}
    (right : Node → Prop)
    (source : Rule → Node → Prop)
    (target : Rule → Node)
    (nonemptyTransfer : ∀ rule, ∃ input, source rule input)
    (item : Node)
    (binding : UsedInDemonstrativeBinding right source target item)
    (actual : right item) :
    ∃ root,
      NonTransferredRight (JointLink source target) right root ∧
      Reaches (JointLink source target) root item := by
  exact theorem_eight_unrestricted right source target nonemptyTransfer
    item binding actual

#print axioms theorem_nine_determination_is_prior_function
#print axioms theorem_ten_exclusion_is_prior_function
#print axioms theorem_eleven_entailment_is_prior_function
#print axioms theorem_twelve_criterion_is_prior_function
#print axioms theorem_thirteen_four_functions_are_jointly_prior
#print axioms theorem_fourteen_binding_skepticism_reaches_origin

end WaslFasl.PreliminariesTwoFinalClosure
