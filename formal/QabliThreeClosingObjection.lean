import Init

namespace WaslFasl.QabliThreeClosingObjection

universe u v w

/-- An edge is a premise actually used by the later proof node. -/
inductive ActualPath {Node : Type u} (uses : Node → Node → Prop) :
    Node → Node → Prop where
  | direct {a b : Node} : uses a b → ActualPath uses a b
  | extend {a b c : Node} :
      ActualPath uses a b → uses b c → ActualPath uses a c

theorem actual_path_strict {Node : Type u} {uses : Node → Node → Prop}
    (rank : Node → Nat)
    (strict : ∀ {a b}, uses a b → rank a < rank b)
    {a b : Node} (path : ActualPath uses a b) :
    rank a < rank b := by
  induction path with
  | direct edge => exact strict edge
  | extend _ edge ih => exact Nat.lt_trans ih (strict edge)

/-- A proof's own endpoint cannot serve as a prior premise on that path. -/
theorem same_proof_result_cannot_be_its_own_source {Node : Type u}
    {uses : Node → Node → Prop} (rank : Node → Nat)
    (strict : ∀ {a b}, uses a b → rank a < rank b)
    {result inference : Node}
    (toward : ActualPath uses inference result)
    (returnToInference : ActualPath uses result inference) : False :=
  Nat.lt_asymm
    (actual_path_strict rank strict toward)
    (actual_path_strict rank strict returnToInference)

/-- Erasure is licensed by the actual premises, rule, and judgement being kept. -/
theorem verified_erasure_reuses_the_same_inference
    {Premise : Type u} {Rule : Type v} {Judgement : Type w}
    (works : List Premise → Rule → Judgement → Prop)
    {oldPremises newPremises : List Premise} {oldRule newRule : Rule}
    {oldResult newResult : Judgement}
    (samePremises : newPremises = oldPremises) (sameRule : newRule = oldRule)
    (sameResult : newResult = oldResult)
    (witness : works oldPremises oldRule oldResult) :
    works newPremises newRule newResult := by
  simpa only [samePremises, sameRule, sameResult] using witness

#print axioms actual_path_strict
#print axioms same_proof_result_cannot_be_its_own_source
#print axioms verified_erasure_reuses_the_same_inference

end WaslFasl.QabliThreeClosingObjection
