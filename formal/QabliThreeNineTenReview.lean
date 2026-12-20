import BookProofs
import QabliThreeClosingObjection

namespace WaslFasl.QabliThreeNineTenReview

open WaslFasl.QabliThreeClosingObjection
open WaslFasl.PreliminariesOneRankedSource
open WaslFasl.ArityAndErasureAudit

inductive Site where
  | name | premise | material
  deriving DecidableEq

/-- Only the independently given premise is an actual input. -/
inductive ActualStep : Site → Site → Prop where
  | deriveMaterial : ActualStep .premise .material

def earlierMention : Site → Nat
  | .name => 0
  | .premise => 1
  | .material => 2

def laterMention : Site → Nat
  | .name => 2
  | .premise => 0
  | .material => 1

def dependencyRank : Site → Nat
  | .name | .premise => 0
  | .material => 1

theorem first_actual_step {Node : Type} {uses : Node → Node → Prop}
    {source target : Node} (path : ActualPath uses source target) :
    ∃ next, uses source next := by
  induction path with
  | direct edge => exact ⟨_, edge⟩
  | extend _ _ ih => exact ih

theorem name_has_no_path (target : Site) : ¬ ActualPath ActualStep .name target := by
  intro path
  obtain ⟨_, edge⟩ := first_actual_step path
  cases edge

theorem changed_presentation_keeps_actual_prior_source :
    earlierMention .name < earlierMention .material ∧
    laterMention .material < laterMention .name ∧
    ActualPath ActualStep .premise .material ∧
    dependencyRank .premise < dependencyRank .material ∧
    ¬ ActualPath ActualStep .name .material := by
  exact ⟨by decide, by decide, .direct .deriveMaterial, by decide, name_has_no_path _⟩

theorem earlier_mention_alone_is_not_a_prior_source :
    ¬ (∀ a b, earlierMention a < earlierMention b → ActualPath ActualStep a b) := by
  intro infers
  exact name_has_no_path .material (infers .name .material (by decide))

theorem trace_branch_with_decidable_path {Node : Type}
    (uses : Node → Node → Prop) (a b : Node)
    (test : Decidable (ActualPath uses a b)) :
    ActualPath uses a b ∨ ¬ ActualPath uses a b := by
  cases test with
  | isTrue h => exact Or.inl h
  | isFalse h => exact Or.inr h

/-- Compare extensions by separately certified tokens via the *same* prior basis
and contextual hypotheses. The two actual ranked proof trees need not coincide. -/
theorem two_ranked_names_preserve_same_old_strength
    {Claim Rule Left Right : Type}
    {base : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim}
    {leftInputs : Left → Claim → Prop} {leftOutput : Left → Claim}
    {leftRank : Left → Nat}
    {rightInputs : Right → Claim → Prop} {rightOutput : Right → Claim}
    {rightRank : Right → Nat}
    (leftCert : ∀ t, RankedUse (fun c => base c ∨ leftInputs t c)
      premise result leftInputs leftOutput leftRank (leftRank t) (leftOutput t))
    (rightCert : ∀ t, RankedUse (fun c => base c ∨ rightInputs t c)
      premise result rightInputs rightOutput rightRank (rightRank t) (rightOutput t))
    (leftBound rightBound : Nat) (ctx : Claim → Prop) (c : Claim) :
    RankedUse (fun x => base x ∨ ctx x)
      premise result leftInputs leftOutput leftRank leftBound c ↔
    RankedUse (fun x => base x ∨ ctx x)
      premise result rightInputs rightOutput rightRank rightBound c :=
  (conservativity_in_every_context leftCert leftBound ctx c).trans
    (conservativity_in_every_context rightCert rightBound ctx c).symm

#print axioms first_actual_step
#print axioms name_has_no_path
#print axioms changed_presentation_keeps_actual_prior_source
#print axioms earlier_mention_alone_is_not_a_prior_source
#print axioms trace_branch_with_decidable_path
#print axioms two_ranked_names_preserve_same_old_strength

end WaslFasl.QabliThreeNineTenReview
