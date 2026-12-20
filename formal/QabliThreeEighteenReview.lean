import BookProofs
namespace WaslFasl.QabliThreeEighteenReview
open WaslFasl.ArityAndErasureAudit WaslFasl.PreliminariesOneRankedSource
inductive Item where | p | q | mid | goal
inductive Rule where | makeMid | makeGoal
inductive Token where | u | s

def witnesses : Rule → Item → Prop
  | .makeMid, x => x = .p
  | .makeGoal, x => x = .mid ∨ x = .q
def conclusion : Rule → Item
  | .makeMid => .mid
  | .makeGoal => .goal
def need : Token → Item → Prop
  | .u, x => x = .p
  | .s, x => x = .p ∨ x = .q
def yields : Token → Item
  | .u => .mid
  | .s => .goal
def rank : Token → Nat
  | .u => 0
  | .s => 1
def oldBase (_ : Item) : Prop := False
def originalHypotheses (x : Item) : Prop := x = .p ∨ x = .q
def keptOnlyQ (x : Item) : Prop := x = .q

theorem certificates (t : Token) :
    RankedUse (fun x => oldBase x ∨ need t x) witnesses conclusion need yields rank (rank t) (yields t) := by
  cases t with
  | u =>
    exact (@RankedUse.inferred Item Rule Token (fun x => oldBase x ∨ need Token.u x)
      witnesses conclusion need yields rank (rank Token.u) Rule.makeMid (fun _ h => .given (Or.inr h)))
  | s =>
    refine (@RankedUse.inferred Item Rule Token (fun x => oldBase x ∨ need Token.s x)
      witnesses conclusion need yields rank (rank Token.s) Rule.makeGoal ?_)
    intro c hc
    cases hc with
    | inl h =>
      subst c
      exact (@RankedUse.used Item Rule Token (fun x => oldBase x ∨ need Token.s x)
        witnesses conclusion need yields rank (rank Token.s) Token.u (by decide)
        (fun _ h => .given (Or.inr (Or.inl h))))
    | inr h =>
      exact .given (Or.inr (Or.inr h))

theorem actual_use_s :
    RankedUse (fun x => oldBase x ∨ originalHypotheses x) witnesses conclusion need yields rank 2 .goal :=
  (@RankedUse.used Item Rule Token (fun x => oldBase x ∨ originalHypotheses x)
    witnesses conclusion need yields rank 2 Token.s (by decide) (fun _ h => .given (Or.inr h)))

theorem old_goal_same_hypotheses :
    PriorProof (fun x => oldBase x ∨ originalHypotheses x) witnesses conclusion .goal :=
  erase_ranked_uses_in_every_context certificates 2 originalHypotheses .goal actual_use_s

theorem old_q_only_derivations_are_q {x : Item}
    (d : PriorProof (fun x => oldBase x ∨ keptOnlyQ x) witnesses conclusion x) : x = .q := by
  induction d with
  | given h =>
    cases h with
    | inl dead => exact False.elim dead
    | inr hq => exact hq
  | inferred r _ ih =>
    cases r with
    | makeMid =>
      have impossible : Item.p = .q := ih .p rfl
      cases impossible
    | makeGoal =>
      have impossible : Item.mid = .q := ih .mid (Or.inl rfl)
      cases impossible

theorem cannot_drop_actual_p :
    ¬ PriorProof (fun x => oldBase x ∨ keptOnlyQ x) witnesses conclusion .goal := by
  intro derivation
  have impossible : Item.goal = .q := old_q_only_derivations_are_q derivation
  cases impossible

def keptOnlyP (x : Item) : Prop := x = .p

theorem old_p_only_derivations_are_p_or_mid {x : Item}
    (d : PriorProof (fun y => oldBase y ∨ keptOnlyP y) witnesses conclusion x) :
    x = .p ∨ x = .mid := by
  induction d with
  | given h =>
    cases h with
    | inl dead => exact False.elim dead
    | inr hp => exact .inl hp
  | inferred r _ ih =>
    cases r with
    | makeMid => exact .inr rfl
    | makeGoal =>
      have impossible : Item.q = .p ∨ Item.q = .mid := ih .q (Or.inr rfl)
      cases impossible with
      | inl wrong => cases wrong
      | inr wrong => cases wrong

theorem cannot_drop_actual_q :
    ¬ PriorProof (fun x => oldBase x ∨ keptOnlyP x) witnesses conclusion .goal := by
  intro derivation
  have impossible : Item.goal = .p ∨ Item.goal = .mid :=
    old_p_only_derivations_are_p_or_mid derivation
  cases impossible with
  | inl wrong => cases wrong
  | inr wrong => cases wrong

#print axioms certificates
#print axioms actual_use_s
#print axioms old_goal_same_hypotheses
#print axioms cannot_drop_actual_p
#print axioms cannot_drop_actual_q
end WaslFasl.QabliThreeEighteenReview
