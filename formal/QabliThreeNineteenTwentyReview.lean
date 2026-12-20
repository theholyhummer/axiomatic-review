import BookProofs
namespace WaslFasl.QabliThreeNineteenTwentyReview
open WaslFasl.ArityAndErasureAudit WaslFasl.PreliminariesOneRankedSource

theorem replay_actual_reference
    {Claim Rule : Type} {base ctx takes : Claim → Prop}
    {premise : Rule → Claim → Prop} {result : Rule → Claim} {goal : Claim}
    (certificate : PriorProof (fun c => base c ∨ takes c) premise result goal)
    (actualArgs : ∀ c, takes c → PriorProof (fun x => base x ∨ ctx x) premise result c) :
    PriorProof (fun c => base c ∨ ctx c) premise result goal := by
  refine substitute_prior_base ?_ certificate
  intro c source
  cases source with
  | inl old => exact .given (Or.inl old)
  | inr actual => exact actualArgs c actual

theorem replay_every_actual_reference
    {Claim Rule Use : Type} {base ctx : Claim → Prop} {takes : Use → Claim → Prop}
    {premise : Rule → Claim → Prop} {result : Rule → Claim} {goal : Use → Claim}
    (cert : ∀ u, PriorProof (fun c => base c ∨ takes u c) premise result (goal u))
    (actual : ∀ u c, takes u c → PriorProof (fun x => base x ∨ ctx x) premise result c) :
    ∀ u, PriorProof (fun x => base x ∨ ctx x) premise result (goal u) :=
  fun u => replay_actual_reference (cert u) (actual u)

inductive Claim where | left | right | goal
inductive Step where | leftStep | rightStep

def inputs : Step → Claim → Prop
  | .leftStep, x => x = .left
  | .rightStep, x => x = .right

def outcome (_ : Step) : Claim := .goal
def leftContext (c : Claim) : Prop := c = .left
def rightContext (c : Claim) : Prop := c = .right
def empty (_ : Claim) : Prop := False
def material (_ : Unit) : Claim := .goal

theorem goal_from_left : PriorProof leftContext inputs outcome .goal :=
  .inferred Step.leftStep (fun _ h => .given h)

theorem goal_from_right : PriorProof rightContext inputs outcome .goal :=
  .inferred Step.rightStep (fun _ h => .given h)

theorem right_endpoint_does_not_supply_left_input :
    PriorProof rightContext inputs outcome .goal ∧
      ¬ PriorProof rightContext inputs outcome .left := by
  refine ⟨goal_from_right, ?_⟩
  intro proof
  cases proof with
  | given hr => cases hr

theorem no_proof_from_empty_context {c : Claim}
    (p : PriorProof empty inputs outcome c) : False := by
  induction p with
  | given h => exact h
  | inferred rule _ ih =>
    cases rule with
    | leftStep => exact ih .left rfl
    | rightStep => exact ih .right rfl

theorem certified_name_reuses_its_ground :
    NamedProof leftContext inputs outcome material .goal ∧
    PriorProof leftContext inputs outcome .goal :=
  let cited : NamedProof leftContext inputs outcome material .goal := .named ()
  ⟨cited, erase_established_names (fun _ => goal_from_left) cited⟩

-- Record which evidence actually works, separately from spelling or whether
-- some proof of the same conclusion happens to exist.
inductive Ground (Evidence : Type) where
  | bareMark
  | recovered (source : Evidence)
  | independentlySupported (source : Evidence)

def extraGround {E : Type} : Ground E → Prop
  | .independentlySupported _ => True
  | _ => False

def demonstrates (E : Type) : Ground E → Prop
  | .bareMark => False
  | .recovered _ => True
  | .independentlySupported _ => True

def soleNameActsAsFreshEvidence {E : Type} (g : Ground E) : Prop :=
  g = .bareMark ∧ demonstrates E g

theorem exact_partition {E : Type} (g : Ground E) :
    extraGround g ∨ ¬ extraGround g := by
  cases g with
  | bareMark => exact .inr id
  | recovered _ => exact .inr id
  | independentlySupported _ => exact .inl True.intro

theorem branches_do_not_overlap {P : Prop} (hp : P) (hn : ¬ P) : False := hn hp

theorem no_outside_branch {E : Type} (g : Ground E)
    (w : ¬ extraGround g ∧ ¬ (¬ extraGround g)) : False :=
  (exact_partition g).elim w.1 w.2

theorem extra_branch_cannot_be_name_alone {E : Type} {g : Ground E}
    (e : extraGround g) : ¬ soleNameActsAsFreshEvidence g := by
  rintro ⟨rfl, _⟩
  exact e

theorem no_extra_branch_cannot_be_name_alone {E : Type} {g : Ground E}
    (_ : ¬ extraGround g) : ¬ soleNameActsAsFreshEvidence g := by
  rintro ⟨rfl, bare⟩
  exact bare

theorem no_reproof_from_bare_name {E : Type} (g : Ground E) :
    ¬ soleNameActsAsFreshEvidence g :=
  (exact_partition g).elim extra_branch_cannot_be_name_alone no_extra_branch_cannot_be_name_alone

theorem two_genuine_routes_are_not_excluded :
    PriorProof leftContext inputs outcome .goal ∧ PriorProof rightContext inputs outcome .goal :=
  ⟨goal_from_left, goal_from_right⟩

#print axioms replay_every_actual_reference
#print axioms right_endpoint_does_not_supply_left_input
#print axioms no_proof_from_empty_context
#print axioms certified_name_reuses_its_ground
#print axioms exact_partition
#print axioms branches_do_not_overlap
#print axioms no_outside_branch
#print axioms extra_branch_cannot_be_name_alone
#print axioms no_extra_branch_cannot_be_name_alone
#print axioms no_reproof_from_bare_name
#print axioms two_genuine_routes_are_not_excluded
end WaslFasl.QabliThreeNineteenTwentyReview
