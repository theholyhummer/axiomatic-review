import Init
namespace InterpretedSource

-- Explicit objective evidence field for a truth-directed comparative
-- standard. Evidence is not a Boolean H assignment.
inductive World | good1 | good2 | bad deriving DecidableEq
inductive Choice | accept | reject deriving DecidableEq
inductive Evidence | strong | weak deriving DecidableEq
def q : World → Bool
| .good1 => true
| .good2 => true
| .bad => false
def correct (a : Choice) (w : World) : Nat :=
  match a with
  | .accept => if q w then 1 else 0
  | .reject => if q w then 0 else 1

def second : Evidence → World
| .strong => .good2
| .weak => .bad
def compatible (e : Evidence) (w : World) : Prop :=
  w = .good1 ∨ w = second e
def Dominates (e : Evidence) : Prop :=
  ∀ w,compatible e w → correct Choice.reject w < correct Choice.accept w

theorem nonempty_evidence (e : Evidence) : ∃ w,compatible e w := ⟨.good1,Or.inl rfl⟩
theorem strong_objective_dominance : Dominates .strong := by
  intro w h
  rcases h with e | e
  · subst w; decide
  · simp [second] at e
    subst w; decide
theorem weak_not_objective_dominance : ¬Dominates .weak := by
  intro h
  have impossible := h .bad (Or.inr rfl)
  change 1 < 0 at impossible
  exact Nat.not_lt_zero 1 impossible
theorem dominated_evidence_is_strong {e : Evidence} (d : Dominates e) : e = .strong := by
  cases e
  · rfl
  · exact False.elim (weak_not_objective_dominance d)

-- Explicit comparative values from finite evidence-compatible accuracy.
-- The epistemic interpretation is accuracy/conformity dominance as a
-- normative criterion in this EXACT evidence-respect; no inference of
-- a universal normative ought from raw accuracy is asserted.
structure Rank where
  acc : Nat
  rej : Nat
deriving DecidableEq
def score (e : Evidence) (a : Choice) : Nat :=
  correct a .good1 + correct a (second e)
def localRank (e : Evidence) : Rank := ⟨score e .accept,score e .reject⟩
def Strict (r : Rank) : Prop := r.rej < r.acc
def Bounded (r : Rank) : Prop := r.acc ≤ 2 ∧ r.rej ≤ 2
def StrongGrade : Rank := ⟨2,0⟩
def WeakGrade : Rank := ⟨1,1⟩
def NullGrade : Rank := ⟨0,0⟩

theorem calculated_strong : localRank .strong = StrongGrade := rfl
theorem calculated_weak : localRank .weak = WeakGrade := rfl
theorem strong_rank_positive : Strict (localRank .strong) := by change 0 < 2; decide
theorem weak_rank_nonpositive : ¬Strict (localRank .weak) := by change ¬1 < 1; decide
theorem strict_as_same_respect_comparison (r : Rank) :
    Strict r ↔ r.rej ≤ r.acc ∧ ¬r.acc ≤ r.rej := by
  constructor
  · intro h; exact ⟨Nat.le_of_lt h,Nat.not_le_of_lt h⟩
  · intro h; exact Nat.lt_of_not_ge h.2

-- The original APPLICATION is conjunctive. Local verified evidence
-- and earlier normative right are distinct materials on the same
-- scale. Each comparison component is calculated, not stipulated H.
def mix (l prior : Rank) : Rank :=
  ⟨min l.acc prior.acc,max l.rej prior.rej⟩
theorem finite_rank_coordinate (n : Nat) (h : n ≤ 2) : n = 0 ∨ n = 1 ∨ n = 2 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    cases n with
    | zero => exact Or.inr (Or.inl rfl)
    | succ n =>
      cases n with
      | zero => exact Or.inr (Or.inr rfl)
      | succ n => exact False.elim (Nat.not_succ_le_zero n (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))
theorem strong_local_preserves_prior {r : Rank} (bd : Bounded r) :
    mix (localRank .strong) r = r := by
  cases r with
  | mk a b =>
    rcases finite_rank_coordinate a bd.1 with ea | ea | ea <;>
      rcases finite_rank_coordinate b bd.2 with eb | eb | eb <;>
      subst a <;> subst b <;> rfl
theorem typed_joint_law {e : Evidence} {r : Rank} (d : Dominates e)
    (bd : Bounded r) (prior : Strict r) : Strict (mix (localRank e) r) := by
  rw [dominated_evidence_is_strong d, strong_local_preserves_prior bd]
  exact prior
theorem local_alone_does_not_grant_joint_right :
    ¬Strict (mix (localRank .strong) NullGrade) := by change ¬0 < 0; decide
theorem prior_alone_does_not_grant_joint_right :
    ¬Strict (mix (localRank .weak) StrongGrade) := by change ¬1 < 1; decide

-- Distinct original token/occurrence identity, even for the same q
-- in the same evidence respect. Direct is deliberately disconnected.
inductive Occ | direct | chain (n : Nat) deriving DecidableEq

structure Token (o : Occ) where
  e : Evidence
  rank : Rank
  bounded : Bounded rank
  positive : Strict rank
  source : Option Occ

structure TransferGrant (n : Nat) where
  input : Token (.chain (n+1))
  localE : Evidence
  exactRespect : input.e = localE
  localWitness : Dominates localE
  output : Token (.chain n)
  outputRes : output.e = localE
  outputRank : output.rank = mix (localRank localE) input.rank
  sourceId : output.source = some (.chain (n+1))

-- Actual finite application of the source-preserving typed rule.
-- The output proof of positive rank uses the INPUT RIGHT proof.
-- localWitness is a verified material/condition in the whole grant,
-- not an added term of type Token/prior-right.
def perform (n : Nat) (input : Token (.chain (n+1)))
    (e : Evidence) (same : input.e = e) (d : Dominates e) : TransferGrant n := by
  have rankEq : mix (localRank e) input.rank = input.rank := by
    rw [dominated_evidence_is_strong d, strong_local_preserves_prior input.bounded]
  have bd : Bounded (mix (localRank e) input.rank) := rankEq.symm ▸ input.bounded
  have pos : Strict (mix (localRank e) input.rank) := rankEq.symm ▸ input.positive
  exact ⟨input,e,same,d,⟨e,mix (localRank e) input.rank,bd,pos,some (.chain (n+1))⟩,rfl,rfl,rfl⟩

-- Semantic candidate DATA for the whole actual history. Not an original
-- direct granting operation. Its token refers by original identity to
-- its predecessor. Its numeric score is computed from objective
-- evidence. The history receipt below checks that every such datum is
-- EXACTLY the output of its own original application.
def historyPayload (n : Nat) : Token (.chain n) :=
  { e := .strong, rank := localRank .strong, bounded := by change 2 ≤ 2 ∧ 0 ≤ 2; decide,
    positive := strong_rank_positive, source := some (.chain (n+1)) }

def execute (n : Nat) : TransferGrant n :=
  perform n (historyPayload (n+1)) .strong rfl strong_objective_dominance

theorem payload_verified_as_original_output (n : Nat) :
    (execute n).output = historyPayload n := rfl
theorem actual_input_is_original_previous_output (n : Nat) :
    (execute n).input = (execute (n+1)).output := rfl

-- A coherent, explicit infinite history of actual local applications.
-- No assertion that these are generated by an inductive proof tree.
structure History where
  original : (n : Nat) → TransferGrant n
  exactPrior : ∀ n,(original n).input = (original (n+1)).output
def actualHistory : History := ⟨execute,actual_input_is_original_previous_output⟩

-- A separate directly verified comparison (same q/e), NOT used in
-- any application of actualHistory. Included to grant even global
-- existence of a genuine A, while testing local connection.
structure DirectGrant where
  e : Evidence
  witness : Dominates e
  output : Token .direct
  sameE : output.e = e
  exactRank : output.rank = localRank e
  noPrior : output.source = none
def directGrant : DirectGrant :=
  ⟨.strong,strong_objective_dominance,
    ⟨.strong,localRank .strong,by change 2 ≤ 2 ∧ 0 ≤ 2; decide,strong_rank_positive,none⟩,rfl,rfl,rfl⟩

def actualToken : (o : Occ) → Token o
| .direct => directGrant.output
| .chain n => (actualHistory.original n).output

-- H is actual strict normative comparison of an ORIGINAL grant
-- occurrence, evaluated from its actual output, not a bare H label.
def H (o : Occ) : Prop := Strict (actualToken o).rank
theorem actual_positive (o : Occ) : H o := (actualToken o).positive

-- Actual binding receipt uses real grants, not mere system membership.
def Binding (o : Occ) : Prop :=
  match o with
  | .direct => ∃ d : DirectGrant,d = directGrant ∧ Strict d.output.rank
  | .chain n => ∃ g : TransferGrant n,g = actualHistory.original n ∧ Strict g.output.rank
theorem actual_binding (o : Occ) : Binding o := by
  cases o with
  | direct => exact ⟨directGrant,rfl,directGrant.output.positive⟩
  | chain n => exact ⟨actualHistory.original n,rfl,(actualHistory.original n).output.positive⟩
theorem M1_actual_binding_right (o : Occ) (b : Binding o) : H o := by
  cases o with
  | direct =>
    rcases b with ⟨d,eq,h⟩
    rw [eq] at h
    exact h
  | chain n =>
    rcases b with ⟨g,eq,h⟩
    rw [eq] at h
    exact h

-- Original grant source identity, actual input/output receipt equality,
-- actual positive input and output comparisons. Actual N extracted
-- from operation records, never from a relation stipulated on labels.
def WorkedRight (s t : Occ) : Prop :=
  match t with
  | .direct => False
  | .chain n => s = .chain (n+1) ∧
      (actualHistory.original n).input = actualToken (.chain (n+1))
def N (s t : Occ) : Prop := H s ∧ H t ∧ WorkedRight s t
theorem actual_edge_rights {s t : Occ} (e : N s t) : H s ∧ H t := ⟨e.1,e.2.1⟩
theorem exact_chain_edge (n : Nat) : N (.chain (n+1)) (.chain n) :=
  ⟨actual_positive _,actual_positive _,rfl,actualHistory.exactPrior n⟩
theorem no_incoming_direct (s : Occ) : ¬N s .direct := fun e=>e.2.2
theorem no_outgoing_direct (t : Occ) : ¬N .direct t := by
  cases t with
  | direct => exact no_incoming_direct .direct
  | chain n => intro e; have impossible := e.2.2.1; cases impossible

def Used (o : Occ) : Prop := ∃ t,Binding t ∧ N o t
theorem chain_right_works_in_actual_obligation (n : Nat) : Used (.chain (n+1)) :=
  ⟨.chain n,actual_binding _,exact_chain_edge n⟩

inductive Path : Occ → Occ → Prop
| refl (o : Occ) : Path o o
| cons {s t u : Occ} : N s t → Path t u → Path s u

def A (o : Occ) : Prop := H o ∧ ∀ s,¬N s o
def B (o : Occ) : Prop := ∃ r,A r ∧ Path r o

theorem direct_A : A .direct := ⟨actual_positive _,no_incoming_direct⟩
theorem chain_not_A (n : Nat) : ¬A (.chain n) := fun a=>a.2 _ (exact_chain_edge n)
theorem only_direct_A (o : Occ) : A o → o = .direct := by
  cases o with
  | direct => intro; rfl
  | chain n => intro a; exact False.elim (chain_not_A n a)

theorem direct_path_only {o : Occ} (p : Path .direct o) : o = .direct := by
  cases p with
  | refl => rfl
  | cons e _ => exact False.elim (no_outgoing_direct _ e)
theorem no_connected_A_chain (n : Nat) : ¬B (.chain n) := by
  intro b
  rcases b with ⟨r,ar,p⟩
  have eq := only_direct_A r ar
  subst r
  have impossible := direct_path_only p
  cases impossible

theorem interpreted_title_failure :
    ∃ t,H t ∧ Used t ∧ ¬B t :=
  ⟨.chain 1,actual_positive _,chain_right_works_in_actual_obligation 0,no_connected_A_chain 1⟩

def order : Occ → Nat
| .direct => 0
| .chain n => n
theorem strict_earlier {s t : Occ} (e : N s t) : order t < order s := by
  cases t with
  | direct => exact False.elim (no_incoming_direct s e)
  | chain n => have eq := e.2.2.1; subst s; exact Nat.lt_succ_self n

-- N*/6: the exact original receipt REQUIRES a positively warranted
-- input token bearing the actual original earlier occurrence's rank.
-- An endpoint right by another route is still possible.
structure Replay (v : Occ → Rank) (n : Nat) where
  grant : TransferGrant n
  keptSource : grant.input.rank = v (.chain (n+1))
theorem withdrawal_defeats_attribution (v : Occ → Rank) (n : Nat)
    (removed : ¬Strict (v (.chain (n+1)))) : ¬Nonempty (Replay v n) := by
  intro replay
  rcases replay with ⟨r⟩
  exact removed (r.keptSource ▸ r.grant.input.positive)
theorem alternative_direct_still_available (v : Occ → Rank) (n : Nat)
    (removed : ¬Strict (v (.chain (n+1)))) :
    H .direct ∧ ¬Nonempty (Replay v n) :=
  ⟨actual_positive _,withdrawal_defeats_attribution v n removed⟩

-- Exact field of admissible comparison profiles. Formal ranks are
-- constrained by genuine comparative evidence law, NOT directly by
-- the boolean stipulation that H-values must be positive.
structure Profile where
  ev : Nat → Evidence
  rank : Occ → Rank
def FieldCalibration (p : Profile) : Prop := ∀ n,p.rank (.chain n) = localRank (p.ev n)
def PreserveActualEvidence (p : Profile) : Prop := ∀ n,p.ev n = .strong
def PreserveDirect (p : Profile) : Prop := p.rank .direct = directGrant.output.rank
def SameRespect (p : Profile) : Prop := ∀ n,p.ev n = p.ev (n+1)
def PairCoverage (p : Profile) : Prop := ∀ n,Dominates (p.ev n) ∨ Dominates (p.ev (n+1))

-- All actual transfer laws, conditionally on positive prior rank and
-- exact local evidence requirement, are preserved by this profile.
def TransferLaws (p : Profile) : Prop :=
  ∀ n, Strict (p.rank (.chain (n+1))) → Dominates (p.ev n) →
    p.ev n = p.ev (n+1) → Strict (p.rank (.chain n))
def Eligible (p : Profile) : Prop :=
  FieldCalibration p ∧ PreserveActualEvidence p ∧ PreserveDirect p ∧ SameRespect p ∧ TransferLaws p
def EligibleMixed (p : Profile) : Prop :=
  FieldCalibration p ∧ PairCoverage p ∧ PreserveDirect p ∧ SameRespect p ∧ TransferLaws p

def actualProfile : Profile := ⟨fun _=>.strong,fun o=>(actualToken o).rank⟩
theorem actual_profile_calibration : FieldCalibration actualProfile := fun _=>rfl
theorem actual_profile_eligible : Eligible actualProfile :=
  ⟨actual_profile_calibration,fun _=>rfl,rfl,fun _=>rfl,fun n _ _ _=>actual_positive (.chain n)⟩
theorem actual_profile_eligible_mixed : EligibleMixed actualProfile :=
  ⟨actual_profile_calibration,fun _=>Or.inl strong_objective_dominance,rfl,
    fun _=>rfl,fun n _ _ _=>actual_positive (.chain n)⟩

theorem M1_all_qualifying_profiles_preserve_actual_H (p : Profile) (e : Eligible p)
    (o : Occ) : Strict (p.rank o) := by
  cases o with
  | direct => rw [e.2.2.1]; exact strong_rank_positive
  | chain n => rw [e.1 n,e.2.1 n]; exact strong_rank_positive

theorem M1_mixed_field_and_context_preserve_H (p : Profile) (e : EligibleMixed p)
    (o : Occ) : Strict (p.rank o) := by
  cases o with
  | direct => rw [e.2.2.1]; exact strong_rank_positive
  | chain n =>
    have d : Dominates (p.ev n) := by
      rcases e.2.1 n with d | d
      · exact d
      · rw [e.2.2.2.1 n]; exact d
    rw [e.1 n,dominated_evidence_is_strong d]
    exact strong_rank_positive

def zeroChainProfile : Profile :=
  ⟨fun _=>.strong,fun o=>match o with | .direct=>localRank .strong | .chain _=>NullGrade⟩
theorem zero_chain_preserves_direct_and_raw_evidence_and_laws :
    PreserveDirect zeroChainProfile ∧ PreserveActualEvidence zeroChainProfile ∧
    SameRespect zeroChainProfile ∧ TransferLaws zeroChainProfile := by
  refine ⟨rfl,fun _=>rfl,fun _=>rfl,?_⟩
  intro n h _ _
  exact h
theorem zero_chain_is_B_profile :
    ∀ o,Strict (zeroChainProfile.rank o) ↔ B o := by
  intro o
  cases o with
  | direct => exact ⟨fun _=>⟨.direct,direct_A,Path.refl _⟩,fun _=>strong_rank_positive⟩
  | chain n => exact ⟨fun h=>False.elim (Nat.lt_irrefl 0 h),fun b=>False.elim (no_connected_A_chain n b)⟩

theorem zero_chain_fails_original_normative_calibration : ¬FieldCalibration zeroChainProfile := by
  intro h
  have impossible := congrArg Rank.acc (h 0)
  cases impossible

theorem zero_B_profile_not_eligible : ¬Eligible zeroChainProfile :=
  fun h=>zero_chain_fails_original_normative_calibration h.1
theorem zero_B_profile_not_eligible_mixed : ¬EligibleMixed zeroChainProfile :=
  fun h=>zero_chain_fails_original_normative_calibration h.1


-- The actual earlier output's positive comparison is independently
-- checked against its OWN evidence and generated output. No use of the
-- later occurrence's H appears in this objective check.
theorem actual_chain_source_own_evidence (n : Nat) :
    Dominates (actualToken (.chain n)).e ∧
    (actualToken (.chain n)).rank = localRank (actualToken (.chain n)).e ∧
    Strict (actualToken (.chain n)).rank :=
  ⟨strong_objective_dominance,rfl,actual_positive _⟩

-- Typed semantic preservation of the complete original rule, stronger
-- than the bare positive implication. Conditional on actual input rights.
def ExactRulePreserved (p : Profile) : Prop :=
  ∀ n,Strict (p.rank (.chain (n+1))) → Dominates (p.ev n) →
    p.ev n = p.ev (n+1) →
    p.rank (.chain n) = mix (localRank (p.ev n)) (p.rank (.chain (n+1)))

theorem exact_rule_in_actual_profile : ExactRulePreserved actualProfile := by
  intro n _ _ _
  rfl

theorem local_rank_bounded (e : Evidence) : Bounded (localRank e) := by
  cases e
  · change 2 ≤ 2 ∧ 0 ≤ 2; decide
  · change 1 ≤ 2 ∧ 1 ≤ 2; decide

theorem exact_rule_is_M1_transfer (p : Profile) (c : FieldCalibration p)
    (law : ExactRulePreserved p) : TransferLaws p := by
  intro n hs dom same
  rw [law n hs dom same]
  exact typed_joint_law dom ((c (n+1)).symm ▸ local_rank_bounded (p.ev (n+1))) hs

theorem zero_chain_preserves_exact_conditional_rule : ExactRulePreserved zeroChainProfile := by
  intro n hs _ _
  exact False.elim (Nat.lt_irrefl 0 hs)

-- Independent mixed-field condition: it requires actual evidence
-- dominance in one member of every pair, not a positive H at every
-- occurrence. It genuinely does NOT entail that on its own, even
-- with calibration of objective comparative ranks.
def variableEvidence (n : Nat) : Evidence := if n = 1 then .weak else .strong
def contrastProfile : Profile :=
  ⟨variableEvidence,fun o=>match o with
    | .direct => localRank .strong
    | .chain n => localRank (variableEvidence n)⟩
theorem objective_pair_coverage_not_positive_at_every_occurrence :
    FieldCalibration contrastProfile ∧ PairCoverage contrastProfile ∧
    ¬Strict (contrastProfile.rank (.chain 1)) := by
  refine ⟨fun _=>rfl,?_,?_⟩
  · intro n
    match Nat.decEq n 1 with
    | isTrue eq =>
      subst n
      exact Or.inr strong_objective_dominance
    | isFalse ne =>
      apply Or.inl
      change Dominates (if n=1 then Evidence.weak else Evidence.strong)
      rw [if_neg ne]
      exact strong_objective_dominance
  · exact weak_rank_nonpositive

def allWeakProfile : Profile :=
  ⟨fun _=>.weak,fun o=>match o with
    | .direct => localRank .strong
    | .chain _ => localRank .weak⟩
theorem comparison_law_and_context_without_field_condition_not_sufficient :
    FieldCalibration allWeakProfile ∧ SameRespect allWeakProfile ∧
    ExactRulePreserved allWeakProfile ∧ ¬PairCoverage allWeakProfile ∧
    ¬Strict (allWeakProfile.rank (.chain 1)) := by
  refine ⟨fun _=>rfl,fun _=>rfl,?_,?_,weak_rank_nonpositive⟩
  · intro n hs _ _
    exact False.elim (weak_rank_nonpositive hs)
  · intro cov
    rcases cov 0 with d | d
    · exact weak_not_objective_dominance d
    · exact weak_not_objective_dominance d

end InterpretedSource

#print axioms InterpretedSource.nonempty_evidence
#print axioms InterpretedSource.strong_objective_dominance
#print axioms InterpretedSource.weak_not_objective_dominance
#print axioms InterpretedSource.dominated_evidence_is_strong
#print axioms InterpretedSource.calculated_strong
#print axioms InterpretedSource.calculated_weak
#print axioms InterpretedSource.strong_rank_positive
#print axioms InterpretedSource.weak_rank_nonpositive
#print axioms InterpretedSource.strict_as_same_respect_comparison
#print axioms InterpretedSource.finite_rank_coordinate
#print axioms InterpretedSource.strong_local_preserves_prior
#print axioms InterpretedSource.typed_joint_law
#print axioms InterpretedSource.local_alone_does_not_grant_joint_right
#print axioms InterpretedSource.prior_alone_does_not_grant_joint_right
#print axioms InterpretedSource.payload_verified_as_original_output
#print axioms InterpretedSource.actual_input_is_original_previous_output
#print axioms InterpretedSource.actual_positive
#print axioms InterpretedSource.actual_binding
#print axioms InterpretedSource.M1_actual_binding_right
#print axioms InterpretedSource.actual_edge_rights
#print axioms InterpretedSource.exact_chain_edge
#print axioms InterpretedSource.no_incoming_direct
#print axioms InterpretedSource.no_outgoing_direct
#print axioms InterpretedSource.chain_right_works_in_actual_obligation
#print axioms InterpretedSource.direct_A
#print axioms InterpretedSource.chain_not_A
#print axioms InterpretedSource.only_direct_A
#print axioms InterpretedSource.direct_path_only
#print axioms InterpretedSource.no_connected_A_chain
#print axioms InterpretedSource.interpreted_title_failure
#print axioms InterpretedSource.strict_earlier
#print axioms InterpretedSource.withdrawal_defeats_attribution
#print axioms InterpretedSource.alternative_direct_still_available
#print axioms InterpretedSource.actual_profile_calibration
#print axioms InterpretedSource.actual_profile_eligible
#print axioms InterpretedSource.actual_profile_eligible_mixed
#print axioms InterpretedSource.M1_all_qualifying_profiles_preserve_actual_H
#print axioms InterpretedSource.M1_mixed_field_and_context_preserve_H
#print axioms InterpretedSource.zero_chain_preserves_direct_and_raw_evidence_and_laws
#print axioms InterpretedSource.zero_chain_is_B_profile
#print axioms InterpretedSource.zero_chain_fails_original_normative_calibration
#print axioms InterpretedSource.zero_B_profile_not_eligible
#print axioms InterpretedSource.zero_B_profile_not_eligible_mixed

#print axioms InterpretedSource.actual_chain_source_own_evidence
#print axioms InterpretedSource.exact_rule_in_actual_profile
#print axioms InterpretedSource.local_rank_bounded
#print axioms InterpretedSource.exact_rule_is_M1_transfer
#print axioms InterpretedSource.zero_chain_preserves_exact_conditional_rule
#print axioms InterpretedSource.objective_pair_coverage_not_positive_at_every_occurrence
#print axioms InterpretedSource.comparison_law_and_context_without_field_condition_not_sufficient
