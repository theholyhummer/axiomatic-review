/- D2 M8: constitutive epistemic project norms and strict positive H.
   No field-profile or all-zero model. Separate actual normative
   permission, required propositional acceptance, and operative source.
   Source basis GEN81 e861517e2127a4eb530017039e3703a6e172e8ffd8b38f2de0c980a972f149e8.
-/
import Lean

namespace D2WrightBridge

inductive Attitude where
  | accept | reject | suspend
  deriving DecidableEq
open Attitude

-- 'allowed' must be a substantively epistemic normative criterion in
-- the SAME evidence direction, not pragmatic feasibility or project
-- utility, and not merely compatibility with no extant defeater.
structure EpistemicDirection (R : Type) where
  allowed : R → Prop
  attitude : R → Attitude

def Lic {R : Type} (E : EpistemicDirection R) (a : Attitude) : Prop :=
  ∃ r, E.allowed r ∧ E.attitude r = a

def GE {R : Type} (E : EpistemicDirection R) (a b : Attitude) : Prop :=
  Lic E b → Lic E a

def StrictH {R : Type} (E : EpistemicDirection R) : Prop :=
  GE E accept reject ∧ ¬ GE E reject accept

theorem positive_license_and_no_reject_strict {R : Type}
    (E : EpistemicDirection R) (a : Lic E accept) (n : ¬ Lic E reject) :
    StrictH E :=
  ⟨fun _ => a, fun h => n (h a)⟩

-- A positively grounded, non-vacuous epistemic requirement of
-- propositional acceptance yields the strict comparative right.
theorem actual_required_acceptance_strict {R : Type}
    (E : EpistemicDirection R)
    (nonvacuous : ∃ r, E.allowed r)
    (mustAccept : ∀ r, E.allowed r → E.attitude r = accept) :
    StrictH E := by
  obtain ⟨r,a⟩ := nonvacuous
  apply positive_license_and_no_reject_strict E ⟨r,a,mustAccept r a⟩
  rintro ⟨s,hs,hn⟩
  have eq : accept = reject := (mustAccept s hs).symm.trans hn
  exact Attitude.noConfusion eq

-- The strongest positive project bridge: actual rational requirement
-- of the project, propositional attitude indispensable to every
-- genuinely admissible realization of that project, and nonvacuity.
-- The object is acceptance of the proposition, not method-use.
theorem constitutive_required_project_grants_strict_H {R : Type}
    (E : EpistemicDirection R) (Inquiry : R → Prop)
    (positive : ∃ r, E.allowed r)
    (rationalRequirement : ∀ r, E.allowed r → Inquiry r)
    (indispensablePropositionalAcceptance :
      ∀ r, Inquiry r → E.attitude r = accept) :
    StrictH E :=
  actual_required_acceptance_strict E positive
    (fun r h => indispensablePropositionalAcceptance r
      (rationalRequirement r h))

-- A weak but explicit positive test with suspension still possible:
-- actual acceptance licensed and a decisive incompatibility of
-- rejection with the same epistemic norm suffices for H*.
theorem project_acceptance_dominates_reject {R : Type}
    (E : EpistemicDirection R) (Inquiry : R → Prop)
    (actualAccept : ∃ r, E.allowed r ∧ E.attitude r = accept)
    (required : ∀ r, E.allowed r → Inquiry r)
    (notReject : ∀ r, Inquiry r → E.attitude r ≠ reject) :
    StrictH E := by
  apply positive_license_and_no_reject_strict E actualAccept
  rintro ⟨r,h,hr⟩
  exact notReject r (required r h) hr

theorem symmetric_entitlements_preclude_strict_H {R : Type}
    (E : EpistemicDirection R)
    (_a : Lic E accept) (r : Lic E reject) : ¬ StrictH E :=
  fun h => h.2 (fun _ => r)

-- Counterpart of Wright's distinction between actual permissible
-- undertaking, epistemic acceptance, and obligatory inquiry.
-- Absence of defeating considerations need not give a positive right.
def suspendedOnly : EpistemicDirection Unit :=
  ⟨fun _ => True, fun _ => suspend⟩

theorem nonvacuous_no_reject_does_not_give_accept :
    (∃ r, suspendedOnly.allowed r) ∧
    ¬ Lic suspendedOnly reject ∧ ¬ Lic suspendedOnly accept := by
  refine ⟨⟨(),True.intro⟩,?_,?_⟩
  · rintro ⟨u,h,e⟩
    exact Attitude.noConfusion e
  · rintro ⟨u,h,e⟩
    exact Attitude.noConfusion e

theorem suspended_only_no_strict_H : ¬ StrictH suspendedOnly := by
  intro h
  exact h.2 (fun acceptProof =>
    False.elim (nonvacuous_no_reject_does_not_give_accept.2.2 acceptProof))

-- Even the stronger indispensability of a method for a rationally
-- REQUIRED inquiry (Enoch/Schechter) is compatible with the absence
-- of a propositional attitude licensing its soundness.
def performsInquiry (_ : Unit) : Prop := True
def usesBasicMethod (_ : Unit) : Prop := True

theorem inquiry_required_and_method_indispensable :
    (∃ u, suspendedOnly.allowed u) ∧
    (∀ u, suspendedOnly.allowed u → performsInquiry u) ∧
    (∀ u, performsInquiry u → usesBasicMethod u) ∧
    ¬ StrictH suspendedOnly :=
  ⟨⟨(),True.intro⟩,fun _ _ => True.intro,fun _ _ => True.intro,
    suspended_only_no_strict_H⟩

-- Ohlhorst's demarcation challenge concerns rival project options
-- BEFORE arbitrary selection, not an assertion that contradictory
-- positive warrants coexist in the same completed local argument.
inductive Candidate where
  | positiveProject
  | negativeProject
  deriving DecidableEq

def candidateAttitude : Candidate → Attitude
  | .positiveProject => accept
  | .negativeProject => reject

structure WrightEligibility (p : Candidate) : Prop where
  unimpugned : True
  noContraryEvidence : True
  checkingRegress : True

theorem both_candidate_hinges_meet_formal_conditions (p : Candidate) :
    WrightEligibility p := ⟨True.intro,True.intro,True.intro⟩

-- A candidate's own presupposition is indispensable to its particular
-- project; positive and negative candidates have incompatible hinges.
def localPositive : EpistemicDirection Candidate :=
  ⟨fun c => c = .positiveProject,candidateAttitude⟩

def beforeChoice : EpistemicDirection Candidate :=
  ⟨fun p => WrightEligibility p,candidateAttitude⟩

theorem local_project_has_strict_acceptance : StrictH localPositive := by
  apply actual_required_acceptance_strict localPositive
    ⟨.positiveProject,rfl⟩
  intro r hr
  cases r with
  | positiveProject => rfl
  | negativeProject => cases hr

theorem equally_eligible_incompatible_hinges_before_choice :
    Lic beforeChoice accept ∧ Lic beforeChoice reject :=
  ⟨⟨.positiveProject,both_candidate_hinges_meet_formal_conditions _,rfl⟩,
   ⟨.negativeProject,both_candidate_hinges_meet_formal_conditions _,rfl⟩⟩

theorem local_entitlement_not_nonarbitrary_global_H :
    StrictH localPositive ∧ ¬ StrictH beforeChoice :=
  ⟨local_project_has_strict_acceptance,
    symmetric_entitlements_preclude_strict_H beforeChoice
      equally_eligible_incompatible_hinges_before_choice.1
      equally_eligible_incompatible_hinges_before_choice.2⟩

-- The demarcation test is satisfied by a UNIVERSAL indispensable
-- propositional attitude across admissible epistemic realizations.
-- It is not established by one chosen project's requirement alone.
theorem universal_demarcation_excludes_equal_reject {R : Type}
    (E : EpistemicDirection R) (Q : R → Prop)
    (nw : ∃ r,E.allowed r)
    (required : ∀ r,E.allowed r→Q r)
    (invariant : ∀ r,Q r→E.attitude r=accept) :
    StrictH E ∧ ¬ Lic E reject := by
  refine ⟨constitutive_required_project_grants_strict_H E Q nw required invariant,?_⟩
  rintro ⟨r,h,hr⟩
  exact Attitude.noConfusion ((invariant r (required r h)).symm.trans hr)

-- Absolute M8 requires an actual independently granted H at an
-- occurrence and ACTUAL operative transfer source-role into the
-- given target. Project/method dependence alone is not this role.
structure Net (P : Type) where
  Right : P → Prop
  Prior : P → P → Prop

def Origin {P : Type} (N : Net P) (p : P) : Prop :=
  N.Right p ∧ ∀ q, ¬ N.Prior q p

inductive Reaches {P : Type} (N : Net P) : P → P → Prop where
  | self (p : P) : Reaches N p p
  | step {q r p : P} : Reaches N q r → N.Prior r p → Reaches N q p

def RootConnected {P : Type} (N : Net P) (p : P) : Prop :=
  ∃ q, Origin N q ∧ Reaches N q p

theorem constitutive_entitlement_is_origin_when_independent {R P : Type}
    (N : Net P) (p : P) (E : EpistemicDirection R) (Q : R → Prop)
    (nw : ∃ r,E.allowed r)
    (rq : ∀ r,E.allowed r→Q r)
    (pa : ∀ r,Q r→E.attitude r=accept)
    (sameActualNorm : StrictH E → N.Right p)
    (noPrior : ∀ q, ¬ N.Prior q p) :
    Origin N p :=
  ⟨sameActualNorm (constitutive_required_project_grants_strict_H E Q nw rq pa),
    noPrior⟩

-- Information-dependent warrant actually requiring the independently
-- granted hinge *as collateral acceptance-right* gives the local root.
-- Mere rule-validity/permission is intentionally not the edge.
theorem actual_collateral_entitlement_connects {P : Type}
    (N : Net P) (q p : P) (h : Origin N q) (active : N.Prior q p) :
    RootConnected N p :=
  ⟨q,h,Reaches.step (Reaches.self q) active⟩

theorem universal_actual_constitutive_source_would_close_title {R P : Type}
    (N : Net P) (E : P → EpistemicDirection R) (Q : P → R → Prop)
    (bridge : ∀ p, N.Right p → ∃ q,
      (∃ r,(E q).allowed r) ∧
      (∀ r,(E q).allowed r→Q q r) ∧
      (∀ r,Q q r→(E q).attitude r=accept) ∧
      (StrictH (E q)→N.Right q) ∧
      (∀ z,¬ N.Prior z q) ∧
      Reaches N q p) :
    ∀ p, N.Right p → RootConnected N p := by
  intro p hp
  obtain ⟨q,nw,rq,pa,actual,independent,reaches⟩ := bridge p hp
  exact ⟨q,constitutive_entitlement_is_origin_when_independent N q
    (E q) (Q q) nw rq pa actual independent,reaches⟩

-- Distinguish a rule entitled to rely on a hinge from actual
-- propositional warrant from that hinge operative in the named
-- first-order grant (Wright 2016 pp 179-180; Q5 M13).
inductive Occurrence where
  | hinge
  | premise
  | target
  deriving DecidableEq

def exampleNet : Net Occurrence where
  Right := fun _ => True
  Prior q p := q = .premise ∧ p = .target

def RuleReliance (q p : Occurrence) : Prop :=
  q = .hinge ∧ p = .target

theorem independent_hinge_exists :
    Origin exampleNet .hinge := by
  refine ⟨True.intro,?_⟩
  intro q h
  cases h.2

theorem actual_rule_reliance_not_right_transfer :
    RuleReliance .hinge .target ∧
    ¬ exampleNet.Prior .hinge .target :=
  ⟨⟨rfl,rfl⟩,fun h => Occurrence.noConfusion h.1⟩

theorem no_outgoing_hinge_right (p : Occurrence) :
    ¬ exampleNet.Prior .hinge p :=
  fun h => Occurrence.noConfusion h.1

theorem only_self_reaches_from_hinge (p : Occurrence)
    (h : Reaches exampleNet .hinge p) : p = .hinge := by
  induction h with
  | self => rfl
  | step h edge ih =>
    have bad : exampleNet.Prior .hinge _ := ih ▸ edge
    exact False.elim (no_outgoing_hinge_right _ bad)

theorem genuine_independent_hinge_and_rule_use_not_actual_source_connection :
    Origin exampleNet .hinge ∧ RuleReliance .hinge .target ∧
    ¬ Reaches exampleNet .hinge .target :=
  ⟨independent_hinge_exists,actual_rule_reliance_not_right_transfer.1,
    fun h => Occurrence.noConfusion (only_self_reaches_from_hinge _ h)⟩

end D2WrightBridge

#print axioms D2WrightBridge.positive_license_and_no_reject_strict
#print axioms D2WrightBridge.actual_required_acceptance_strict
#print axioms D2WrightBridge.constitutive_required_project_grants_strict_H
#print axioms D2WrightBridge.project_acceptance_dominates_reject
#print axioms D2WrightBridge.symmetric_entitlements_preclude_strict_H
#print axioms D2WrightBridge.nonvacuous_no_reject_does_not_give_accept
#print axioms D2WrightBridge.suspended_only_no_strict_H
#print axioms D2WrightBridge.inquiry_required_and_method_indispensable
#print axioms D2WrightBridge.both_candidate_hinges_meet_formal_conditions
#print axioms D2WrightBridge.local_project_has_strict_acceptance
#print axioms D2WrightBridge.equally_eligible_incompatible_hinges_before_choice
#print axioms D2WrightBridge.local_entitlement_not_nonarbitrary_global_H
#print axioms D2WrightBridge.universal_demarcation_excludes_equal_reject
#print axioms D2WrightBridge.constitutive_entitlement_is_origin_when_independent
#print axioms D2WrightBridge.actual_collateral_entitlement_connects
#print axioms D2WrightBridge.universal_actual_constitutive_source_would_close_title
#print axioms D2WrightBridge.independent_hinge_exists
#print axioms D2WrightBridge.actual_rule_reliance_not_right_transfer
#print axioms D2WrightBridge.no_outgoing_hinge_right
#print axioms D2WrightBridge.only_self_reaches_from_hinge
#print axioms D2WrightBridge.genuine_independent_hinge_and_rule_use_not_actual_source_connection
