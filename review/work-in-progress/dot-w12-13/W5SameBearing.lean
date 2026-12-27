-- W5 proposed repair: same changed judgment, full constitutive data and same-bearing precedence.
-- No claim about the independently existing metaphysical ground of its subject.
namespace W5Repair
variable {S H G R : Type}
structure ChangeJudgment where
  subject : S
  withdrawn : H
  acquired : H
  respect : G
  earlier : R
  later : R

def SameBearer (j : ChangeJudgment (S:=S) (H:=H) (G:=G) (R:=R)) (a : S) :=
  a = j.subject

-- W5 t3 and t4: the subject is an index of the same judgment, not a free replacement.
theorem sameJudgmentSameSubject {j : ChangeJudgment (S:=S) (H:=H) (G:=G) (R:=R)}
    {a b : S} (ha : SameBearer j a) (hb : SameBearer j b) : a = b :=
  ha.trans hb.symm

theorem noPriorBearerInSameJudge {j : ChangeJudgment (S:=S) (H:=H) (G:=G) (R:=R)}
    {prior : S → S → Prop} (irrefl : ∀ x, ¬ prior x x)
    {a b : S} (ha : SameBearer j a) (hb : SameBearer j b) :
    ¬ prior b a := by
  intro h
  have e := sameJudgmentSameSubject ha hb
  rw [← e] at h
  exact irrefl a h

-- W5 t3,t4,t7: exact data of the judgment, all in the same respect.
structure Facts (S H G R : Type) where
  actual : S → R → Prop
  has : S → H → G → R → Prop
  precedes : R → R → Prop

def CompleteData (j : ChangeJudgment (S:=S) (H:=H) (G:=G) (R:=R))
  (f : Facts S H G R) : Prop :=
  f.actual j.subject j.earlier ∧ f.actual j.subject j.later ∧
    f.has j.subject j.withdrawn j.respect j.earlier ∧
    ¬ f.has j.subject j.withdrawn j.respect j.later ∧
    ¬ f.has j.subject j.acquired j.respect j.earlier ∧
    f.has j.subject j.acquired j.respect j.later ∧
    f.precedes j.earlier j.later

def PreservesData (j : ChangeJudgment (S:=S) (H:=H) (G:=G) (R:=R))
  (f g : Facts S H G R) : Prop :=
   (f.actual j.subject j.earlier → g.actual j.subject j.earlier) ∧
   (f.actual j.subject j.later → g.actual j.subject j.later) ∧
   (f.has j.subject j.withdrawn j.respect j.earlier → g.has j.subject j.withdrawn j.respect j.earlier) ∧
   (¬ f.has j.subject j.withdrawn j.respect j.later → ¬ g.has j.subject j.withdrawn j.respect j.later) ∧
   (¬ f.has j.subject j.acquired j.respect j.earlier → ¬ g.has j.subject j.acquired j.respect j.earlier) ∧
   (f.has j.subject j.acquired j.respect j.later → g.has j.subject j.acquired j.respect j.later) ∧
   (f.precedes j.earlier j.later → g.precedes j.earlier j.later)

-- Actual complete data entails the same judgment in every valuation preserving that data;
-- exactly the relevant local sense of completeness, not a causal theory.
theorem completeDataPreservesJudgment
    {j : ChangeJudgment (S:=S) (H:=H) (G:=G) (R:=R)}
    {f g : Facts S H G R}
    (hf : CompleteData j f) (hg : PreservesData j f g) : CompleteData j g := by
  obtain ⟨a,b,c,d,e,fv,k⟩ := hf
  obtain ⟨ha,hb,hc,hd,he,hf,hk⟩ := hg
  exact ⟨ha a,hb b,hc c,hd d,he e,hf fv,hk k⟩

-- Q9 principle on a transfer-only network with nonempty source material.
-- Empty valuation satisfies every transfer rule, hence the rules alone do not entail target.
def PureTransfer (rules : List (List Nat × Nat)) :=
  ∀ r ∈ rules, r.1 ≠ []

def Satisfies (V : Nat → Prop) (rules : List (List Nat × Nat)) :=
  ∀ r ∈ rules, (∀ i ∈ r.1, V i) → V r.2

theorem emptySatisfiesPureTransfer {rules : List (List Nat × Nat)}
    (h : PureTransfer rules) : Satisfies (fun _ => False) rules := by
  intro r hr hs
  cases e : r.1 with
  | nil => exact h r hr e
  | cons a as =>
      have hm : a ∈ r.1 := e.symm ▸ List.Mem.head as
      exact hs a hm

theorem noEntailmentByPureTransfers {rules : List (List Nat × Nat)}
    (h : PureTransfer rules) (target : Nat) :
    ¬ (∀ V : Nat → Prop, Satisfies V rules → V target) := by
  intro hh
  exact hh (fun _ => False) (emptySatisfiesPureTransfer h)

-- Distinct judgments can have different first bearers. The local repair cannot infer global identity.
theorem distinctJudgmentSubjects :
    ∃ j1 j2 : ChangeJudgment (S:=Bool) (H:=Unit) (G:=Unit) (R:=Bool),
      SameBearer j1 false ∧ SameBearer j2 true ∧ j1.subject ≠ j2.subject := by
  refine ⟨⟨false,(),(),(),false,true⟩,⟨true,(),(),(),false,true⟩,rfl,rfl,?_⟩
  decide

#print axioms sameJudgmentSameSubject
#print axioms noPriorBearerInSameJudge
#print axioms completeDataPreservesJudgment
#print axioms emptySatisfiesPureTransfer
#print axioms noEntailmentByPureTransfers
#print axioms distinctJudgmentSubjects
end W5Repair
