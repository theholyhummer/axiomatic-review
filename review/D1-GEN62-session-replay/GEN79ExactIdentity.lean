import GEN79ConeErasure
open GEN79ConeErasure
namespace GEN79ExactIdentity
inductive Node where
 | independent
 | result : Nat → Node
 | authority : Nat → Node
 deriving DecidableEq
inductive RuleId where
 | result : Nat → RuleId
 | authority : Nat → RuleId
 deriving DecidableEq
def out : RuleId → Node
 | .result n => .result n
 | .authority n => .authority n
def in1 : RuleId → Node
 | .result n => .result (n+1)
 | .authority n => .result (n+1)
def in2 : RuleId → Node
 | .result n => .authority n
 | .authority n => .authority (n+1)
def grant (k : RuleId) : Grant Node :=
 ⟨fun x=> x=in1 k ∨ x=in2 k,out k⟩
def R (g : Grant Node) : Prop := ∃ k,g=grant k
abbrev Val := Node → Prop
def actualAcceptance (_:Node) : Nat := 1
def actualRejection (_:Node) : Nat := 0
def actual : Val := fun x=>actualRejection x < actualAcceptance x
theorem actualH (x:Node) : actual x := Nat.zero_lt_succ 0
def Target : Node := .result 0
def ruleEdge1 (k : RuleId) : Edge R (in1 k) (out k) :=
 ⟨grant k,⟨k,rfl⟩,Or.inl rfl,rfl⟩
def ruleEdge2 (k : RuleId) : Edge R (in2 k) (out k) :=
 ⟨grant k,⟨k,rfl⟩,Or.inr rfl,rfl⟩
theorem actualLaws : LocalLaws R actual := fun g _ _ => actualH g.out
theorem nonemptyRules : Nonempty R := by
 intro g hg
 obtain ⟨k,e⟩:=hg
 subst g
 exact ⟨in1 k,Or.inl rfl⟩
theorem noIndependentEdgeIn {s : Node} : ¬Edge R s .independent := by
 intro ⟨g,⟨k,ek⟩,_,e⟩
 subst g
 cases k <;> cases e
theorem independentOrigin : Origin R actual .independent :=
 ⟨actualH _,fun ⟨_,e⟩=>noIndependentEdgeIn e⟩
theorem noIndependentEdgeOut {t : Node} : ¬Edge R .independent t := by
 intro ⟨g,⟨k,ek⟩,e,_⟩
 subst g
 cases k <;> rcases e with e|e <;> cases e
theorem noIndependentPathToTarget : ¬Path R .independent Target := by
 intro p
 cases p with
 | prepend e _ => exact noIndependentEdgeOut e
theorem onlyIndependentOrigin {r:Node} (o:Origin R actual r) :
 r = .independent := by
 cases r with
 | independent => rfl
 | result n => exact False.elim (o.2 ⟨_,ruleEdge1 (.result n)⟩)
 | authority n => exact False.elim (o.2 ⟨_,ruleEdge2 (.authority n)⟩)
theorem noConnectedOrigin : ¬ConnectedOrigin R actual Target := by
 intro ⟨r,o,p⟩
 have he:=onlyIndependentOrigin o
 subst r
 exact noIndependentPathToTarget p
def rank : Node → Nat
 | .independent => 0
 | .result n => 2*n
 | .authority n => 2*n+1
theorem strictEdge {a b:Node} (e:Edge R a b) : rank b < rank a := by
 obtain ⟨g,⟨k,ek⟩,hs,ho⟩:=e
 subst g
 change out k=b at ho
 subst b
 change a=in1 k ∨ a=in2 k at hs
 rcases hs with hx|hx
 · subst a
   cases k with
   | result n =>
     change 2*n < 2*(n+1)
     rw [Nat.mul_succ]
     exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)
   | authority n =>
     change 2*n+1 < 2*(n+1)
     rw [Nat.mul_succ]
     exact Nat.lt_succ_self _
 · subst a
   cases k with
   | result n => exact Nat.lt_succ_self _
   | authority n =>
     change 2*n+1 < 2*(n+1)+1
     rw [Nat.mul_succ]
     exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)
-- Its actual comparative certificate has identified occurrence and
-- identified selected source grant, not just a truth/admission flag.
inductive Place where
 | direct
 | transfer : RuleId → Place
 deriving DecidableEq
def chosenPlace : Node → Place
 | .independent => .direct
 | .result n => .transfer (.result n)
 | .authority n => .transfer (.authority n)
structure Certificate (x:Node) where
 grantPlace : Place
 actualPlace : grantPlace=chosenPlace x
 acceptRank : Nat
 rejectRank : Nat
 acceptExact : acceptRank = actualAcceptance x
 rejectExact : rejectRank = actualRejection x
 preferred : rejectRank < acceptRank
def selected (x:Node) : Certificate x :=
 ⟨chosenPlace x,rfl,1,0,rfl,rfl,by decide⟩
def derived (k:RuleId) (a : Certificate (in1 k)) (b : Certificate (in2 k))
 (compatible : max a.rejectRank b.rejectRank < min a.acceptRank b.acceptRank) :
 Certificate (out k) := by
 have exactPlace : chosenPlace (out k)=.transfer k := by cases k <;> rfl
 refine ⟨.transfer k,exactPlace.symm,min a.acceptRank b.acceptRank,
         max a.rejectRank b.rejectRank,?_,?_,compatible⟩
 · rw [a.acceptExact,b.acceptExact];rfl
 · rw [a.rejectExact,b.rejectExact];rfl
def compatibility (k:RuleId) :
 max (selected (in1 k)).rejectRank (selected (in2 k)).rejectRank <
 min (selected (in1 k)).acceptRank (selected (in2 k)).acceptRank := by
 change 0 < 1
 exact Nat.zero_lt_succ 0
structure TransferEvent (k:RuleId) where
 source1 : Certificate (in1 k)
 source2 : Certificate (in2 k)
 computed : Certificate (out k)
 admissibleApplication :
  max source1.rejectRank source2.rejectRank < min source1.acceptRank source2.acceptRank
 actualOutput : computed=derived k source1 source2 admissibleApplication
def event (k:RuleId) : TransferEvent k :=
 ⟨selected (in1 k),selected (in2 k),
 derived k (selected (in1 k)) (selected (in2 k)) (compatibility k),
 compatibility k,rfl⟩
theorem exactOutput (k:RuleId) : (event k).computed = selected (out k) := by
 cases k <;> rfl
-- All incoming certificates really are outputs of the identified
-- other transfer event, not merely equal truth values.
theorem resultFirstExact (n:Nat) :
 (event (.result n)).source1=(event (.result (n+1))).computed :=
 (exactOutput (.result (n+1))).symm
theorem resultSecondExact (n:Nat) :
 (event (.result n)).source2=(event (.authority n)).computed :=
 (exactOutput (.authority n)).symm
theorem authorityFirstExact (n:Nat) :
 (event (.authority n)).source1=(event (.result (n+1))).computed :=
 (exactOutput (.result (n+1))).symm
theorem authoritySecondExact (n:Nat) :
 (event (.authority n)).source2=(event (.authority (n+1))).computed :=
 (exactOutput (.authority (n+1))).symm
-- A grant's positive direction ensures comparative output as above.
-- Exact active-input erasure tested for both materials; a node's
-- absence cannot be replaced by another proof of the content here.
def Applicable (v : Val) (k : RuleId) : Prop := v (in1 k) ∧ v (in2 k)
theorem removesUse1 {v:Val} {k:RuleId} (h:¬v (in1 k)) : ¬Applicable v k :=
 fun ap=>h ap.1
theorem removesUse2 {v:Val} {k:RuleId} (h:¬v (in2 k)) : ¬Applicable v k :=
 fun ap=>h ap.2
-- Nonlocal domain condition: preserved unrelated direct root, and
-- cofinal paired active rights in the very domain used by the
-- demonstrative obligation. This is not merely a root or local law.
def Domain (v:Val) : Prop :=
 v .independent ∧ ∀ n,∃ m,n≤m ∧ v (.result m) ∧ v (.authority m)
-- Content of the result and authority claims is explicit:
-- P(n) is the attained pair claim at some stage >= n; C(n) is
-- the cofinal-pair domain claim on the entire corresponding tail.
-- The predicate v x is a comparative right to accept that content,
-- not its propositional truth. C(0) is exactly the rights-dependent
-- part of Domain, whose actual normative certificate is a transfer
-- event in the graph, with exact incoming occurrence identity.
def PairClaim (v:Val) (n:Nat) : Prop :=
 ∃ m,n≤m ∧ v (.result m) ∧ v (.authority m)
def TailClaim (v:Val) (n:Nat) : Prop :=
 ∀ k,n≤k → PairClaim v k
def Content (v:Val) : Node → Prop
 | .independent => True
 | .result n => PairClaim v n
 | .authority n => TailClaim v n
theorem domainExactlyAuthorityClaim (v:Val) :
 Domain v ↔ v .independent ∧ Content v (.authority 0) := by
 constructor
 · intro d
   exact ⟨d.1,fun k _=>d.2 k⟩
 · intro d
   exact ⟨d.1,fun k=>d.2 k (Nat.zero_le k)⟩
theorem contentFromAdmitted {v:Val} (d:Domain v) (x:Node) :
 Content v x := by
 cases x with
 | independent => exact True.intro
 | result n => exact d.2 n
 | authority n => exact fun k _=>d.2 k
theorem resultContentLaw {v:Val} (n:Nat)
 (_p:Content v (.result (n+1))) (c:Content v (.authority n)) :
 Content v (.result n) := c n (Nat.le_refl n)
theorem authorityContentLaw {v:Val} (n:Nat)
 (_p:Content v (.result (n+1))) (c:Content v (.authority (n+1))) :
 Content v (.authority n) := by
 intro k _
 obtain ⟨m,hle,hm,hc⟩:=c (k+(n+1)) (Nat.le_add_left _ _)
 exact ⟨m,Nat.le_trans (Nat.le_add_right _ _) hle,hm,hc⟩
-- The local normative applications use both precise certificates
-- even if semantic entailment happens to have a different proof.
-- No available alternative is automatically an actual grant source.
theorem actualDomain : Domain actual :=
 ⟨actualH _,fun n=>⟨n,Nat.le_refl n,actualH _,actualH _⟩⟩
theorem descend {v:Val} (l:LocalLaws R v) (n d:Nat)
 (p:v (.result (n+d))) (c:v (.authority (n+d))) :
 v (.result n) ∧ v (.authority n) := by
 induction d with
 | zero => exact ⟨p,c⟩
 | succ d ih =>
   have p':v (.result ((n+d)+1)):=p
   have c':v (.authority ((n+d)+1)):=c
   have gotC:v (.authority (n+d)) := by
     apply l (grant (.authority (n+d))) ⟨_,rfl⟩
     intro x hx
     change x=in1 (.authority (n+d)) ∨ x=in2 (.authority (n+d)) at hx
     rcases hx with hx|hx
     · subst x; exact p'
     · subst x; exact c'
   have gotP:v (.result (n+d)) := by
     apply l (grant (.result (n+d))) ⟨_,rfl⟩
     intro x hx
     change x=in1 (.result (n+d)) ∨ x=in2 (.result (n+d)) at hx
     rcases hx with hx|hx
     · subst x; exact p'
     · subst x; exact gotC
   exact ih gotP gotC
theorem addOfLe {n m:Nat} (le:n≤m) : ∃ d,m=n+d := by
 induction le with
 | refl=>exact ⟨0,rfl⟩
 | @step m le ih=>
  obtain ⟨d,e⟩:=ih
  exact ⟨d+1,congrArg Nat.succ e⟩
theorem allAdmittedRights {v:Val} (dv:Domain v) (law:LocalLaws R v) :
 ∀ x,v x := by
 intro x
 cases x with
 | independent => exact dv.1
 | result n =>
   obtain ⟨m,le,p,c⟩:=dv.2 n
   obtain ⟨d,e⟩:=addOfLe le
   subst m
   exact (descend law n d p c).1
 | authority n =>
   obtain ⟨m,le,p,c⟩:=dv.2 n
   obtain ⟨d,e⟩:=addOfLe le
   subst m
   exact (descend law n d p c).2
theorem actualObligation : ActualObligation R actual Domain Target := by
 intro v dv _ law
 obtain ⟨m,le,p,c⟩:=dv.2 0
 obtain ⟨d,e⟩:=addOfLe le
 subst m
 exact (descend law 0 d p c).1
theorem resultPath0 (n:Nat) : Path R (.result n) Target := by
 induction n with
 | zero=> exact Path.refl _
 | succ n ih=>exact Path.prepend (ruleEdge1 (.result n)) ih
theorem authorityPath0 (n:Nat) : Path R (.authority n) Target :=
 Path.prepend (ruleEdge2 (.result n)) (resultPath0 n)
theorem allOutInside (k:RuleId) : Path R (out k) Target := by
 cases k with
 | result n => exact resultPath0 n
 | authority n => exact authorityPath0 n
theorem allIn1Inside (k:RuleId) : Path R (in1 k) Target := by
 cases k <;> apply resultPath0
def StrongLaws (v:Val) : Prop := ∀ k,v (out k) ↔ Applicable v k
theorem actualStrongLaws : StrongLaws actual :=
 fun _=>⟨fun _=>⟨actualH _,actualH _⟩,fun _=>actualH _⟩
theorem erasedStrongLaws : StrongLaws (ConeErased R actual Target) := by
 intro k
 constructor
 · intro h
   exact False.elim (coneErasedInside R actual (allOutInside k) h)
 · intro h
   exact False.elim (coneErasedInside R actual (allIn1Inside k) h.1)
theorem BStrongLaws : StrongLaws (B R actual) := by
 intro k
 constructor
 · intro h
   obtain ⟨r,o,p⟩:=h
   exact False.elim (noConnectedOrigin ⟨r,o,pathAppend R p (allOutInside k)⟩)
 · intro h
   obtain ⟨r,o,p⟩:=h.1
   exact False.elim (noConnectedOrigin ⟨r,o,pathAppend R p (allIn1Inside k)⟩)
theorem erasedKeepsIndependent : ConeErased R actual Target .independent :=
 ⟨actualH _,noIndependentPathToTarget⟩
theorem erasedKeepsOrigins : KeepsOrigins R actual (ConeErased R actual Target) :=
 coneErasedOrigins R actual noConnectedOrigin
theorem erasedKeepsLaws : LocalLaws R (ConeErased R actual Target) :=
 coneErasedLaws R actual actualLaws nonemptyRules Target
theorem erasedFailsAdmission : ¬Domain (ConeErased R actual Target) :=
 obstruction R actual Domain actualLaws nonemptyRules actualObligation noConnectedOrigin
theorem BPreservesLaws : LocalLaws R (B R actual) :=
 BLaws R actual nonemptyRules
theorem BFailsAdmission : ¬Domain (B R actual) := by
 intro ad
 exact noConnectedOrigin (positiveB R actual Domain nonemptyRules Target actualObligation ad)
-- Exact structural source test; no claim this constructs actual
-- metaphysically authoritative rights outside the stipulated model.
theorem countertest :
 Origin R actual .independent ∧
 actual Target ∧ ¬ConnectedOrigin R actual Target ∧
 ActualObligation R actual Domain Target ∧
 KeepsOrigins R actual (ConeErased R actual Target) ∧
 LocalLaws R (ConeErased R actual Target) ∧
 ¬Domain (ConeErased R actual Target) :=
 ⟨independentOrigin,actualH _,noConnectedOrigin,actualObligation,
  erasedKeepsOrigins,erasedKeepsLaws,erasedFailsAdmission⟩
#print axioms actualH
#print axioms ruleEdge1
#print axioms ruleEdge2
#print axioms actualLaws
#print axioms nonemptyRules
#print axioms independentOrigin
#print axioms onlyIndependentOrigin
#print axioms noConnectedOrigin
#print axioms strictEdge
#print axioms compatibility
#print axioms exactOutput
#print axioms resultFirstExact
#print axioms resultSecondExact
#print axioms authorityFirstExact
#print axioms authoritySecondExact
#print axioms removesUse1
#print axioms removesUse2
#print axioms domainExactlyAuthorityClaim
#print axioms contentFromAdmitted
#print axioms resultContentLaw
#print axioms authorityContentLaw
#print axioms actualDomain
#print axioms descend
#print axioms addOfLe
#print axioms allAdmittedRights
#print axioms actualObligation
#print axioms resultPath0
#print axioms authorityPath0
#print axioms allOutInside
#print axioms allIn1Inside
#print axioms actualStrongLaws
#print axioms erasedStrongLaws
#print axioms BStrongLaws
#print axioms erasedKeepsIndependent
#print axioms erasedKeepsOrigins
#print axioms erasedKeepsLaws
#print axioms erasedFailsAdmission
#print axioms BPreservesLaws
#print axioms BFailsAdmission
#print axioms countertest
end GEN79ExactIdentity
