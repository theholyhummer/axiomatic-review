import Lean
namespace W56W57
-- Same numerical report and fixed actual bearer: Q11/17.
theorem sameActualReportSameBearer {R U : Type} (B : R → U → Prop)
  (unique : ∀ r a b, B r a → B r b → a=b) {r : R} {a b : U}
  (ha : B r a) (hb : B r b) : a=b := unique r a b ha hb
theorem extraDirectBearerImpossible {R U : Type} (B : R → U → Prop)
  (unique : ∀ r a b, B r a → B r b → a=b) {r : R} {a b : U}
  (ha : B r a) (hb : B r b) (ne : a≠b) : False := ne (unique r a b ha hb)
-- Local causal condition not equivalent to a second direct bearer.
def Bearer (_ : Unit) (u : Bool) : Prop := u=false
def Contributor (_ : Unit) (u : Bool) : Prop := u=true
theorem causalContributorCountermodel :
  (∀ r a b, Bearer r a → Bearer r b → a=b) ∧
  Bearer () false ∧ Contributor () true ∧ ¬ Bearer () true := by
  refine ⟨?_,rfl,rfl,?_⟩
  · intro r a b ha hb; exact ha.trans hb.symm
  · intro h; exact Bool.noConfusion h
-- W56: a body-condition of occurrence alone leaves different matching valuations.
def Occurs (_ : Bool) : Prop := True
def BodilyCondition (_ : Bool) : Prop := True
def Matches (w : Bool) : Prop := w=true
theorem occurrenceConditionNotWarrant :
  (∀ w, Occurs w ∧ BodilyCondition w) ∧ Matches true ∧ ¬ Matches false :=
 ⟨fun _ => ⟨True.intro,True.intro⟩,rfl,fun h => Bool.noConfusion h⟩
-- First-reception relation with a corporeal received item does not from that description alone fix a predicate on its bearer.
def Receives (_ : Bool) : Prop := True
def AcquiredBody (_ : Bool) : Prop := True
def BearerBody (w : Bool) : Prop := w=true
theorem receptionRoleNonEntailment :
 (∀ w, Receives w ∧ AcquiredBody w) ∧ BearerBody true ∧ ¬ BearerBody false :=
 ⟨fun _ => ⟨True.intro,True.intro⟩,rfl,fun h => Bool.noConfusion h⟩
-- Persistence at the next resource is separate from identity of the current actual report.
def CurrentCenter (_ : Bool) : Prop := True
def SameAtNext (w : Bool) : Prop := w=true
theorem currentReportNotPersistence :
 (∀ w, CurrentCenter w) ∧ SameAtNext true ∧ ¬ SameAtNext false :=
 ⟨fun _ => True.intro,rfl,fun h=>Bool.noConfusion h⟩
end W56W57
#print axioms W56W57.sameActualReportSameBearer
#print axioms W56W57.extraDirectBearerImpossible
#print axioms W56W57.causalContributorCountermodel
#print axioms W56W57.occurrenceConditionNotWarrant
#print axioms W56W57.receptionRoleNonEntailment
#print axioms W56W57.currentReportNotPersistence
