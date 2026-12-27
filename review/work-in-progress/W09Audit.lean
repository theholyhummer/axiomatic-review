namespace W09Audit
inductive Subject where | s | t
inductive Intension where | a | b
def actual : Subject → Bool → Prop := fun _ w => w = true
def judge (s : Subject) (w : Bool) : Prop := actual s w
def partOf : Intension → Subject → Prop
 | .a, .s => True
 | .b, .t => True
 | _, _ => False
theorem actualCondition : ∀ s w, judge s w → actual s w := by
 intro s w h
 exact h
theorem noJudgeWhenRaised : ∀ s w, ¬ actual s w → ¬ judge s w := by
 intro s w h
 exact h
theorem bothTrue : judge .s true ∧ judge .t true := ⟨rfl,rfl⟩
theorem noCommonEssence : ¬ ∃ k, ∀ s, partOf k s := by
 rintro ⟨k,h⟩
 cases k
 · exact h .t
 · exact h .s
theorem distributedTruthNeedDoesNotEntailCommonPart :
 (∀ s w, judge s w → actual s w) ∧ (judge .s true ∧ judge .t true) ∧
 ¬ ∃ k, ∀ s, partOf k s :=
 ⟨actualCondition,bothTrue,noCommonEssence⟩
end W09Audit
#print axioms W09Audit.actualCondition
#print axioms W09Audit.noJudgeWhenRaised
#print axioms W09Audit.bothTrue
#print axioms W09Audit.noCommonEssence
#print axioms W09Audit.distributedTruthNeedDoesNotEntailCommonPart
