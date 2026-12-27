namespace AgentTitleRepair
-- A title of presently acting on a specified act has the exact role of
-- Q32 t4*: attribution of the actual act in the relevant respect.
def ActingTitle (actual attribution : Prop) : Prop := actual ∧ attribution
theorem actingTitle_requires_actual {a r : Prop} : ActingTitle a r → a :=
  And.left
theorem noAct_noActingTitle {a r : Prop} (h : ¬ a) : ¬ ActingTitle a r :=
  fun t => h t.1
-- Distinguish the subject's presence/capacity from that title.
def SubjectPresent (_ : Bool) : Prop := True
def ActualAct (w : Bool) : Prop := w = true
def Assigned (_ : Bool) : Prop := True
theorem present_without_acting_title :
    SubjectPresent false ∧ ¬ ActingTitle (ActualAct false) (Assigned false) := by
  exact ⟨trivial, noAct_noActingTitle (by intro h; cases h)⟩
theorem same_subject_present_in_both :
    (∀ w, SubjectPresent w) ∧ ActingTitle (ActualAct true) (Assigned true) := by
  exact ⟨fun _ => trivial, ⟨rfl, trivial⟩⟩
#print axioms actingTitle_requires_actual
#print axioms noAct_noActingTitle
#print axioms present_without_acting_title
#print axioms same_subject_present_in_both
end AgentTitleRepair

-- Lean 4.19.0 --trust=0 output:
-- 'AgentTitleRepair.actingTitle_requires_actual' does not depend on any axioms
-- 'AgentTitleRepair.noAct_noActingTitle' does not depend on any axioms
-- 'AgentTitleRepair.present_without_acting_title' does not depend on any axioms
-- 'AgentTitleRepair.same_subject_present_in_both' does not depend on any axioms
