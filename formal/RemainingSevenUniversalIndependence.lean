import BookProofs
import ConnectionsEightFiveToTwelveClosure
import ConnectionsElevenToFifteenAudit
import ConnectionsSixteenToTwentyAudit
import ConnectionFourteenMotionAndThirtyFourClosure

namespace WaslFasl.RemainingSevenUniversalIndependence

namespace HyleUniversal

def Realized (_ : Bool) : Prop := True
def Capable (x : Bool) : Prop := x = true
def FirstHyle (x : Bool) : Prop := x = true
def SpecialMotion (x : Bool) : Prop := x = true
def BroadMotion (_ : Bool) : Prop := True

theorem unique_first_hyle :
    ∃ x : Bool, FirstHyle x ∧ ∀ y : Bool, FirstHyle y → y = x := by
  refine ⟨true, rfl, ?_⟩
  intro y hy
  exact hy

theorem local_acceptance_condition :
    ∀ x, Capable x → Realized x → FirstHyle x := by
  intro x capable _
  exact capable

theorem special_motion_and_hyle_are_coextensive :
    ∀ x, SpecialMotion x ↔ FirstHyle x := by
  intro x
  rfl

theorem realized_item_can_lack_hyle :
    ∃ x, Realized x ∧ ¬ FirstHyle x := by
  refine ⟨false, True.intro, ?_⟩
  intro h
  exact Bool.noConfusion h

theorem broad_motion_can_lack_hyle_and_special_motion :
    ∃ x, BroadMotion x ∧ ¬ FirstHyle x ∧ ¬ SpecialMotion x := by
  refine ⟨false, True.intro, ?_, ?_⟩
  · intro h
    exact Bool.noConfusion h
  · intro h
    exact Bool.noConfusion h

#print axioms unique_first_hyle
#print axioms local_acceptance_condition
#print axioms special_motion_and_hyle_are_coextensive
#print axioms realized_item_can_lack_hyle
#print axioms broad_motion_can_lack_hyle_and_special_motion
end HyleUniversal

namespace DistinctExternalGround

def Actual (_ : Bool) : Prop := True
def Ground (a b : Bool) : Prop := a = false ∧ b = true
def Form (_ : Bool) : Prop := False
def Hyle (_ : Bool) : Prop := False

theorem ground_irreflexive : ∀ x, ¬ Ground x x := by
  intro x h
  rcases h with ⟨ha, hb⟩
  cases x
  · exact Bool.noConfusion hb
  · exact Bool.noConfusion ha

theorem ground_transitive :
    ∀ a b c, Ground a b → Ground b c → Ground a c := by
  intro a b c hab hbc
  rcases hab with ⟨_, hbTrue⟩
  rcases hbc with ⟨hbFalse, _⟩
  have impossible : true = false := hbTrue.symm.trans hbFalse
  exact False.elim (Bool.noConfusion impossible)

theorem distinct_actual_ground_model :
    Actual false ∧ Actual true ∧ false ≠ true ∧ Ground false true := by
  refine ⟨True.intro, True.intro, ?_, ?_⟩
  · decide
  · exact ⟨rfl, rfl⟩

theorem external_ground_survives_exclusion_of_form_and_hyle :
    (∀ x, ¬ Form x) ∧ (∀ x, ¬ Hyle x) ∧ Ground false true := by
  refine ⟨?_, ?_, ?_⟩
  · intro x h
    exact h
  · intro x h
    exact h
  · exact ⟨rfl, rfl⟩

#print axioms ground_irreflexive
#print axioms ground_transitive
#print axioms distinct_actual_ground_model
#print axioms external_ground_survives_exclusion_of_form_and_hyle
end DistinctExternalGround

namespace NecessaryReferent

def Holds (entity : Bool) (_ : Bool) : Prop := entity = true
def Realized (entity : Bool) : Prop := entity = true
def RouteSucceeds (_ : Bool) : Prop := False

def Necessary (entity : Bool) : Prop :=
  ∀ state : Bool, Holds entity state

theorem a_realized_necessary_referent_is_consistent_with_failed_routes :
    ∃ entity : Bool,
      Realized entity ∧ Necessary entity ∧ ¬ RouteSucceeds entity := by
  refine ⟨true, rfl, ?_, ?_⟩
  · intro state
    rfl
  · exact id

#print axioms a_realized_necessary_referent_is_consistent_with_failed_routes
end NecessaryReferent

namespace AppearanceExternality

def Appears (_ : Bool) : Prop := True
def TrueJudgment (x : Bool) : Prop := x = true
def External (x : Bool) : Prop := x = true

theorem true_judgment_still_reaches_external :
    ∀ x, TrueJudgment x → External x := by
  intro x h
  exact h

theorem appearance_alone_does_not_force_externality :
    ∃ x, Appears x ∧ ¬ External x := by
  refine ⟨false, True.intro, ?_⟩
  intro h
  exact Bool.noConfusion h

#print axioms true_judgment_still_reaches_external
#print axioms appearance_alone_does_not_force_externality
end AppearanceExternality

end WaslFasl.RemainingSevenUniversalIndependence
