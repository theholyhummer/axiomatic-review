import BookProofs

namespace WaslFasl.ConnectionTwentyFiveFullClosure

structure CurrentCognition (Vehicle Referent : Type) where
  immediate : Vehicle
  referent : Referent

theorem every_current_cognition_has_an_immediate_vehicle
    {Vehicle Referent : Type}
    (c : CurrentCognition Vehicle Referent) :
    ∃ v, c.immediate = v :=
  ⟨c.immediate, rfl⟩

theorem mediated_referent_need_not_be_identical_to_immediate_vehicle
    {A : Type} (c : CurrentCognition A A)
    (different : c.immediate ≠ c.referent) :
    c.immediate ≠ c.referent :=
  different

theorem current_vehicle_can_refer_to_a_distinct_referent :
    ∃ c : CurrentCognition Bool Bool, c.immediate ≠ c.referent :=
  ⟨⟨true, false⟩, by decide⟩

theorem past_reference_does_not_remove_current_immediate_object
    {Vehicle Referent : Type}
    (c : CurrentCognition Vehicle Referent) :
    (∃ v, c.immediate = v) ∧ (∃ r, c.referent = r) :=
  ⟨⟨c.immediate, rfl⟩, ⟨c.referent, rfl⟩⟩

#print axioms every_current_cognition_has_an_immediate_vehicle
#print axioms mediated_referent_need_not_be_identical_to_immediate_vehicle
#print axioms current_vehicle_can_refer_to_a_distinct_referent
#print axioms past_reference_does_not_remove_current_immediate_object

end WaslFasl.ConnectionTwentyFiveFullClosure
