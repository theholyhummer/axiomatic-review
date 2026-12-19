import Init
namespace T4Witness

theorem fails_at_present_resource
    {Resource : Type} (material condition observation : Resource → Prop)
    (r : Resource)
    (necessity : material r → condition r)
    (observed : observation r)
    (incompatibility : observation r → condition r → False) :
    ¬ material r :=
  fun holds => incompatibility observed (necessity holds)

theorem necessary_condition_alone_does_not_identify_failure :
    ∃ (material condition : Prop),
      (material → condition) ∧ ¬ material ∧ condition :=
  ⟨True ∧ False, True, And.left, And.right, True.intro⟩

theorem even_all_designated_conditions_need_not_locate_failure :
    ∃ (material : Prop) (condition : Bool → Prop),
      (∀ k, material → condition k) ∧ ¬ material ∧
        ¬ (∃ k, ¬ condition k) :=
  ⟨False, fun _ => True, (fun _ _ => True.intro), id,
    (fun ⟨_, h⟩ => h True.intro)⟩

#print axioms fails_at_present_resource
#print axioms necessary_condition_alone_does_not_identify_failure
#print axioms even_all_designated_conditions_need_not_locate_failure

end T4Witness
