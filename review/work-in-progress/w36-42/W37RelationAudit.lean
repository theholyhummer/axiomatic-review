import Init
namespace W37RelationAudit
structure Roles where
  shown : Nat
  receiver : Nat
def fullDetermination (a b : Roles) : Prop :=
  a.shown=b.shown ∧ a.receiver=b.receiver
theorem whole_role_identity {a b : Roles} (h : fullDetermination a b) : a=b := by
 cases a with
 | mk aS aR =>
   cases b with
   | mk bS bR =>
     rcases h with ⟨p,q⟩
     change aS=bS at p
     change aR=bR at q
     cases p
     cases q
     rfl
theorem shown_only_not_full :
  ∃ a b : Roles, a.shown=b.shown ∧ ¬ fullDetermination a b :=
  ⟨⟨1,0⟩,⟨1,1⟩,rfl,by intro h; cases h.2⟩
theorem receiver_only_not_full :
  ∃ a b : Roles, a.receiver=b.receiver ∧ ¬ fullDetermination a b :=
  ⟨⟨0,1⟩,⟨1,1⟩,rfl,by intro h; cases h.1⟩
theorem same_object_two_roles : ∃ a : Roles, a.shown=a.receiver :=
  ⟨⟨0,0⟩,rfl⟩
def completeRelation (hasShown hasReceiver : Prop) : Prop := hasShown ∧ hasReceiver
theorem remove_first_breaks_relation {S R : Prop} (h : ¬S) : ¬completeRelation S R :=
 fun k => h k.1
theorem remove_second_breaks_relation {S R : Prop} (h : ¬R) : ¬completeRelation S R :=
 fun k => h k.2
theorem external_condition_compatible :
  ∃ condition : Bool, condition=true ∧ completeRelation True True :=
  ⟨true,rfl,⟨True.intro,True.intro⟩⟩
#print axioms whole_role_identity
#print axioms shown_only_not_full
#print axioms receiver_only_not_full
#print axioms same_object_two_roles
#print axioms remove_first_breaks_relation
#print axioms remove_second_breaks_relation
#print axioms external_condition_compatible
end W37RelationAudit
