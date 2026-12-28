namespace W14Functional
universe u v
structure Scope (A : Type u) where
  topic : A → Prop
  receptivity : A → Prop
  roleHyle : A → Prop
  rankExist : A → Prop
  rankToTopic : ∀ x, rankExist x → topic x
  topicToReceptivity : ∀ x, topic x → receptivity x
  hyleRole : ∀ x, (topic x ∧ receptivity x) ↔ roleHyle x
theorem rank_depends_on_role {A : Type u} (S : Scope A) :
 ∀ x, S.rankExist x → S.roleHyle x := by
 intro x hx
 exact (S.hyleRole x).mp ⟨S.rankToTopic x hx,S.topicToReceptivity x (S.rankToTopic x hx)⟩
theorem removal_of_role_removes_rank {A : Type u} (S : Scope A) (x : A)
 (h : ¬ S.roleHyle x) : ¬ S.rankExist x :=
 fun hx => h (rank_depends_on_role S x hx)
structure Intent (C : Type u) (T : Type v) where
 content : T → C
 token : T → T
 pureExist : T → Prop
 chosen : T → C
theorem same_content_distinct_tokens {C : Type u} {T : Type v} (i : Intent C T)
 (a b : T) (same : i.content a = i.content b) (different : a ≠ b) :
 ¬ (∀ x y, i.content x = i.content y → x = y) := by
 intro h
 exact different (h a b same)
theorem mere_occurrence_not_determinative {C : Type u} {T : Type v}
 (i : Intent C T) (a b : T)
 (same : i.pureExist a ↔ i.pureExist b) (different : i.chosen a ≠ i.chosen b) :
 ¬ (∀ x y, (i.pureExist x ↔ i.pureExist y) → i.chosen x = i.chosen y) :=
 fun h => different (h a b same)
theorem functional_not_ontic : ∃ (functional ontic : Prop), functional ∧ ¬ ontic :=
 ⟨True,False,True.intro,fun h => h⟩
theorem concealed_nonentailment {A : Type u} (structural external : A → Prop)
 (x : A) (hs : structural x) (he : ¬ external x) :
 ¬ (∀ y, structural y → external y) :=
 fun h => he (h x hs)
#print axioms rank_depends_on_role
#print axioms removal_of_role_removes_rank
#print axioms same_content_distinct_tokens
#print axioms mere_occurrence_not_determinative
#print axioms functional_not_ontic
#print axioms concealed_nonentailment
end W14Functional
