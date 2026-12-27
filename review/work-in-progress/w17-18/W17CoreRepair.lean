import Init
namespace W17CoreRepair
-- Explicit book premises: W10.t8* and t12* concern the existential aspect qua such.
theorem no_limit_in_existence_as_such
    (E L J : Prop) (he : E) (author : E → ¬ L) : ¬ (J ∧ L) := by
  intro h
  exact author he h.2
-- Exhaustively distinguish rule-governed judgment and receptivity after the intrinsic claim fails.
theorem role_partition (I J R : Prop) (i : I ∨ ¬ I) (j : J ∨ ¬ J) (r : R ∨ ¬ R) :
    I ∨ (¬ I ∧ J ∧ R) ∨ (¬ I ∧ J ∧ ¬ R) ∨ (¬ I ∧ ¬ J ∧ R) ∨ (¬ I ∧ ¬ J ∧ ¬ R) := by
  rcases i with hi|ni
  · exact Or.inl hi
  · rcases j with hj|nj <;> rcases r with hr|nr
    · exact Or.inr (Or.inl ⟨ni,hj,hr⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ni,hj,nr⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ni,nj,hr⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ni,nj,nr⟩)))
-- W10.27 supplies the actual prior theorem; a distinct potency may coexist without contradiction.
theorem no_potentiality_qua_actuality (E Q A : Prop) (he : E) (w10 : E → ¬ Q) (ha : A) : A ∧ ¬ Q := ⟨ha,w10 he⟩
-- W17 explicit definition of total cognitive act: each component is indispensable.
theorem five_roles_of_completed_judgment (T A B C D E : Prop) (ht : T)
    (a : T → A) (b : T → B) (c : T → C) (d : T → D) (e : T → E) : A ∧ B ∧ C ∧ D ∧ E :=
  ⟨a ht,b ht,c ht,d ht,e ht⟩
theorem cognitive_role_not_ontic_as_such (X : Type) (C O : X → Prop) (w : X)
    (hc : C w) (ho : ¬ O w) : ¬ (∀ x, C x → O x) := by
  intro h; exact ho (h w hc)
-- Actual source Q10.42: referent may remain while our report is removed.
theorem necessity_of_report_for_referent_refuted (R A : Prop) (r : R) (na : ¬ A) : ¬ (R → A) := by
  intro h; exact na (h r)
#print axioms no_limit_in_existence_as_such
#print axioms role_partition
#print axioms no_potentiality_qua_actuality
#print axioms five_roles_of_completed_judgment
#print axioms cognitive_role_not_ontic_as_such
#print axioms necessity_of_report_for_referent_refuted
end W17CoreRepair
