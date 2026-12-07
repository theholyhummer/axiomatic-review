set_option warningAsError true

namespace WaslFasl.ObligationsEightToThirteenClosure

namespace O8

def UnifiedKnowledgeContent (b : Bool) : Bool := b

theorem numerical_unity_allows_distinct_contents :
    UnifiedKnowledgeContent false ≠ UnifiedKnowledgeContent true := by
  decide

theorem detailed_distinction_conflicts_with_content_collapse
    {C : Type} (a b : C) (different : a ≠ b) (collapse : a = b) : False :=
  different collapse

end O8

namespace O9

theorem distinct_required_condition_conflicts_with_self_sufficiency
    {A : Type} (self attr : A)
    (different : attr ≠ self)
    (required : A → Prop)
    (attrRequired : required attr)
    (onlySelfCanBeRequired : ∀ x, required x → x = self) : False :=
  different (onlySelfCanBeRequired attr attrRequired)

theorem bare_distinction_does_not_supply_requiredness :
    ∃ self attr : Bool, self ≠ attr := by
  exact ⟨false,true,by decide⟩

end O9

namespace O10

theorem countermodel_refutes_prophecy_entailment
    {K N : Prop} (k : K) (notN : ¬ N) :
    ¬ (K → N) := by
  intro entails
  exact notN (entails k)

theorem independent_bridge_yields_prophecy
    {K N : Prop} (k : K) (bridge : K → N) : N :=
  bridge k

end O10

namespace O11

theorem event_without_revelation_refutes_entailment
    {E W : Prop} (event : E) (notW : ¬ W) :
    ¬ (E → W) := by
  intro entails
  exact notW (entails event)

def RevealedMessage (m : Bool) : Prop := m = true

theorem existential_revelation_does_not_select_a_message :
    (∃ m : Bool, RevealedMessage m) ∧ ¬ RevealedMessage false := by
  exact ⟨⟨true,rfl⟩,fun h => Bool.noConfusion h⟩

end O11

namespace O12

theorem occurrence_profile_without_sign_refutes_miracle_entailment
    {P M : Prop} (profile : P) (notMiracle : ¬ M) :
    ¬ (P → M) := by
  intro entails
  exact notMiracle (entails profile)

theorem independent_sign_bridge_yields_miracle_description
    {P M : Prop} (profile : P) (bridge : P → M) : M :=
  bridge profile

end O12

namespace O13

theorem reports_without_truth_bridge_refute_content_entailment
    {I : Type} (report : I → Prop) (content : Prop)
    (allReports : ∀ i, report i) (notContent : ¬ content) :
    ¬ ((∀ i, report i) → content) := by
  intro entails
  exact notContent (entails allReports)

theorem matching_bridge_yields_content
    {R H : Prop} (reports : R) (bridge : R → H) : H :=
  bridge reports

end O13

end WaslFasl.ObligationsEightToThirteenClosure
