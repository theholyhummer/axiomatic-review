import Std

set_option warningAsError true

namespace WaslFasl.PreliminariesTwoAudit

-- قبلي 2 ت ن 0B4C26E2، المبرهنة 4 07933935، والمبرهنة 7 #02599.
-- `attributed` tracks the justificatory source in the stated direction.
-- It is stronger than a claim that the result has a right by some route.
theorem absent_source_precludes_attribution {sourceRight attributed : Prop}
    (requiresSource : attributed → sourceRight) (absent : ¬ sourceRight) : ¬ attributed :=
  fun transferred => absent (requiresSource transferred)

-- المبرهنة 3 #02539. The complementary meanings of N and A ensure that
-- there is no judgmental gap of the form ¬N ∧ ¬¬N. They do not supply a choice.
theorem no_gap_between_complementary_statuses (transferred : Prop) :
    ¬ (¬ transferred ∧ ¬ ¬ transferred) :=
  fun absent => absent.2 absent.1

theorem complementary_statuses_have_double_negated_disjunction (transferred : Prop) :
    ¬ ¬ (transferred ∨ ¬ transferred) := by
  intro noStatus
  have notTransferred : ¬ transferred := fun transferredRight => noStatus (Or.inl transferredRight)
  exact noStatus (Or.inr notTransferred)

-- المبرهنة 5 14CA81E0 and المبرهنة 6 15894243. These two constraints
-- formalize `إذا ثبت حق المقدمة انتقل إلى النتيجة` and local source dependence.
def ConditionalTransfers {Node : Type} (link : Node → Node → Prop)
    (right : Node → Prop) : Prop :=
  ∀ source target, link source target → (right source ↔ right target)

theorem pure_links_do_not_entail_any_right {Node : Type} (link : Node → Node → Prop)
    (target : Node) :
    ¬ (∀ right, ConditionalTransfers link right → right target) := by
  intro impliesRight
  have emptyAdmissible : ConditionalTransfers link (fun _ => False) :=
    fun _ _ _ => Iff.rfl
  exact impliesRight (fun _ => False) emptyAdmissible

-- الاعتراض أو #02745 envisages genuinely joint dependence, which becomes
-- conditional on every source of each rule, including at least one source.
def ConditionalMultipleSources {Node Rule : Type} (source : Rule → Node → Prop)
    (target : Rule → Node) (right : Node → Prop) : Prop :=
  ∀ rule, (∀ previous, source rule previous → right previous) ↔ right (target rule)

theorem joint_links_do_not_entail_any_right {Node Rule : Type} (source : Rule → Node → Prop)
    (target : Rule → Node) (hasSource : ∀ rule, ∃ previous, source rule previous) (node : Node) :
    ¬ (∀ right, ConditionalMultipleSources source target right → right node) := by
  intro impliesRight
  apply impliesRight (fun _ => False)
  intro rule
  constructor
  · intro allSources
    obtain ⟨previous, isSource⟩ := hasSource rule
    exact allSources previous isSource
  · intro impossible
    exact False.elim impossible

-- مبرهنة 8 7CA6D1D7 requires a stronger bridge than mere local dependence.
-- The conclusion below records the impossibility of entailing the intended
-- basis claim from the explicit conditional transfers and an actual right.
def earlierTransfer (source target : Nat) : Prop := source = target + 1

def NonTransferredRight {Node : Type} (link : Node → Node → Prop) (right : Node → Prop)
    (target : Node) : Prop := right target ∧ (∀ previous, ¬ link previous target)

theorem local_transfer_does_not_force_a_basis :
    ¬ (∀ right, ConditionalTransfers earlierTransfer right → right 0 →
      ∃ node, NonTransferredRight earlierTransfer right node) := by
  intro genesis
  have allAdmissible : ConditionalTransfers earlierTransfer (fun _ => True) :=
    fun _ _ _ => Iff.rfl
  obtain ⟨node, _, noTransfer⟩ := genesis (fun _ => True) allAdmissible True.intro
  exact noTransfer (node + 1) rfl

-- d00433–d00437 affirm a direct witness whose warrant has no transfer source
-- in the stated proof. d02631 and d02745 allow a result with several sources.
-- `PresentedWarrant` is the scope where full justification is supplied by an
-- inductive proof object, rather than inferred from the fact of use in a proof.
inductive PresentedWarrant {Node : Type} (right : Node → Prop) (link : Node → Node → Prop) :
    Node → Prop where
  | witnessed {node} : right node → (∀ previous, ¬ link previous node) →
      PresentedWarrant right link node
  | transmitted {node} (sources : List Node) :
      (∃ source, source ∈ sources) →
      (∀ source, source ∈ sources → link source node) →
      (∀ source, source ∈ sources → PresentedWarrant right link source) →
      PresentedWarrant right link node

inductive Reaches {Node : Type} (link : Node → Node → Prop) : Node → Node → Prop where
  | same {node} : Reaches link node node
  | along {root middle node} : Reaches link root middle → link middle node → Reaches link root node

theorem presented_warrant_has_reaching_basis {Node : Type} {right : Node → Prop}
    {link : Node → Node → Prop} {node : Node} (warrant : PresentedWarrant right link node) :
    ∃ root, NonTransferredRight link right root ∧ Reaches link root node := by
  induction warrant with
  | witnessed actual noSource => exact ⟨_, ⟨actual, noSource⟩, .same⟩
  | transmitted _ nonempty localLink _ previous =>
    obtain ⟨source, member⟩ := nonempty
    obtain ⟨root, independent, path⟩ := previous source member
    exact ⟨root, independent, .along path (localLink source member)⟩

-- The complete explicit source lists supply the division by their two list
-- constructors. Natural-number ranks encode the antecedent order of this
-- completed presentation, rather than a general postulate on right-sourcing.
theorem finite_ranked_sources_have_reaching_basis {Node : Type} (right : Node → Prop)
    (sources : Node → List Node) (rank : Node → Nat)
    (earlier : ∀ source target, source ∈ sources target → rank source < rank target)
    (actualSource : ∀ source target, source ∈ sources target → right target → right source)
    {node : Node} (actual : right node) :
    ∃ root, right root ∧ sources root = [] ∧ Reaches (fun s t => s ∈ sources t) root node := by
  suffices result : ∀ n target, rank target = n → right target →
      ∃ root, right root ∧ sources root = [] ∧ Reaches (fun s t => s ∈ sources t) root target by
    exact result (rank node) node rfl actual
  intro n
  induction n using Nat.strongRecOn with
  | ind n previous =>
    intro target rankEq targetRight
    cases sourceList : sources target with
    | nil => exact ⟨target, targetRight, sourceList, .same⟩
    | cons source others =>
      have member : source ∈ sources target := by
        rw [sourceList]
        exact List.mem_cons_self
      have sourceEarlier : rank source < n := rankEq ▸ earlier source target member
      obtain ⟨root, rootRight, noSources, path⟩ :=
        previous (rank source) sourceEarlier source rfl (actualSource source target member targetRight)
      exact ⟨root, rootRight, noSources, .along path member⟩

-- Definitions ح and ض #02444 #02476. This proof models the comparative as a
-- strict relation, whose reversal explicitly contains the negation at issue.
-- It does not assert that an arbitrary normative relation is comparative.
def StrictlyPrefers {Choice : Type} (allowsAtLeast : Choice → Choice → Prop)
    (first second : Choice) : Prop := allowsAtLeast first second ∧ ¬ allowsAtLeast second first

theorem one_direction_of_strict_comparison {Choice : Type} (allowsAtLeast : Choice → Choice → Prop)
    (first second : Choice) :
    ¬ (StrictlyPrefers allowsAtLeast first second ∧ StrictlyPrefers allowsAtLeast second first) :=
  fun opposed => opposed.1.2 opposed.2.1

def normalRank (_ : Nat) (first second : Bool) : Prop := first = true ∨ second = false

def actualRight (node : Nat) : Prop := StrictlyPrefers (normalRank node) true false

theorem actual_right_each_rank (node : Nat) : actualRight node := by
  refine ⟨Or.inl rfl, ?_⟩
  intro reverse
  cases reverse with
  | inl falseIsTrue => exact nomatch falseIsTrue
  | inr trueIsFalse => exact nomatch trueIsFalse

-- The same network realizes the strictly ranked branch of every actual right,
-- meets local sourcing and propagation, and still does not entail a particular
-- right from its rules alone. Thus both the local premises and the weaker claim
-- of no proof from pure transfer are jointly satisfiable with no basis.
theorem matching_lower_material_without_basis :
    actualRight 0 ∧
      (∀ node, ¬ StrictlyPrefers (normalRank node) false true) ∧
      (∀ source target, earlierTransfer source target → target < source) ∧
      (∀ target, actualRight target →
        (∃ source, earlierTransfer source target ∧ actualRight source) ∨
        NonTransferredRight earlierTransfer actualRight target) ∧
      ConditionalTransfers earlierTransfer actualRight ∧
      (¬ (∀ rights, ConditionalTransfers earlierTransfer rights → rights 0)) ∧
      ¬ ∃ root, NonTransferredRight earlierTransfer actualRight root := by
  refine ⟨actual_right_each_rank 0, ?_, ?_, ?_, ?_, pure_links_do_not_entail_any_right earlierTransfer 0, ?_⟩
  · intro node reverse
    exact one_direction_of_strict_comparison (normalRank node) true false ⟨actual_right_each_rank node, reverse⟩
  · intro source target link
    change source = target + 1 at link
    rw [link]
    exact Nat.lt_succ_self target
  · intro target _
    exact Or.inl ⟨target + 1, rfl, actual_right_each_rank (target + 1)⟩
  · intro source target _
    exact ⟨fun _ => actual_right_each_rank target, fun _ => actual_right_each_rank source⟩
  · rintro ⟨root, _, notTransferred⟩
    exact notTransferred (root + 1) rfl

#print axioms absent_source_precludes_attribution
#print axioms no_gap_between_complementary_statuses
#print axioms complementary_statuses_have_double_negated_disjunction
#print axioms pure_links_do_not_entail_any_right
#print axioms joint_links_do_not_entail_any_right
#print axioms local_transfer_does_not_force_a_basis
#print axioms presented_warrant_has_reaching_basis
#print axioms finite_ranked_sources_have_reaching_basis
#print axioms one_direction_of_strict_comparison
#print axioms matching_lower_material_without_basis

end WaslFasl.PreliminariesTwoAudit
