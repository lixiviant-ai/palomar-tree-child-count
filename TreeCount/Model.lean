module
public import TreeCount.Root
public import TreeCount.Ports
public import TreeCount.Digits

@[expose] public section
namespace TreeChildCount

/-- Graph properties before removing unary subdivisions. A live non-tip has a
fixed ordinary child. Ordinary nodes have at most one parent, and every
reticulation has two distinct parents and one leaf child. -/
def NetworkSpec {V ι : Type*} [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V) : Prop :=
  Set.Finite {x | fullLive opt x} ∧
  (∀ x y, fullArc opt x y → fullLive opt x ∧ fullLive opt y ∧ layer x < layer y) ∧
  (∃ root, fullLive opt root ∧ (∀ x, ¬ fullArc opt x root) ∧
    ∀ y, fullLive opt y → Relation.ReflTransGen (fullArc opt) root y) ∧
  (∀ z x y, fullArc opt x (.inl z) → fullArc opt y (.inl z) → x = y) ∧
  (∀ x, ∃ a b, ∀ y, fullArc opt x y → y = a ∨ y = b) ∧
  (∀ l y, ¬ fullArc opt (.inl (tip l)) y) ∧
  (∀ x, fullLive opt x → (∀ l, x ≠ .inl (tip l)) →
    ∃ y, fullArc opt x (.inl y) ∧ ∀ η b, retainedArc opt η b x (.inl y)) ∧
  Function.Injective (fun p : (V ⊕ ι) × Bool => parentNode opt p.1 p.2) ∧
  (∀ k, parentNode opt k false ≠ parentNode opt k true) ∧
  (∀ k, (∀ t, fullLive opt (.inl (parentNode opt k t))) ∧
    (∀ x, fullArc opt x (.inr k) ↔
      x = .inl (parentNode opt k false) ∨ x = .inl (parentNode opt k true)) ∧
    (∀ y, fullArc opt (.inr k) y ↔ y = .inl (tip (.inr k))) ∧
    fullLive opt (.inl (tip (.inr k))) ∧ (∀ y, ¬ fullArc opt (.inl (tip (.inr k))) y)) ∧
  (∀ v, ∃ j, parentNode opt (.inr j) false = cutNode v (indexOf ι j).val ∧
    parentNode opt (.inr j) true = blockRoot (.inr j))

/-- Number of distinct families of descendant leaf sets after deleting unchosen inputs. -/
noncomputable def treeCount {V ι : Type*} [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)]
    (opt : ι → Bool → Option V) : ℕ :=
  Nat.card (Set.range (fun p : (ι → Bool) × (V → Bool) => retainedClusters opt p.1 p.2))

/-- Every nonempty graph gives a finite rooted acyclic tree-child construction
with unary subdivisions and a private marker on every vertex spine. -/
theorem network_valid {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : NetworkSpec (route G) := by
  exact ⟨finite_network _, arc_order _, rooted _, single_input _, outdegree_two G,
    terminal G, fixed_child _, parent_slots G, parent_pair G, reticulation_profile G, spine_slot G⟩

/-- One count after literal arc deletion gives the total and every size coefficient.
The same answer is bounded by the number of switches in the quadratic construction. -/
theorem recover_from_deletions {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    let D := treeCount (route G)
    let m := Fintype.card V
    D ≤ 2 ^ (m + m ^ 2) ∧
    shift m G.edgeFinset.card D = independentCount G ∧
    ∀ k ≤ m, sizeDigit m G.edgeFinset.card D k = independentSize G k := by
  have h : treeCount (route G) = pathCount (route G) := by
    unfold treeCount pathCount
    simp only [deletion_clusters]
  simp only [h]
  exact ⟨answer_bound G, shift_recovery G, all_sizes G⟩

end TreeChildCount
