module
public import TreeCount.WidthModel
public import TreeCount.BinaryCount

@[expose] public section
open Finset
namespace TreeChildCount.Width

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ} {B F : Finset V}

/-- Size of the supplied decomposition, counting every occurrence of a node. -/
def nodes : {B F : Finset V} → Nice G k B F → ℕ
  | _, _, .leaf => 1
  | _, _, .introduce _ t _ _ _ _ => nodes t + 1
  | _, _, .forget _ t _ _ => nodes t + 1
  | _, _, .join a b _ _ => nodes a + nodes b + 1

private theorem size_le (t : Nice G k B F) : B.card ≤ k+1 := by
  induction t with
  | leaf => simp
  | introduce _ _ _ _ _ h _ => exact h
  | forget v _ _ _ ih => exact (card_le_card (subset_insert v _)).trans ih
  | join _ _ _ _ ih _ => exact ih

variable [DecidableRel G.Adj]

/-- Each node stores exactly one row per subset of the current bag. -/
theorem state_bound (w : V → ℚ) (t : Nice G k B F) :
    (table w t).card = 2 ^ B.card ∧ (table w t).card ≤ 2 ^ (k+1) := by
  have h : (table w t).card = 2 ^ B.card := by
    cases t <;> simp only [table,store,card_map,card_powerset]
  exact ⟨h,h.trans_le (Nat.pow_le_pow_right (by decide) (size_le t))⟩

/-- Per-row budget with linear scans. Charge one unit per adjacency or
vertex comparison, arithmetic operation or copy. Reserve a quadratic
bag scan for local work and one for each candidate lookup key. -/
def rowWork (k scans : ℕ) := 8 * (k+2)^2 * (1+scans)

/-- Bottom-up operation budget. An introduction reads one child table,
a forget reads it twice, and a join reads both child tables. The final
root row is charged separately. -/
def work (w : V → ℚ) : {B F : Finset V} → Nice G k B F → ℕ
  | _, _, .leaf => rowWork k 0
  | _, _, .introduce (B := B) v t _ _ _ _ =>
    work w t + (insert v B : Finset V).powerset.card * rowWork k (table w t).card
  | B, _, .forget _ t _ _ =>
    work w t + B.powerset.card * rowWork k (2 * (table w t).card)
  | B, _, .join a b _ _ =>
    work w a + work w b +
      B.powerset.card * rowWork k ((table w a).card + (table w b).card)

/-- Uniform per-bag bound including two full child-table scans per row. -/
def bagBudget (k : ℕ) := 2 ^ (k+1) * rowWork k (2 * 2 ^ (k+1))

omit [DecidableRel G.Adj] in
private lemma local_le (t : Nice G k B F) (s : ℕ) (hs : s ≤ 2 * 2 ^ (k+1)) :
    B.powerset.card * rowWork k s ≤ bagBudget k := by
  rw [card_powerset]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (size_le t))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hs _))

/-- Linear in decomposition size, with an exponential factor in the
supplied width. The bound uses unit-cost rational arithmetic. -/
theorem work_bound (w : V → ℚ) (t : Nice G k B F) :
    work w t ≤ nodes t * bagBudget k := by
  induction t with
  | leaf =>
    rw [work,nodes,one_mul]
    simpa using local_le (Nice.leaf (G := G) (k := k)) 0 (Nat.zero_le _)
  | introduce v t hb hf sep size ih =>
    rw [work,nodes,add_mul,one_mul]
    exact Nat.add_le_add ih (local_le (.introduce v t hb hf sep size) _
      (by have := (state_bound w t).2; omega))
  | forget v t hb hf ih =>
    rw [work,nodes,add_mul,one_mul]
    exact Nat.add_le_add ih (local_le (.forget v t hb hf) _
      (Nat.mul_le_mul_left 2 (state_bound w t).2))
  | join a b hd sep ha hb =>
    rw [work,nodes,add_mul,one_mul,add_mul]
    exact Nat.add_le_add (Nat.add_le_add ha hb) (local_le (.join a b hd sep) _
      (by rw [two_mul]; exact Nat.add_le_add (state_bound w a).2 (state_bound w b).2))

variable [Fintype V]

/-- The unique root row equals the full weighted independence sum. -/
theorem weighted_sum (w : V → ℚ) (t : Nice G k ∅ univ) :
    fetch (table w t) ∅ =
      ∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)), ∏ v ∈ I, w v := by
  rw [table_correct w t _ (by simp),row,powerset_univ,sum_filter]
  simp

/-- Evaluate the displayed-tree count using a supplied decomposition of the
interaction graph. Marker choices must be distinct, and independent sets
of the graph must be exactly the subsets avoiding simultaneous destinations.
Weights are signed rationals computed from destination degrees. -/
theorem count_with_decomposition {ι : Type*} [Fintype ι] [DecidableEq ι] [Indexed ι] [Indexed (V ⊕ ι)]
    (opt : ι → Bool → Option V) (t : Nice G k ∅ univ)
    (hd : ∀ j, opt j false ≠ opt j true)
    (hi : ∀ I, Indep opt I ↔ G.IsIndepSet (I : Set V)) :
    (binaryCount opt : ℚ) = 2 ^ (Fintype.card V + Fintype.card ι) *
      fetch (table (fun v => -(1/2 : ℚ) ^ (deg opt v + 1)) t) ∅ := by
  have he : treeCount opt = displayed opt := by
    unfold treeCount displayed
    simp only [deletion_clusters,reach_clusters]
  rw [binary_count,he,displayed_eq _ hd,weighted_sum]
  push_cast
  rw [count_eq_weighted_indep]
  have hf : univ.filter (Indep opt) =
      univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)) := by
    ext I
    simp [hi]
  rw [hf]

/-- In the one-query construction all activities equal `-1/2^(m+1)`. -/
theorem query_with_decomposition {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (t : Nice G k ∅ univ) :
    (binaryCount (route G) : ℚ) = 2 ^ (Fintype.card V + Fintype.card (Item G)) *
      fetch (table (fun _ => -(1/2 : ℚ) ^ (Fintype.card V + 1)) t) ∅ := by
  simpa only [route_deg] using
    count_with_decomposition (route G) t (route_distinct G) (route_indep G)

end TreeChildCount.Width
