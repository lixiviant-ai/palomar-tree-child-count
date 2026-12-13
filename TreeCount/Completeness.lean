module
public import TreeCount.Relabel
public import TreeCount.RankTable
public import TreeCount.Oracle

@[expose] public section
namespace TreeChildCount
open Structural Build Machine
set_option synthInstance.maxSize 2048

/-- A query consists only of its vertex mask and Boolean adjacency matrix.
The oracle counts leaf-spanning subdivision hierarchies on the surviving rows. -/
noncomputable def ask {α : Type} (T : (α → Bool) × (α → α → Bool)) : ℕ :=
  displayCount (fun x y : {s // T.1 s = true} => T.2 x.val y.val = true)

/-- One fixed verifier on every input and one explicit matrix query per verifier
circuit. The latter uses only record scans, with no auxiliary rankings as input.
Work counts scans, updates and digit steps with materialized intermediate tables.
The promise on the matrix and the bounds on all integers are in reduction_cost. -/
theorem sharpP_complete :
    (∃ program : ∀ V R : Type, Plan V R 32,
      ∀ (V R : Type) [DecidableEq V] [LinearOrder R] [Fintype V] [Fintype R]
        (L : List V) (K : List R) (A O : V → V → Bool)
        (E : V → V → Prop) (r : R → V) (p : R → Bool → V) (root : V),
        BinaryTC E r p root → (∀ x, x ∈ L) → (∀ i, i ∈ K) → L.Nodup → K.Nodup →
        (∀ x y, A x y = true ↔ E x y) → (∀ x y, O x y = true ↔ ordinary E r x y) →
        displayCount E = Nat.card {s : R → Bool // evaluate L K A O r p s (program V R) = true} ∧
        work (program V R) ≤ (Fintype.card V + Fintype.card R + 8)^97) ∧
    ∀ (n : ℕ) (C : Circuit n), 2 ≤ n →
      letI := sourceOrder n
      let m := n*8
      let H := conflict C
      let L := sourceRecords n
      let J := itemList H L
      let U := L.map Sum.inl ++ J.map Sum.inr
      let A := rows L J
      let Q := tables (route H) (listRank J) (listRank U) A
      let D := ask Q
      let Z := digitTrace m (sourceEdges C) D
      D ≤ 2^(m+m^2) ∧
      (∀ z ∈ Z, z.natAbs ≤ 2^(m*(m+1))) ∧
      m + 2*(sourceTable C).length + constructionWork m J.length A + Z.length +
        ((rankSweep J).length + (rankSweep U).length) ≤ 2205*(m+1)^10 + 2*(m+m^2)^2 ∧
      ∃ h : m-n < Z.length, (Z[m-n] % (2 : ℤ)^(m+1)).toNat = acceptingCount C := by
  constructor
  · obtain ⟨q,hq⟩ := boolean_membership
    refine ⟨q,?_⟩
    intro V R _ _ _ _ L K A O E r p root h hl hk l k ha ho
    rw [display_count E r p root h]
    exact hq V R L K A O E r p root h hl hk l k ha ho
  intro n C hn
  let _ := sourceOrder n
  obtain ⟨_,_,_,_,_,E,r,p,o,e,h,_,he,_,_,_,_,hd,_,hz,hw,hans⟩ := reduction_cost C hn
  obtain ⟨eq,hcost⟩ := circuit_ranks C
  dsimp only
  rw [eq]
  unfold ask
  rw [← relabel e E _ he,display_count E r p o h]
  exact ⟨hd,hz,Nat.add_le_add hw hcost,hans⟩

end TreeChildCount
