module
public import TreeCount.Recovery
public import TreeCount.Reach

@[expose] public section
namespace TreeChildCount

/-- Cardinality of the image of switchings under directed descendant sets. -/
noncomputable def pathCount {V ι : Type*} [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)]
    (opt : ι → Bool → Option V) : ℕ :=
  Nat.card (Set.range (fun p : (ι → Bool) × (V → Bool) => pathClusters opt p.1 p.2))

/-- Recovery from the distinct directed-path cluster families of the padded graph. -/
theorem path_recovery {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    decode (Fintype.card V) (Fintype.card (Item G)) (pathCount (route G)) =
      independentCount G := by
  unfold pathCount
  simp only [reach_clusters]
  exact one_query G

end TreeChildCount
