module

public import TreeCount.SourceProof
public import TreeCount.Bridge
public import TreeCount.BinarySize
public import TreeCount.DigitCost

@[expose] public section

namespace TreeChildCount

/-- **One query for circuit counting.** For each topologically numbered
Boolean circuit with `n ≥ 2` wires, take the conflict graph on `m = 8n`
records. Its explicit binary arc relation gives a rooted tree-child
network with leaf children at all reticulations and no undirected triangle.
The network has at most `7(m+m²)` vertices and `m+m²` reticulations.
The digit for size `n` from its single distinct-tree count is the exact
number of accepting inputs. The bounds include the answer and every
intermediate signed integer of the digit scan. -/
theorem circuit_hardness {n : ℕ} (C : Circuit n) (hn : 2 ≤ n) :
    letI := sourceOrder n
    let G := conflict C
    let m := n * 8
    let W := {x // binaryLive (route G) x}
    let R := SourceVertex n ⊕ Item G
    ∃ (E : W → W → Prop) (r : R → W) (p : R → Bool → W) (root : W),
      Structural.BinaryTC E r p root ∧
      (∀ x y, E x y ↔ binaryArc (route G) x.val y.val) ∧
      (∀ i y, E (r i) y → Structural.leaf E y) ∧
      (∀ x y z, ¬ ((E x y ∨ E y x) ∧ (E y z ∨ E z y) ∧ (E z x ∨ E x z))) ∧
      Nat.card W ≤ 7 * (m + m^2) ∧ Fintype.card R ≤ m + m^2 ∧
      Structural.count E r p ≤ 2 ^ (m + m^2) ∧
      (∀ z ∈ digitTrace m G.edgeFinset.card (Structural.count E r p),
        z.natAbs ≤ 2 ^ (m * (m+1))) ∧
      sizeDigit m G.edgeFinset.card (Structural.count E r p) n = acceptingCount C := by
  let _ := sourceOrder n
  let G := conflict C
  let _ : Nonempty (SourceVertex n) := ⟨C.output,false,false,false⟩
  obtain ⟨E,r,p,root,hb,hc,hl,ht,ha⟩ := bridge G
  refine ⟨E,r,p,root,hb,ha,hl,ht,?_,?_,?_,?_,?_⟩
  · have h := query_size G
    rw [source_card] at h
    exact h
  · have h := item_card_le G
    rw [source_card] at h
    rw [Fintype.card_sum, source_card]
    exact Nat.add_le_add_left h _
  · have h := (recover_from_deletions G).1
    rw [source_card] at h
    rw [hc, binary_count]
    exact h
  · have h := digit_magnitude G
    rw [source_card] at h
    have he : treeCount (route G) = pathCount (route G) := by
      unfold treeCount pathCount
      simp only [deletion_clusters]
    rw [hc, binary_count, he]
    exact h
  · have h := (recover_from_deletions G).2.2
    rw [source_card] at h
    rw [hc, binary_count]
    exact (h n (by omega)).trans (source_reduction C hn)

end TreeChildCount
