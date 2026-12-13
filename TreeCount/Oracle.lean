module
public import TreeCount.Hardness
public import TreeCount.SourceCost
public import TreeCount.Complexity

@[expose] public section
namespace TreeChildCount
open Structural

/-- Only correct answers on the restricted problem are required. -/
def RestrictedOracle
    (D : ∀ V R : Type, (V → V → Prop) → (R → V) → (R → Bool → V) → ℕ) : Prop :=
  ∀ V R E r p root, BinaryTC E r p root →
    (∀ i y, E (r i) y → leaf E y) →
    (∀ x y z, ¬ ((E x y ∨ E y x) ∧ (E y z ∨ E z y) ∧ (E z x ∨ E x z))) →
    D V R E r p = count E r p

/-- Reduction for an arbitrary family of verifier circuits. The same query
works for every oracle correct on the promised inputs. The size parameter
is an upper bound on the generated wire count as a function of input length.
The construction works pointwise, even without a uniformity hypothesis. -/
theorem verifier_reduction {X : Type} (length : X → ℕ) (f wires : X → ℕ)
    (C : ∀ x, Circuit (wires x)) (a k : ℕ)
    (lower : ∀ x, 2 ≤ wires x) (upper : ∀ x, wires x ≤ a * (length x + 1)^k)
    (spec : ∀ x, acceptingCount (C x) = f x) (x : X) :
    let n := wires x
    letI := sourceOrder n
    let G := conflict (C x)
    let W := {z // binaryLive (route G) z}
    let R := SourceVertex n ⊕ Item G
    let b := a * (length x + 1)^k * 8
    ∃ (E : W → W → Prop) (r : R → W) (p : R → Bool → W) (root : W),
      BinaryTC E r p root ∧
      (∀ i j, E i j ↔ binaryArc (route G) i.val j.val) ∧
      (∀ i y, E (r i) y → leaf E y) ∧
      (∀ i j l, ¬ ((E i j ∨ E j i) ∧ (E j l ∨ E l j) ∧ (E l i ∨ E i l))) ∧
      Nat.card W ≤ 7 * (b+b^2) ∧ Fintype.card R ≤ b+b^2 ∧
      ∀ D, RestrictedOracle D →
        D W R E r p ≤ 2^(b+b^2) ∧
        sizeDigit (n*8) (sourceEdges (C x)) (D W R E r p) n = f x := by
  let _ := sourceOrder (wires x)
  obtain ⟨E,r,p,o,h,g,l,t,v,q,y,_,z⟩ := circuit_hardness (C x) (lower x)
  have h₁ := Nat.mul_le_mul_right 8 (upper x)
  have h₂ := Nat.add_le_add h₁ (Nat.pow_le_pow_left h₁ 2)
  refine ⟨E,r,p,o,h,g,l,t,v.trans (Nat.mul_le_mul_left 7 h₂),q.trans h₂,?_⟩
  intro D hd
  rw [hd _ _ _ _ _ o h l t,source_edges]
  exact ⟨y.trans (Nat.pow_le_pow_right (by decide) h₂),z.trans (spec x)⟩

namespace Machine

/-- A uniform, instance-independent program. Its Boolean evaluator scans the
supplied enumerations and computes the two kinds of reachability by matrix updates. -/
theorem boolean_membership :
    ∃ program : ∀ V R : Type, Plan V R 32,
    ∀ (V R : Type) [DecidableEq V] [LinearOrder R] [Fintype V] [Fintype R]
      (L : List V) (K : List R) (A O : V → V → Bool)
      (E : V → V → Prop) (r : R → V) (p : R → Bool → V) (root : V),
      BinaryTC E r p root → (∀ x, x ∈ L) → (∀ i, i ∈ K) → L.Nodup → K.Nodup →
      (∀ x y, A x y = true ↔ E x y) → (∀ x y, O x y = true ↔ ordinary E r x y) →
      count E r p = Nat.card {s : R → Bool // evaluate L K A O r p s (program V R) = true} ∧
        work (program V R) ≤ (Fintype.card V + Fintype.card R + 8)^97 := by
  refine ⟨verifier,?_⟩
  intro V R _ _ _ _ L K A O E r p root h hl hk _ _ ha ho
  simp_rw [fun s => evaluate_spec L K A O r p s E hl hk ha ho (verifier V R)]
  exact membership E r p root h

end Machine
end TreeChildCount
