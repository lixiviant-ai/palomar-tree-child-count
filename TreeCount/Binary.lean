module
public import TreeCount.Suppression

@[expose] public section
namespace TreeChildCount
open Relation

variable {V ι : Type*} [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)

/-- Keep tips, branching nodes and all reticulations before switching. -/
def binaryKept (x : Extended V ι) : Prop :=
  kept (fullArc opt) x ∨ ∃ k, x = .inr k

/-- Vertices of the network after suppressing the unary subdivisions. -/
def binaryLive (x : Extended V ι) : Prop := fullLive opt x ∧ binaryKept opt x

/-- Arcs of the binary network, joining consecutive vertices that survive
suppression before switching. -/
def binaryArc : Extended V ι → Extended V ι → Prop :=
  compressed (fullArc opt) (binaryKept opt)

/-- Switch the binary network by keeping the chosen input of each reticulation.
Arcs into ordinary vertices are unchanged. -/
def binaryChoice (η : ι → Bool) (b : V → Bool) (x y : Extended V ι) : Prop :=
  binaryArc opt x y ∧ ∀ k, y = .inr k → x = .inl (parentNode opt k (Sum.elim b η k))

/-- Descendant leaf sets in a switching of the binary network. -/
def binaryClusters (η : ι → Bool) (b : V → Bool) : Set (Set (Label V ι)) :=
  {C | ∃ x, binaryLive opt x ∧
    C = {l | ReflTransGen (binaryChoice opt η b) x (.inl (tip l))}}

/-- Number of distinct cluster families displayed by the binary network. -/
noncomputable def binaryCount : ℕ :=
  Nat.card (Set.range (fun p : (ι → Bool) × (V → Bool) => binaryClusters opt p.1 p.2))

end TreeChildCount
