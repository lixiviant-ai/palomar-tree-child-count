module
public import TreeCount.Binary

@[expose] public section
namespace TreeChildCount
open Relation
variable {V ι : Type*} [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)

/-- A finite rooted acyclic binary tree-child network on the live vertex set.
Ordinary vertices have at most one parent. Every live ordinary vertex other
than a tip branches twice. Reticulations have two distinct parents and
one tip child. An ordinary child exists at every internal node. -/
def BinarySpec : Prop :=
  Set.Finite {x | binaryLive opt x} ∧
  (∀ x y, binaryArc opt x y → binaryLive opt x ∧ binaryLive opt y ∧ layer x < layer y) ∧
  (∃ root, binaryLive opt root ∧ (∀ x, ¬ binaryArc opt x root) ∧
    (∀ y, binaryLive opt y → ReflTransGen (binaryArc opt) root y) ∧
    (∀ l, root ≠ .inl (tip l)) ∧ (∀ k, root ≠ .inr k)) ∧
  (∀ z x y, binaryArc opt x (.inl z) → binaryArc opt y (.inl z) → x = y) ∧
  (∀ l y, ¬ binaryArc opt (.inl (tip l)) y) ∧
  (∀ x, binaryLive opt x → (∀ l, x ≠ .inl (tip l)) →
    ∃ y, binaryArc opt x (.inl y)) ∧
  (∀ x : Node V ι, binaryLive opt (.inl x) → (∀ l, x ≠ tip l) →
    ∃ y z, y ≠ z ∧ ∀ w, binaryArc opt (.inl x) w ↔ w = y ∨ w = z) ∧
  (∀ k, binaryLive opt (.inr k) ∧
    parentNode opt k false ≠ parentNode opt k true ∧
    (∀ x, binaryArc opt x (.inr k) ↔
      x = .inl (parentNode opt k false) ∨ x = .inl (parentNode opt k true)) ∧
    (∀ y, binaryArc opt (.inr k) y ↔ y = .inl (tip (.inr k))))

end TreeChildCount
