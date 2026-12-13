module
public import TreeCount.Cycle

/-! Level-one networks presented by their cut-arc decompositions. -/

@[expose] public section
namespace TreeChildCount.Blocks

/-- Closure of fixed upper trees and two-arm cycles under simultaneous
cut-arc substitution. The parameter counts cycle blocks other than triangles.
The universal property spells out induction on a supplied decomposition. -/
def LevelOne {A S : Type} (F : S → Set (Set A)) (t : ℕ) : Prop :=
  ∀ P : ∀ A S : Type, (S → Set (Set A)) → ℕ → Prop,
    (∀ (X : Type) (D : Set (Set X)), rooted D → P X Unit (fun _ => D) 0) →
    (∀ n : Bool → ℕ, 0 < n false + n true →
      P (CycleLeaf n) Bool (cycle n) (if n false + n true = 1 then 0 else 1)) →
    (∀ (X U : Type) [Fintype X] (Y W : X → Type)
      (H : U → Set (Set X)) (J : ∀ x, W x → Set (Set (Y x))) (a : ℕ) (b : X → ℕ),
      P X U H a → (∀ x, P (Y x) (W x) (J x) (b x)) →
      P (Sigma Y) (U × (∀ x, W x)) (join H J) (a + ∑ x, b x)) →
    P A S F t

/-- Every supplied level-one decomposition with t nontriangular cycles
displays exactly two to the power t distinct cluster families. -/
theorem level_one_count {A S : Type} (F : S → Set (Set A)) (t : ℕ) (h : LevelOne F t) :
    Nat.card (Set.range F) = 2 ^ t := by
  let P : ∀ A S : Type, (S → Set (Set A)) → ℕ → Prop :=
    fun _ _ H a => (∀ u, rooted (H u)) ∧ Nat.card (Set.range H) = 2 ^ a
  refine (h P ?_ ?_ ?_).2
  · intro X D hd
    refine ⟨fun _ => hd,?_⟩
    simp
  · intro n hn
    exact ⟨cycle_rooted n,cycle_count n hn⟩
  · intro X U _ Y W H J a b hu hv
    have hj := fun x => (hv x).1
    refine ⟨fun u => graft_rooted (hu.1 _) (fun x => hj x _),?_⟩
    rw [join_count H J hu.1 hj, hu.2, pow_add, ← Finset.prod_pow_eq_pow_sum]
    exact congrArg (2 ^ a * ·) (Finset.prod_congr rfl (fun x _ => (hv x).2))

end TreeChildCount.Blocks
