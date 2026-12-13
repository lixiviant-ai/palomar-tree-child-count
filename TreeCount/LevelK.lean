module
public import TreeCount.Graft

/-! Product formula and switching budget for supplied cut-arc decompositions. -/

@[expose] public section
namespace TreeChildCount.Blocks

open Structural Relation

variable {V R : Type*} (E : V → V → Prop) (r : R → V) (p : R → Bool → V)

/-- The switched cluster family on the actual terminal-vertex subtype
rather than the ambient set of all vertices. -/
def block (σ : R → Bool) : Set (Set {l // leaf E l}) :=
  (fun C => (Subtype.val : {l // leaf E l} → V) ⁻¹' C) '' family E r p σ

private theorem recover (σ : R → Bool) :
    (fun C => Subtype.val '' C) '' block E r p σ = family E r p σ := by
  have back (C : Set V) (hc : C ∈ family E r p σ) :
      (Subtype.val : {l // leaf E l} → V) '' (Subtype.val ⁻¹' C) = C := by
    obtain ⟨x,rfl⟩ := hc
    ext l
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact hu
    · intro hl
      exact ⟨⟨l,hl.1⟩,hl,rfl⟩
  ext C
  constructor
  · rintro ⟨_,⟨D,hd,rfl⟩,rfl⟩
    dsimp only
    rw [back D hd]
    exact hd
  · intro hc
    exact ⟨_,⟨C,hc,rfl⟩,back C hc⟩

/-- Passing to the actual leaf subtype preserves the number of families. -/
theorem block_count : Nat.card (Set.range (block E r p)) = count E r p := by
  let f : Set.range (block E r p) → Set.range (family E r p) :=
    fun C => ⟨(fun D => Subtype.val '' D) '' C.val, by
      obtain ⟨σ,hs⟩ := C.property
      rw [← hs,recover]
      exact ⟨σ,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨_,⟨σ,rfl⟩⟩ ⟨_,⟨τ,rfl⟩⟩ he
      have eq : family E r p σ = family E r p τ := by
        rw [← recover E r p σ, ← recover E r p τ]
        exact congrArg Subtype.val he
      apply Subtype.ext
      simp only [block,eq]
    · rintro ⟨_,⟨σ,rfl⟩⟩
      exact ⟨⟨_,σ,rfl⟩,Subtype.ext (recover E r p σ)⟩
  exact Nat.card_congr (Equiv.ofBijective f hf)

/-- A switched binary tree-child network has all singleton clusters,
the full cluster and no empty clusters. -/
theorem block_rooted (root : V) (h : BinaryTC E r p root) (σ : R → Bool) :
    rooted (block E r p σ) := by
  refine ⟨⟨_,⟨root,rfl⟩,?_⟩,?_,?_⟩
  · apply Set.eq_univ_of_forall
    intro l
    exact ⟨l.property,switched_root E r p root h σ l.val⟩
  · intro l
    refine ⟨_,⟨l.val,rfl⟩,?_⟩
    ext u
    constructor
    · rintro ⟨_,hu⟩
      rcases hu.cases_head with he | ⟨_,e,_⟩
      · exact Subtype.ext he.symm
      · exact (l.property _ (switched_sub E r p root h σ e)).elim
    · rintro rfl
      exact ⟨u.property,.refl⟩
  · rintro C ⟨_,⟨x,rfl⟩,rfl⟩
    obtain ⟨l,hl,q⟩ := anchor E r p root h x
    exact ⟨⟨l,hl⟩,hl,forced E r p σ q⟩

/-- A supplied decomposition into finite binary tree-child blocks, each
with at most k reticulations. Its three annotations are the number of blocks,
the total number of local switchings enumerated, and the product of the
local displayed-family counts. Joining decompositions multiplies the last
annotation and adds the first two. -/
def LevelK {A S : Type} (k : ℕ) (F : S → Set (Set A)) (m w d : ℕ) : Prop :=
  ∀ P : ∀ A S : Type, (S → Set (Set A)) → ℕ → ℕ → ℕ → Prop,
    (∀ (X : Type) (D : Set (Set X)), rooted D → P X Unit (fun _ => D) 0 0 1) →
    (∀ (X I : Type) [Fintype I] (e : X → X → Prop) (f : I → X) (g : I → Bool → X) (o : X),
      BinaryTC e f g o → Fintype.card I ≤ k →
      P {l // leaf e l} (I → Bool) (block e f g) 1
        (Nat.card (I → Bool)) (count e f g)) →
    (∀ (X U : Type) [Fintype X] (Y W : X → Type)
      (H : U → Set (Set X)) (J : ∀ x, W x → Set (Set (Y x)))
      (a b c : ℕ) (i j l : X → ℕ),
      P X U H a b c → (∀ x, P (Y x) (W x) (J x) (i x) (j x) (l x)) →
      P (Sigma Y) (U × (∀ x, W x)) (join H J)
        (a + ∑ x, i x) (b + ∑ x, j x) (c * ∏ x, l x)) →
    P A S F m w d

/-- For a given decomposition the observable count is the product of the
local counts. Enumerating each block separately examines at most m times
two to the k switchings. This bounds enumeration, not per-switching work. -/
theorem level_product {A S : Type} (k : ℕ) (F : S → Set (Set A)) (m w d : ℕ)
    (h : LevelK k F m w d) : Nat.card (Set.range F) = d ∧ w ≤ m * 2 ^ k := by
  let P : ∀ A S : Type, (S → Set (Set A)) → ℕ → ℕ → ℕ → Prop :=
    fun _ _ H a b c => (∀ u, rooted (H u)) ∧ Nat.card (Set.range H) = c ∧ b ≤ a * 2 ^ k
  refine (h P ?_ ?_ ?_).2
  · intro X D hd
    exact ⟨fun _ => hd,by simp,by simp⟩
  · intro X I _ e f g o hv hk
    refine ⟨block_rooted e f g o hv,block_count e f g,?_⟩
    rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_bool,one_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hk
  · intro X U _ Y W H J a b c i j l hu hv
    have hj := fun x => (hv x).1
    refine ⟨fun u => graft_rooted (hu.1 _) (fun x => hj x _),?_,?_⟩
    · rw [join_count H J hu.1 hj, hu.2.1]
      exact congrArg (c * ·) (Finset.prod_congr rfl (fun x _ => (hv x).2.1))
    · rw [add_mul,Finset.sum_mul]
      exact Nat.add_le_add hu.2.2 (Finset.sum_le_sum (fun x _ => (hv x).2.2))

end TreeChildCount.Blocks
