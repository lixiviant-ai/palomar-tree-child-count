module

public import TreeCount.Basic

/-!
# Visibility in general tree-child networks

Terminal vertices themselves serve as distinct labels. An ordinary path from
a vertex to a terminal vertex survives every choice of incoming arcs.
-/

@[expose] public section

namespace TreeChildCount.Structural

open Relation

variable {V R : Type*} (E : V → V → Prop) (r : R → V) (p : R → Bool → V) (root : V)

/-- A leaf, identified by its own vertex name. -/
def leaf (x : V) : Prop := ∀ y, ¬ E x y

/-- An ordinary arc enters a vertex other than a reticulation. -/
def ordinary (x y : V) : Prop := E x y ∧ y ∉ Set.range r

/-- A finite rooted binary tree-child network with distinct named reticulations
and ordered parent pairs. A decreasing height witnesses acyclicity. All leaves
carry distinct labels. The root branches, as does each other ordinary nonleaf. -/
def BinaryTC : Prop :=
  Set.Finite (Set.univ : Set V) ∧
  (∃ height : V → ℕ, ∀ x y, E x y → height y < height x) ∧
  Function.Injective r ∧
  (∀ i, p i false ≠ p i true ∧ ∀ x, E x (r i) ↔ x = p i false ∨ x = p i true) ∧
  (∀ x, ¬ E x root) ∧
  (∀ y, y ≠ root → y ∉ Set.range r → ∃! x, E x y) ∧
  (∀ i, ∃! y, E (r i) y) ∧
  ¬ leaf E root ∧
  (∀ x, x ∉ Set.range r → ¬ leaf E x →
    ∃ y z, y ≠ z ∧ ∀ w, E x w ↔ w = y ∨ w = z) ∧
  (∀ x, ¬ leaf E x → ∃ y, ordinary E r x y)

/-- A time assignment strictly increases along ordinary arcs and stays
constant along arcs entering reticulations. -/
def Temporal {T : Type*} [LinearOrder T] (τ : V → T) : Prop :=
  ∀ x y, E x y → (y ∉ Set.range r → τ x < τ y) ∧ (y ∈ Set.range r → τ x = τ y)

/-- Neither parent of a reticulation can reach the other. -/
def Normal : Prop :=
  ∀ i b c, b ≠ c → ¬ ReflTransGen E (p i b) (p i c)

/-- Every ordinary arc and just the chosen input of each reticulation. -/
def switched (σ : R → Bool) (x y : V) : Prop :=
  ordinary E r x y ∨ ∃ i, x = p i (σ i) ∧ y = r i

/-- The set of distinct descendant leaf sets after switching. -/
def family (σ : R → Bool) : Set (Set V) :=
  {C | ∃ x, C = {l | leaf E l ∧ ReflTransGen (switched E r p σ) x l}}

/-- Number of distinct switched cluster families, ignoring multiplicities. -/
noncomputable def count : ℕ := Nat.card (Set.range (family E r p))

variable (h : BinaryTC E r p root) (σ : R → Bool) {x y z : V}

theorem forced (a : ReflTransGen (ordinary E r) x y) :
    ReflTransGen (switched E r p σ) x y := by
  induction a with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih (.inl e)

include h

theorem input (i : R) (b : Bool) : E (p i b) (r i) := by
  apply (h.2.2.2.1 i).2 _ |>.mpr
  cases b
  · exact .inl rfl
  · exact .inr rfl

theorem switched_sub (a : switched E r p σ x y) : E x y := by
  rcases a with ha | ⟨i,rfl,rfl⟩
  · exact ha.1
  · exact input E r p root h i _

theorem path_sub (a : ReflTransGen (switched E r p σ) x y) : ReflTransGen E x y := by
  induction a with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih (switched_sub E r p root h σ e)

theorem no_reverse (a : E x y) : ¬ ReflTransGen E y x := by
  obtain ⟨f,hf⟩ := h.2.1
  intro q
  have aux : ∀ u, ReflTransGen E y u → f u ≤ f y := by
    intro u hu
    induction hu with
    | refl => exact le_rfl
    | tail _ e ih => exact (hf _ _ e).le.trans ih
  exact (hf _ _ a).not_ge (aux x q)

theorem ordinary_unique (a : ordinary E r x z) (b : E y z) : x = y := by
  have ne : z ≠ root := fun he => h.2.2.2.2.1 x (he ▸ a.1)
  exact (h.2.2.2.2.2.1 z ne a.2).unique a.1 b

theorem switched_unique (a : switched E r p σ x z) (b : switched E r p σ y z) : x = y := by
  rcases a with ha | ⟨i,rfl,rfl⟩
  · exact ordinary_unique E r p root h ha (switched_sub E r p root h σ b)
  rcases b with hb | ⟨j,rfl,he⟩
  · exact (hb.2 ⟨i,rfl⟩).elim
  obtain rfl := h.2.2.1 he
  rfl

theorem comparable (a : ReflTransGen (switched E r p σ) x z)
    (b : ReflTransGen (switched E r p σ) y z) :
    ReflTransGen (switched E r p σ) x y ∨ ReflTransGen (switched E r p σ) y x := by
  induction a with
  | refl => exact .inr b
  | tail q e ih =>
    rcases b.cases_tail with rfl | ⟨u,hu,eu⟩
    · exact .inl (.tail q e)
    obtain rfl := switched_unique E r p root h σ e eu
    exact ih hu

theorem switched_root (u : V) : ReflTransGen (switched E r p σ) root u := by
  classical
  let S := {x | ¬ ReflTransGen (switched E r p σ) root x}
  have hs : S.Finite := h.1.subset (Set.subset_univ _)
  obtain ⟨f,hf⟩ := h.2.1
  by_contra hn
  obtain ⟨x,hx,hm⟩ := Finset.exists_max_image hs.toFinset f ⟨u,hs.mem_toFinset.mpr hn⟩
  have hn' : ¬ ReflTransGen (switched E r p σ) root x := hs.mem_toFinset.mp hx
  have parent : ∃ y, switched E r p σ y x := by
    by_cases hr : x ∈ Set.range r
    · obtain ⟨i,rfl⟩ := hr
      exact ⟨_,.inr ⟨i,rfl,rfl⟩⟩
    have ne : x ≠ root := by rintro rfl; exact hn' .refl
    obtain ⟨y,hy,_⟩ := h.2.2.2.2.2.1 x ne hr
    exact ⟨y,.inl ⟨hy,hr⟩⟩
  obtain ⟨y,hy⟩ := parent
  have mem : y ∈ S := fun q => hn' (.tail q hy)
  exact (hm y (hs.mem_toFinset.mpr mem)).not_gt (hf _ _ (switched_sub E r p root h σ hy))

theorem anchor (u : V) : ∃ l, leaf E l ∧ ReflTransGen (ordinary E r) u l := by
  classical
  let S := {x | ReflTransGen (ordinary E r) u x}
  have hs : S.Finite := h.1.subset (Set.subset_univ _)
  obtain ⟨f,hf⟩ := h.2.1
  obtain ⟨x,hx,hm⟩ := Finset.exists_min_image hs.toFinset f ⟨u,hs.mem_toFinset.mpr .refl⟩
  have q : ReflTransGen (ordinary E r) u x := hs.mem_toFinset.mp hx
  refine ⟨x,?_,q⟩
  by_contra hn
  obtain ⟨y,hy⟩ := h.2.2.2.2.2.2.2.2.2 x hn
  exact (hm y (hs.mem_toFinset.mpr (q.tail hy))).not_gt (hf _ _ hy.1)

end TreeChildCount.Structural
