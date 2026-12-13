module
public import TreeCount.Structural

@[expose] public section
namespace TreeChildCount.Structural
open Relation
variable {V R : Type*} (E : V → V → Prop)

/-- A rooted subdivision with exactly the network leaves. Each selected arc
belongs to the network and lies on a path from u to a labelled leaf.
The root has no input, and every vertex has at most one input. The clusters
are computed only at vertices lying on these paths. Isolated unused vertices
are ignored. Unary vertices, including a possible stem, are allowed. -/
def displays (S : V → V → Prop) (u : V) (C : Set (Set V)) : Prop :=
  (∀ x y, S x y → E x y) ∧
  (∀ x y z, S x z → S y z → x = y) ∧
  (∀ x, ¬ S x u) ∧
  (∀ l, leaf E l → ReflTransGen S u l) ∧
  (∀ x y, S x y → ReflTransGen S u x ∧ ∃ l, leaf E l ∧ ReflTransGen S y l) ∧
  C = {D | ∃ x, ReflTransGen S u x ∧ (∃ l, leaf E l ∧ ReflTransGen S x l) ∧
    D = {l | leaf E l ∧ ReflTransGen S x l}}

variable (r : R → V) (p : R → Bool → V) (root : V) (h : BinaryTC E r p root)

private theorem paths_subset {S T : V → V → Prop} (he : ∀ x y, S x y → T x y)
    {x y : V} (a : ReflTransGen S x y) : ReflTransGen T x y := by
  induction a with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih (he _ _ e)

private theorem split_path {S T : V → V → Prop}
    (he : ∀ x y, S x y → T x y) (hu : ∀ x y z, T x z → T y z → x = y)
    {u x l : V} (a : ReflTransGen T x l) (b : ReflTransGen S u l) :
    ReflTransGen T x u ∨ (ReflTransGen S u x ∧ ReflTransGen S x l) := by
  induction a with
  | refl => exact .inr ⟨b,.refl⟩
  | tail q e ih =>
    rcases b.cases_tail with rfl | ⟨z,bz,ez⟩
    · exact .inl (.tail q e)
    obtain rfl := hu _ z _ e (he _ _ ez)
    rcases ih bz with a | ⟨a,c⟩
    · exact .inl a
    · exact .inr ⟨a,.tail c ez⟩

include h

private theorem complete_selection {S : V → V → Prop}
    (he : ∀ x y, S x y → E x y) (hu : ∀ x y z, S x z → S y z → x = y) :
    ∃ σ, ∀ x y, S x y → switched E r p σ x y := by
  classical
  let σ := fun i => decide (S (p i true) (r i))
  refine ⟨σ,?_⟩
  intro x y a
  by_cases hy : y ∈ Set.range r
  · obtain ⟨i,rfl⟩ := hy
    refine .inr ⟨i,?_,rfl⟩
    by_cases hi : S (p i true) (r i)
    · simpa [σ,hi] using hu x _ _ a hi
    · have hf := ((h.2.2.2.1 i).2 x).mp (he _ _ a)
      have hx : x = p i false := hf.resolve_right (fun ex => hi (ex ▸ a))
      simpa [σ,hi] using hx
  · exact .inl ⟨he _ _ a,hy⟩

private theorem live_path (σ : R → Bool) (x : V) :
    ∃ l, leaf E l ∧ ReflTransGen (switched E r p σ) x l := by
  obtain ⟨l,hl,a⟩ := anchor E r p root h x
  exact ⟨l,hl,forced E r p σ a⟩

private theorem clusters_subdivision {S : V → V → Prop} {u : V}
    (σ : R → Bool) (he : ∀ x y, S x y → switched E r p σ x y)
    (hl : ∀ l, leaf E l → ReflTransGen S u l) :
    family E r p σ =
      {D | ∃ x, ReflTransGen S u x ∧ (∃ l, leaf E l ∧ ReflTransGen S x l) ∧
      D = {l | leaf E l ∧ ReflTransGen S x l}} := by
  have hu : ∀ x y z, switched E r p σ x z → switched E r p σ y z → x = y :=
    fun _ _ _ a b => switched_unique E r p root h σ a b
  have same (x : V) (hx : ReflTransGen S u x) :
      {l | leaf E l ∧ ReflTransGen (switched E r p σ) x l} =
      {l | leaf E l ∧ ReflTransGen S x l} := by
    ext l
    constructor
    · rintro ⟨a,b⟩
      refine ⟨a,?_⟩
      rcases split_path he hu b (hl l a) with q | ⟨_,c⟩
      · rcases hx.cases_head with rfl | ⟨y,e,z⟩
        · exact hl l a
        · exact (no_reverse E r p root h (switched_sub E r p root h σ (he _ _ e))
            (path_sub E r p root h σ ((paths_subset he z).trans q))).elim
      · exact c
    · rintro ⟨a,b⟩
      exact ⟨a,paths_subset he b⟩
  ext D
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨l,a,b⟩ := live_path E r p root h σ x
    rcases split_path he hu b (hl l a) with q | ⟨c,d⟩
    · refine ⟨u,.refl,⟨l,a,hl l a⟩,?_⟩
      ext v
      exact ⟨fun hv => ⟨hv.1,hl v hv.1⟩,fun hv => ⟨hv.1,q.trans (paths_subset he hv.2)⟩⟩
    · exact ⟨x,c,⟨l,a,d⟩,same x c⟩
  · rintro ⟨x,hx,_,rfl⟩
    exact ⟨x,(same x hx).symm⟩

/-- In a finite rooted binary tree-child network the cluster families given by
rooted subdivisions spanning the labelled leaves are exactly those given by
choosing one input at every reticulation. -/
theorem display_iff (C : Set (Set V)) :
    (∃ S u, displays E S u C) ↔ ∃ σ, family E r p σ = C := by
  constructor
  · rintro ⟨S,u,he,hu,_,hl,_,rfl⟩
    obtain ⟨σ,a⟩ := complete_selection E r p root h he hu
    exact ⟨σ,clusters_subdivision E r p root h σ a hl⟩
  · rintro ⟨σ,rfl⟩
    have hp := switched_root E r p root h σ
    refine ⟨switched E r p σ,root,fun _ _ a => switched_sub E r p root h σ a,
      fun _ _ _ a b => switched_unique E r p root h σ a b,
      fun x a => h.2.2.2.2.1 x (switched_sub E r p root h σ a),
      fun l _ => hp l, fun x y _ => ⟨hp x,live_path E r p root h σ y⟩,?_⟩
    exact clusters_subdivision E r p root h σ (fun _ _ a => a) (fun l _ => hp l)

end TreeChildCount.Structural
