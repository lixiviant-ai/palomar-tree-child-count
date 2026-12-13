module
public import TreeCount.CutFactor
public import TreeCount.BlobColour
public import Mathlib.Data.Set.Card

/-! Bounding the number of reticulations in an unsplittable piece. -/

@[expose] public section
namespace TreeChildCount.Structural
open Relation

variable {V R : Type*} (E : V → V → Prop) (r : R → V) (p : R → Bool → V)
    (root : V)

/-- Any collection of reticulations whose members remain pairwise connected
upon deleting any third vertex has size at most k. -/
def AtLevel (k : ℕ) : Prop :=
  ∀ I : Set R, (∀ i ∈ I, ∀ j ∈ I, ∀ z, r i ≠ z → r j ≠ z →
    ReflTransGen (withoutVertex E z) (r i) (r j)) → Nat.card I ≤ k

/-- There are no cut arcs with a nonterminal head. -/
def Unsplit : Prop := ∀ u v, Bridge E u v → leaf E v

variable (h : BinaryTC E r p root)
include h

theorem subcubic (z : V) : ∃ a b c, ∀ x, E z x ∨ E x z → x = a ∨ x = b ∨ x = c := by
  by_cases hz : z ∈ Set.range r
  · obtain ⟨i,rfl⟩ := hz
    obtain ⟨y,_,hu⟩ := h.2.2.2.2.2.2.1 i
    exact ⟨y,p i false,p i true,fun x e =>
      e.imp (hu x) ((h.2.2.2.1 i).2 x).mp⟩
  have parent : ∃ a, ∀ x, E x z → x = a := by
    by_cases he : z = root
    · subst z
      exact ⟨root,fun x e => (h.2.2.2.2.1 x e).elim⟩
    obtain ⟨x,_,hx⟩ := h.2.2.2.2.2.1 z he hz
    exact ⟨x,hx⟩
  obtain ⟨a,ha⟩ := parent
  by_cases hl : leaf E z
  · exact ⟨a,a,a,fun x e => .inl (ha x (e.resolve_left (hl x)))⟩
  obtain ⟨b,c,_,hb⟩ := h.2.2.2.2.2.2.2.2.1 z hz hl
  exact ⟨a,b,c,fun x e => e.symm.imp (ha x) (hb x).mp⟩

theorem root_path (x : V) : ReflTransGen E root x :=
  path_sub E r p root h _ (switched_root E r p root h (fun _ => false) x)

private theorem same_colour (hs : Unsplit E) (Q : V → Prop) (u v : V)
    (hq : Blob.OneCross E Q u v) (x : V) (hx : ¬ leaf E x) : Q root = Q x := by
  have same (a b : V) (e : E a b) (hb : ¬ leaf E b) : Q a = Q b := by
    by_contra ne
    obtain ⟨rfl,rfl⟩ := hq a b e ne
    apply hb
    apply hs _ _ ⟨e,?_⟩
    intro q
    have aux (w : V) (p' : ReflTransGen (bypass E a b) a w) : Q a = Q w := by
      induction p' with
      | refl => rfl
      | tail _ g ih =>
        rcases g with ⟨ea,ha⟩ | ⟨ea,ha⟩
        · exact ih.trans (Classical.byContradiction fun hn => ha (hq _ _ ea hn))
        · exact ih.trans (Classical.byContradiction fun hn => ha (hq _ _ ea (Ne.symm hn)))
    exact ne (aux b q)
  have q := root_path E r p root h x
  induction q with
  | refl => rfl
  | tail _ e ih => exact (ih (fun hl => hl _ e)).trans (same _ _ e hx)

/-- In a piece with no further cut, all nonleaves lie on the same side of
every vertex separation that preserves them. -/
theorem common_block (hs : Unsplit E) (x y z : V) (hx : ¬ leaf E x) (hy : ¬ leaf E y)
    (nx : x ≠ z) (ny : y ≠ z) : ReflTransGen (withoutVertex E z) x y := by
  refine Blob.vertex_path z x y nx ny (subcubic E r p root h z)
    (fun _ e a => no_reverse E r p root h e (.single a)) ?_
  intro Q u v hq
  exact (same_colour E r p root h hs Q u v hq x hx).symm.trans
    (same_colour E r p root h hs Q u v hq y hy)

theorem unsplit_bound (hs : Unsplit E) (k : ℕ) (hk : AtLevel E r k) : Nat.card R ≤ k := by
  have hl (i : R) : ¬ leaf E (r i) := by
    obtain ⟨y,hy,_⟩ := h.2.2.2.2.2.2.1 i
    exact fun he => he y hy
  have he := hk Set.univ (fun i _ j _ z => common_block E r p root h hs _ _ z (hl i) (hl j))
  simpa using he

omit h in
private theorem sub_path (A : V → Prop) (z : Subtype A) (x y : Subtype A)
    (q : ReflTransGen (withoutVertex (subArc E A) z) x y) :
    ReflTransGen (withoutVertex E z.val) x.val y.val := by
  induction q with
  | refl => exact .refl
  | tail _ e ih =>
    exact .tail ih ⟨fun he => e.1 (Subtype.ext he),fun he => e.2.1 (Subtype.ext he),e.2.2⟩

omit h in
theorem level_subgraph (A : V → Prop) (k : ℕ) (hk : AtLevel E r k)
    (s : Subtype A) (reach : ∀ x, ReflTransGen (subArc E A) s x) :
    AtLevel (subArc E A) (subRet r A) k := by
  intro I hI
  rw [← Nat.card_image_of_injective Subtype.val_injective I]
  apply hk
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ z ni nj
  by_cases hz : A z
  · exact sub_path E A ⟨z,hz⟩ _ _ (hI i hi j hj _ (fun he => ni (congrArg Subtype.val he))
      (fun he => nj (congrArg Subtype.val he)))
  have avoid (x : Subtype A) : x.val ≠ z := fun he => hz (he ▸ x.property)
  have up (x : Subtype A) : ReflTransGen (withoutVertex E z) s.val x.val := by
    have q := reach x
    induction q with
    | refl => exact .refl
    | tail _ e ih => exact .tail ih ⟨avoid _,avoid _,.inl e⟩
  have down (x : Subtype A) : ReflTransGen (withoutVertex E z) x.val s.val := by
    have q := reach x
    induction q with
    | refl => exact .refl
    | tail _ e ih => exact .head ⟨avoid _,avoid _,.inr e⟩ ih
  exact (down (subRet r A i)).trans (up (subRet r A j))

end TreeChildCount.Structural
