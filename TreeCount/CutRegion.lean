module
public import TreeCount.CutCount

/-! Binary validity of the two induced networks at a nonterminal bridge. -/

@[expose] public section
namespace TreeChildCount.Structural

variable {V R : Type*} (E : V → V → Prop) (r : R → V) (p : R → Bool → V)
  (root : V) (A : V → Prop)

/-- The induced graph on a region. -/
def subArc (x y : Subtype A) : Prop := E x.val y.val

/-- Reticulation indices restricted to a region. -/
abbrev Index := {i // A (r i)}

/-- The reticulation map on the region. -/
def subRet (i : Index r A) : Subtype A := ⟨r i.val,i.property⟩

/-- Conditions inherited by either side of a cut. Only an ordinary vertex
may lose its children, and it then becomes terminal. -/
def Region (o : Subtype A) : Prop :=
  o.val ∉ Set.range r ∧
  (∀ x, A x → ¬ E x o.val) ∧
  (∀ y, A y → y ≠ o.val → y ≠ root ∧ ∀ x, E x y → A x) ∧
  (∀ x, A x → (∀ y, E x y → A y) ∨ (x ∉ Set.range r ∧ ∀ y, A y → ¬ E x y)) ∧
  ¬ leaf (subArc E A) o

private theorem not_ret {x : Subtype A} :
    x ∉ Set.range (subRet r A) ↔ x.val ∉ Set.range r := by
  constructor
  · rintro hn ⟨i,hi⟩
    exact hn ⟨⟨i,hi.symm ▸ x.property⟩,Subtype.ext hi⟩
  · rintro hn ⟨i,rfl⟩
    exact hn ⟨i.val,rfl⟩

variable (h : BinaryTC E r p root) (o : Subtype A) (g : Region E r root A o)

/-- Ordered parents of a reticulation in a region. -/
def subParent (h : BinaryTC E r p root) (o : Subtype A) (g : Region E r root A o)
    (i : Index r A) (b : Bool) : Subtype A :=
  ⟨p i.val b, (g.2.2.1 _ i.property (fun he => g.1 ⟨i.val,he⟩)).2 _
    (input E r p root h _ b)⟩

include g in
private theorem children {x : Subtype A} (hn : ¬ leaf (subArc E A) x) :
    (∀ y, E x.val y → A y) ∧ ¬ leaf E x.val := by
  refine ⟨?_,fun hl => hn (fun y => hl y.val)⟩
  rcases g.2.2.2.1 _ x.property with he | ⟨_,he⟩
  · exact he
  · exact (hn (fun y => he _ y.property)).elim

/-- Restricting a binary tree-child network to a region preserves all of
its degree, acyclicity, root and tree-child conditions. -/
theorem region_valid : BinaryTC (subArc E A) (subRet r A) (subParent E r p root A h o g) o := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,g.2.2.2.2,?_,?_⟩
  · let _ : Finite V := Set.finite_univ_iff.mp h.1
    exact Set.finite_univ
  · obtain ⟨f,hf⟩ := h.2.1
    exact ⟨fun x => f x.val,fun x y => hf x.val y.val⟩
  · exact fun _ _ he => Subtype.ext (h.2.2.1 (congrArg Subtype.val he))
  · intro i
    obtain ⟨hne,he⟩ := h.2.2.2.1 i.val
    refine ⟨fun hh => hne (congrArg Subtype.val hh),fun x => ?_⟩
    exact (he x.val).trans ⟨fun hh => hh.imp Subtype.ext Subtype.ext,
      fun hh => hh.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
  · exact fun x => g.2.1 _ x.property
  · intro y ne hn
    obtain ⟨hr,hy⟩ := g.2.2.1 _ y.property (fun he => ne (Subtype.ext he))
    obtain ⟨x,hx,hu⟩ := h.2.2.2.2.2.1 _ hr ((not_ret r A).mp hn)
    exact ⟨⟨x,hy _ hx⟩,hx,fun z hz => Subtype.ext (hu z.val hz)⟩
  · intro i
    obtain ⟨y,hy,hu⟩ := h.2.2.2.2.2.2.1 i.val
    have all := (g.2.2.2.1 _ i.property).resolve_right (fun hn => hn.1 ⟨i.val,rfl⟩)
    exact ⟨⟨y,all _ hy⟩,hy,fun z hz => Subtype.ext (hu z.val hz)⟩
  · intro x hn hl
    obtain ⟨all,nl⟩ := children E r root A o g hl
    obtain ⟨y,z,ne,he⟩ := h.2.2.2.2.2.2.2.2.1 _ ((not_ret r A).mp hn) nl
    refine ⟨⟨y,all _ ((he y).mpr (.inl rfl))⟩,⟨z,all _ ((he z).mpr (.inr rfl))⟩,
      fun hh => ne (congrArg Subtype.val hh),fun w => ?_⟩
    exact (he w.val).trans ⟨fun hh => hh.imp Subtype.ext Subtype.ext,
      fun hh => hh.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
  · intro x hl
    obtain ⟨all,nl⟩ := children E r root A o g hl
    obtain ⟨y,he,hn⟩ := h.2.2.2.2.2.2.2.2.2 _ nl
    exact ⟨⟨y,all _ he⟩,he,(not_ret r A).mpr hn⟩

variable (u v : V) (cut : Bridge E u v)
include h cut

private theorem outside_root : ¬ under E v root := by
  intro q
  rcases q.cases_tail with he | ⟨z,_,e⟩
  · exact h.2.2.2.2.1 u (he.symm ▸ cut.1)
  · exact h.2.2.2.2.1 z e

/-- The descendant side of a nonterminal bridge is a region rooted at v. -/
theorem lower_region (hn : ¬ leaf E v) : Region E r root (under E v) ⟨v,.refl⟩ := by
  refine ⟨(bridge_ordinary E r p root u v h cut).2,?_,?_,?_,?_⟩
  · exact fun _ hx e => no_reverse E r p root h e hx
  · intro y hy ne
    refine ⟨fun he => outside_root E r p root h u v cut (he ▸ hy),?_⟩
    intro x e
    by_contra hx
    exact ne (entrance E r p root u v h cut e hx hy).2
  · exact fun _ hx => .inl (fun _ e => .tail hx e)
  · exact fun hl => hn (fun y e => hl ⟨y,.single e⟩ e)

/-- Truncating at the bridge preserves all ordinary upper children except
those of v, which becomes the new tip. -/
theorem upper_region :
    ∃ z : Subtype (above E v), z.val = root ∧ Region E r root (above E v) z := by
  have hr := outside_root E r p root h u v cut
  have keep (x : V) (hx : ¬ under E v x) (y : V) (e : E x y) : above E v y := by
    by_cases hy : under E v y
    · exact .inl (entrance E r p root u v h cut e hx hy).2
    · exact .inr hy
  refine ⟨⟨root,.inr hr⟩,rfl,?_,fun x _ => h.2.2.2.2.1 x,?_,?_,?_⟩
  · rintro ⟨i,he⟩
    exact h.2.2.2.2.1 _ (he ▸ input E r p root h i false)
  · intro y hy ne
    refine ⟨ne,fun x e => .inr ?_⟩
    rcases hy with rfl | hy
    · exact no_reverse E r p root h e
    · exact fun hx => hy (.tail hx e)
  · rintro x (rfl | hx)
    · refine .inr ⟨(bridge_ordinary E r p root u _ h cut).2,?_⟩
      rintro y (rfl | hy) e
      · exact no_reverse E r p root h e .refl
      · exact hy (.single e)
    · exact .inl (keep x hx)
  · exact fun hl => h.2.2.2.2.2.2.2.1 (fun y e => hl ⟨y,keep _ hr y e⟩ e)

end TreeChildCount.Structural
