module
public import TreeCount.CutRegion

/-! Intrinsic displayed-tree counts of the two binary networks after cutting. -/

@[expose] public section
namespace TreeChildCount.Structural

open Relation

variable {V R : Type*} (E : V → V → Prop) (r : R → V) (p : R → Bool → V)
    (root : V) (A : V → Prop) (h : BinaryTC E r p root) (o : Subtype A)
    (g : Region E r root A o) (σ : R → Bool)

private theorem arc_subtype (x y : Subtype A) :
    switched (subArc E A) (subRet r A) (subParent E r p root A h o g)
      (fun i => σ i.val) x y ↔ switched E r p σ x.val y.val := by
  constructor
  · rintro (⟨e,hn⟩ | ⟨i,rfl,rfl⟩)
    · refine .inl ⟨e,?_⟩
      rintro ⟨j,hj⟩
      exact hn ⟨⟨j,hj.symm ▸ y.property⟩,Subtype.ext hj⟩
    · exact .inr ⟨i.val,rfl,rfl⟩
  · rintro (⟨e,hn⟩ | ⟨i,hx,hy⟩)
    · refine .inl ⟨e,?_⟩
      rintro ⟨j,rfl⟩
      exact hn ⟨j.val,rfl⟩
    · exact .inr ⟨⟨i,hy ▸ y.property⟩,Subtype.ext hx,Subtype.ext hy⟩

private theorem path_subtype (x y : Subtype A) :
    ReflTransGen (switched (subArc E A) (subRet r A) (subParent E r p root A h o g)
      (fun i => σ i.val)) x y ↔ ReflTransGen (induced (switched E r p σ) A) x.val y.val := by
  constructor
  · intro q
    induction q with
    | refl => exact .refl
    | @tail z w _ e ih =>
      exact .tail ih ⟨(arc_subtype E r p root A h o g σ z w).mp e,z.property,w.property⟩
  · have aux (l : V) (q : ReflTransGen (induced (switched E r p σ) A) x.val l) :
        ∀ hl : A l, ReflTransGen (switched (subArc E A) (subRet r A)
          (subParent E r p root A h o g) (fun i => σ i.val)) x ⟨l,hl⟩ := by
      induction q with
      | refl => exact fun _ => .refl
      | @tail z w _ e ih =>
        intro hw
        exact .tail (ih e.2.1) ((arc_subtype E r p root A h o g σ _ _).mpr e.1)
    exact fun q => aux y.val q y.property

private def ambient (L : V → Prop) (σ : R → Bool) : Set (Set V) :=
  {C | ∃ x, A x ∧ C = {l | L l ∧ ReflTransGen (induced (switched E r p σ) A) x l}}

private theorem intrinsic (L : V → Prop) (hl : ∀ x : Subtype A, leaf (subArc E A) x ↔ L x.val)
    (ha : ∀ x, L x → A x) :
    Nat.card (Set.range (ambient E r p A L)) =
      count (subArc E A) (subRet r A) (subParent E r p root A h o g) := by
  classical
  let F := family (subArc E A) (subRet r A) (subParent E r p root A h o g)
  let push (C : Set (Set (Subtype A))) := (fun D => Subtype.val '' D) '' C
  have he (τ : R → Bool) : ambient E r p A L τ = push (F (fun i => τ i.val)) := by
    have eq (x : Subtype A) :
        {l | L l ∧ ReflTransGen (induced (switched E r p τ) A) x.val l} =
        Subtype.val '' {l | leaf (subArc E A) l ∧ ReflTransGen
          (switched (subArc E A) (subRet r A) (subParent E r p root A h o g)
            (fun i => τ i.val)) x l} := by
      ext l
      constructor
      · rintro ⟨hL,q⟩
        exact ⟨⟨l,ha l hL⟩,⟨(hl _).mpr hL,(path_subtype E r p root A h o g τ _ _).mpr q⟩,rfl⟩
      · rintro ⟨w,⟨hw,q⟩,rfl⟩
        exact ⟨(hl w).mp hw,(path_subtype E r p root A h o g τ _ _).mp q⟩
    ext C
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨⟨x,hx⟩,rfl⟩,(eq ⟨x,hx⟩).symm⟩
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x.val,x.property,(eq x).symm⟩
  have hr : Set.range (ambient E r p A L) = push '' Set.range F := by
    ext C
    constructor
    · rintro ⟨τ,rfl⟩
      exact ⟨_,⟨_,rfl⟩,(he τ).symm⟩
    · rintro ⟨_,⟨κ,rfl⟩,rfl⟩
      let τ (i : R) := if hi : A (r i) then κ ⟨i,hi⟩ else false
      have hk : (fun i : Index r A => τ i.val) = κ := by
        funext i
        simp [τ,i.property]
      exact ⟨τ,by rw [he,hk]⟩
  have hi : Function.Injective push :=
    Set.image_injective.mpr (Set.image_injective.mpr Subtype.val_injective)
  rw [hr,Nat.card_image_of_injective hi]
  rfl

variable (u v : V) (cut : Bridge E u v)
include h cut

private theorem upper_leaf (x : Subtype (above E v)) :
    leaf (subArc E (above E v)) x ↔ x.val = v ∨ (¬ under E v x.val ∧ leaf E x.val) := by
  constructor
  · intro hx
    rcases x.property with he | hn
    · exact .inl he
    refine .inr ⟨hn,fun y e => ?_⟩
    have hy : above E v y := by
      by_cases ha : under E v y
      · exact .inl (entrance E r p root u v h cut e hn ha).2
      · exact .inr ha
    exact hx ⟨y,hy⟩ e
  · rintro (he | ⟨_,hl⟩) y e
    · change E x.val y.val at e
      rw [he] at e
      rcases y.property with hy | hy
      · rw [hy] at e
        exact no_reverse E r p root h e .refl
      · exact hy (.single e)
    · exact hl _ e

/-- Cutting any bridge with nonterminal head yields two binary tree-child
networks, with their own reticulation indices. Their intrinsic displayed
counts multiply to the original count. -/
theorem cut_factor (hn : ¬ leaf E v) :
    ∃ z : Subtype (above E v), ∃ a : Region E r root (above E v) z,
      let b := lower_region E r p root h u v cut hn
      let P := subParent E r p root (above E v) h z a
      let Q := subParent E r p root (under E v) h ⟨v,.refl⟩ b
      BinaryTC (subArc E (above E v)) (subRet r (above E v)) P z ∧
      BinaryTC (subArc E (under E v)) (subRet r (under E v)) Q ⟨v,.refl⟩ ∧
      count E r p = count (subArc E (above E v)) (subRet r (above E v)) P *
        count (subArc E (under E v)) (subRet r (under E v)) Q := by
  obtain ⟨z,_,a⟩ := upper_region E r p root h u v cut
  let b := lower_region E r p root h u v cut hn
  refine ⟨z,a,region_valid E r p root _ h _ a,region_valid E r p root _ h _ b,?_⟩
  rw [bridge_count E r p root u v h cut]
  apply congrArg₂ Nat.mul
  · exact intrinsic E r p root _ h z a _ (upper_leaf E r p root h u v cut)
      (fun _ he => he.imp_right And.left)
  · have he : bottomFamily E r p v =
        ambient E r p (under E v) (fun l => under E v l ∧ leaf E l) := by
      funext τ
      simp only [bottomFamily,ambient,and_assoc]
    rw [he]
    refine intrinsic E r p root _ h _ b _ ?_ (fun _ hh => hh.1)
    intro x
    exact ⟨fun hl => ⟨x.property,fun y e => hl ⟨y,.tail x.property e⟩ e⟩,
      fun hl y => hl.2 y.val⟩

end TreeChildCount.Structural
