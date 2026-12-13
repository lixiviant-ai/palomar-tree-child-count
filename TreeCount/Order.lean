module
public import TreeCount.Deletion

@[expose] public section
namespace TreeChildCount

variable {V ι : Type*} [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)

/-- Scaffold first, then component roots and spine positions, reticulations and leaves. -/
noncomputable def layer : Extended V ι → ℕ
  | .inl (.inr (.inr (.inr u))) => (indexOf (V ⊕ ι) u).val
  | .inl (.inr (.inl _)) => Fintype.card (V ⊕ ι)
  | .inl (.inr (.inr (.inl (_,i)))) => Fintype.card (V ⊕ ι) + 1 + i
  | .inr _ => Fintype.card (V ⊕ ι) + Fintype.card ι + 2
  | .inl (.inl _) => Fintype.card (V ⊕ ι) + Fintype.card ι + 3

omit [Indexed ι] [Indexed (V ⊕ ι)] in
/-- The full network has finitely many live vertices despite using natural spine indices. -/
theorem finite_network : Set.Finite {x | fullLive opt x} := by
  let f : (Label V ι ⊕ (V ⊕ ι) ⊕ (V × Fin (Fintype.card ι + 1)) ⊕
      (V ⊕ ι) ⊕ (V ⊕ ι)) → Extended V ι :=
    Sum.elim (fun l => .inl (tip l)) (Sum.elim (fun u => .inl (blockRoot u))
      (Sum.elim (fun p => .inl (cutNode p.1 p.2.val))
        (Sum.elim (fun u => .inl (forkNode u)) Sum.inr)))
  apply (Set.finite_range f).subset
  rintro ((l | (u | (⟨v,k⟩ | u))) | r) hx
  · exact ⟨.inl l,rfl⟩
  · exact ⟨.inr (.inl u),rfl⟩
  · have hk : k ≤ Fintype.card ι := hx
    exact ⟨.inr (.inr (.inl (v,⟨k,Nat.lt_succ_of_le hk⟩))),rfl⟩
  · exact ⟨.inr (.inr (.inr (.inl u))),rfl⟩
  · exact ⟨.inr (.inr (.inr (.inr r))),rfl⟩

/-- Every unswitched arc stays in the vertex set and strictly increases the layer. -/
theorem arc_order (x y : Extended V ι) (h : fullArc opt x y) :
    fullLive opt x ∧ fullLive opt y ∧ layer x < layer y := by
  rcases x with x | k <;> rcases y with y | r
  · change backbone opt x y at h
    rcases h with ⟨u,w,hu,rfl,rfl⟩ | ⟨u,hu,rfl,rfl⟩ | ⟨v,rfl,rfl⟩ |
      ⟨v,i,hi,rfl,rfl⟩ | ⟨v,rfl,rfl⟩ | ⟨j,hj,rfl,rfl⟩
    · exact ⟨hu.1,hu.2.1,hu.2.2.1⟩
    · exact ⟨hu,hu,(indexOf (V ⊕ ι) u).isLt⟩
    · exact ⟨trivial,Nat.zero_le _,by simp [layer]⟩
    · exact ⟨hi.le,hi,by simp [layer]⟩
    · exact ⟨le_rfl,trivial,by simp only [layer]; omega⟩
    · exact ⟨hj,hj,by simp only [layer]; omega⟩
  · change ∃ t, True ∧ x = parentNode opt r t at h
    obtain ⟨t,_,rfl⟩ := h
    rcases r with v | j
    · cases t <;> simp [parentNode, fullLive, present, layer] <;> omega
    · cases he : opt j t with
      | none =>
        simp only [parentNode,he,Option.elim,fullLive,layer]
        exact ⟨⟨t,he⟩,trivial,by omega⟩
      | some v =>
        have hlt := (indexOf ι j).isLt
        simp only [parentNode,he,Option.elim,fullLive,layer]
        exact ⟨hlt.le,trivial,by omega⟩
  · change y = tip (.inr k) at h
    subst y
    exact ⟨trivial,trivial,by simp [layer]⟩
  · exact False.elim h

/-- All live internal nodes retain a non-reticulation child for every switching. -/
theorem fixed_child (x : Extended V ι) (hx : fullLive opt x)
    (hi : ∀ l, x ≠ .inl (tip l)) :
    ∃ y : Node V ι, fullArc opt x (.inl y) ∧
      ∀ η b, retainedArc opt η b x (.inl y) := by
  rcases x with (l | (u | (⟨v,k⟩ | u))) | r
  · exact (hi l rfl).elim
  · rcases u with v | j
    · have h : backbone opt (blockRoot (.inl v)) (cutNode v 0) :=
        .inr (.inr (.inl ⟨v,rfl,rfl⟩))
      exact ⟨_,h,fun _ _ => h⟩
    · have h : backbone opt (blockRoot (.inr j)) (tip (.inl (.inr j))) :=
        .inr (.inr (.inr (.inr (.inr ⟨j,hx,rfl,rfl⟩))))
      exact ⟨_,h,fun _ _ => h⟩
  · have hk : k ≤ Fintype.card ι := hx
    rcases hk.lt_or_eq with hlt | rfl
    · have h : backbone opt (cutNode v k) (cutNode v (k+1)) :=
        .inr (.inr (.inr (.inl ⟨v,k,hlt,rfl,rfl⟩)))
      exact ⟨_,h,fun _ _ => h⟩
    · have h : backbone opt (cutNode v (Fintype.card ι)) (tip (.inl (.inl v))) :=
        .inr (.inr (.inr (.inr (.inl ⟨v,rfl,rfl⟩))))
      exact ⟨_,h,fun _ _ => h⟩
  · have h : backbone opt (forkNode u) (blockRoot u) := .inr (.inl ⟨u,hx,rfl,rfl⟩)
    exact ⟨_,h,fun _ _ => h⟩
  · exact ⟨tip (.inr r),rfl,fun _ _ => rfl⟩

end TreeChildCount
