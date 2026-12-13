module
public import TreeCount.Order
@[expose] public section

namespace TreeChildCount
variable {V ι : Type*} [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)

omit [Indexed ι] in
private theorem earlier (u w v : V ⊕ ι) (h : adjacentBlock opt u v)
    (g : adjacentBlock opt w v) : u = w := by
  let r := indexOf (V ⊕ ι)
  rcases lt_trichotomy (r u) (r w) with a|a|a
  · exact (h.2.2.2 ⟨w,g.1,a,g.2.2.1⟩).elim
  · exact r.injective a
  · exact (g.2.2.2 ⟨u,h.1,a,h.2.2.1⟩).elim

/-- Each ordinary vertex has at most one incoming arc before switching. -/
theorem single_input (z : Node V ι) (x y : Extended V ι)
    (hx : fullArc opt x (.inl z)) (hy : fullArc opt y (.inl z)) : x = y := by
  rcases z with (u | k) | (u | (⟨v,i⟩ | u))
  · rcases u with v|j <;> rcases x with x|x <;> rcases y with y|y <;>
      simp [fullArc,arcsWith,backbone] at hx hy <;> grind
  · rcases x with x|x <;> rcases y with y|y <;>
      simp [fullArc,arcsWith,backbone] at hx hy; grind
  · rcases x with x|x <;> rcases y with y|y <;>
      simp [fullArc,arcsWith,backbone] at hx hy; grind
  · rcases x with x|x <;> rcases y with y|y <;>
      simp [fullArc,arcsWith,backbone] at hx hy; grind
  · rcases x with x|x <;> rcases y with y|y <;>
      simp [fullArc,arcsWith,backbone, -Sum.exists] at hx hy
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    rw [earlier opt a b u ha hb]

omit [Indexed ι] in
private theorem has_prev (u v : V ⊕ ι) (hu : present opt u) (hv : present opt v)
    (h : indexOf (V ⊕ ι) u < indexOf (V ⊕ ι) v) :
    ∃ w, adjacentBlock opt w v := by
  classical
  let r := indexOf (V ⊕ ι)
  let S := Finset.univ.filter (fun t => present opt t ∧ r t < r v)
  obtain ⟨w,hw,hm⟩ := Finset.exists_max_image S r ⟨u,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hu,h⟩⟩
  have ha := (Finset.mem_filter.mp hw).2
  refine ⟨w,ha.1,hv,ha.2,?_⟩
  rintro ⟨t,ht,hwt,htv⟩
  exact (hm t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,htv⟩)).not_gt hwt

private theorem has_input (u : V ⊕ ι) (hu : present opt u)
    (hm : ∀ v, present opt v → indexOf (V ⊕ ι) u ≤ indexOf (V ⊕ ι) v)
    (x : Extended V ι) (hx : fullLive opt x) (hne : x ≠ .inl (forkNode u)) :
    ∃ y, fullArc opt y x := by
  rcases x with (((v | j) | r) | (w | (⟨v,k⟩ | w))) | r
  · refine ⟨.inl (cutNode v (Fintype.card ι)),?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v,rfl,rfl⟩))))
  · refine ⟨.inl (blockRoot (.inr j)),?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,hx,rfl,rfl⟩))))
  · exact ⟨.inr r,rfl⟩
  · exact ⟨.inl (forkNode w), Or.inr (Or.inl ⟨w,hx,rfl,rfl⟩)⟩
  · cases k with
    | zero => exact ⟨.inl (blockRoot (.inl v)), Or.inr (Or.inr (Or.inl ⟨v,rfl,rfl⟩))⟩
    | succ k =>
      exact ⟨.inl (cutNode v k), Or.inr (Or.inr (Or.inr (Or.inl ⟨v,k,hx,rfl,rfl⟩)))⟩
  · have hlt := lt_of_le_of_ne (hm w hx) (fun e => hne (by rw [(indexOf _).injective e]))
    obtain ⟨p,hp⟩ := has_prev opt u w hu hx hlt
    exact ⟨.inl (forkNode p), Or.inl ⟨p,w,hp,rfl,rfl⟩⟩
  · exact ⟨.inl (parentNode opt r false), ⟨false,trivial,rfl⟩⟩

/-- With at least one vertex component the unswitched graph has a source
from which every live node is reachable. -/
theorem rooted [Nonempty V] : ∃ root, fullLive opt root ∧ (∀ x, ¬ fullArc opt x root) ∧
    ∀ y, fullLive opt y → Relation.ReflTransGen (fullArc opt) root y := by
  classical
  let r := indexOf (V ⊕ ι)
  let S := Finset.univ.filter (present opt)
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨u,hu,hm⟩ := Finset.exists_min_image S r ⟨.inl v,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,trivial⟩⟩
  have hp := (Finset.mem_filter.mp hu).2
  have hmin : ∀ w, present opt w → r u ≤ r w :=
    fun w hw => hm w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩)
  let root : Extended V ι := .inl (forkNode u)
  refine ⟨root,hp,?_,?_⟩
  · rintro (x|x) hx <;> simp [root,fullArc,arcsWith,backbone, -Sum.exists] at hx
    obtain ⟨w,hw,_⟩ := hx
    exact (hmin w hw.1).not_gt hw.2.2.1
  · intro y
    induction y using WellFounded.induction (measure (layer (V := V) (ι := ι))).wf with
    | h y ih =>
      intro hy
      by_cases he : y = root
      · rw [he]
      obtain ⟨x,hx⟩ := has_input opt u hp hmin y hy he
      have ho := arc_order opt x y hx
      exact .tail (ih x ho.2.2 ho.1) hx

end TreeChildCount
