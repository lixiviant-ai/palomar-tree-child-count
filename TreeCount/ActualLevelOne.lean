module
public import TreeCount.LongShortcut

/-! The level-one formula over the original digraph, without a decomposition input. -/

@[expose] public section
namespace TreeChildCount.Structural

variable {V R : Type*} (E : V → V → Prop) (r : R → V) (p : R → Bool → V)
  (root : V) (h : BinaryTC E r p root)

private theorem visible_region (A : V → Prop) (o : Subtype A) (g : Region E r root A o) :
    Nat.card (Visible (subArc E A) (subParent E r p root A h o g)) =
      Nat.card {i : Visible E p // A (r i.val)} := by
  exact Nat.card_congr
    { toFun := fun i => ⟨⟨i.val.val,i.property⟩,i.val.property⟩
      invFun := fun i => ⟨⟨i.val.val,i.property⟩,i.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

include h

private theorem visible_split (u v : V) (cut : Bridge E u v) (hn : ¬ leaf E v)
    (z : Subtype (above E v)) (a : Region E r root (above E v) z) :
    Nat.card (Visible E p) =
      Nat.card (Visible (subArc E (above E v)) (subParent E r p root (above E v) h z a)) +
      Nat.card (Visible (subArc E (under E v)) (subParent E r p root (under E v) h ⟨v,.refl⟩
        (lower_region E r p root h u v cut hn))) := by
  classical
  let _ : Finite V := Set.finite_univ_iff.mp h.1
  let _ : Finite R := Finite.of_injective r h.2.2.1
  have he : (fun i : Visible E p => above E v (r i.val)) =
      (fun i : Visible E p => ¬ under E v (r i.val)) := by
    funext i
    exact propext ⟨fun hu => hu.resolve_left
      (fun eq => (bridge_ordinary E r p root u v h cut).2 ⟨i.val,eq⟩),Or.inr⟩
  rw [visible_region,visible_region,he,add_comm,← Nat.card_sum]
  exact (Nat.card_congr (Equiv.sumCompl (fun i : Visible E p => under E v (r i.val)))).symm

private theorem no_triangles [Subsingleton R]
    (all : ∀ i, ¬ E (p i false) (p i true) ∧ ¬ E (p i true) (p i false)) :
    Function.Injective (family E r p) := by
  by_cases hn : Normal E p
  · exact family_injective E r p root h hn
  unfold Normal at hn
  push Not at hn
  obtain ⟨i,d,b,ne,q⟩ := hn
  have na : ¬ E (p i d) (p i b) := by
    cases d <;> cases b
    · exact (ne rfl).elim
    · exact (all i).1
    · exact (all i).2
    · exact (ne rfl).elim
  have sep := long_shortcut E r p root h i d b ne na q
  have same (σ : R → Bool) : σ = (fun _ => d) ∨ σ = (fun _ => b) := by
    have he : σ = (fun _ => σ i) := funext (fun x => congrArg σ (Subsingleton.elim x i))
    have both (c : Bool) : c = d ∨ c = b := by
      cases d <;> cases b <;> cases c <;>
        first | exact .inl rfl | exact .inr rfl | exact (ne rfl).elim
    rcases both (σ i) with hc | hc
    · exact .inl (he.trans (by rw [hc]))
    · exact .inr (he.trans (by rw [hc]))
  intro σ τ eq
  rcases same σ with rfl | rfl <;> rcases same τ with rfl | rfl
  · rfl
  · exact (sep eq.symm).elim
  · exact (sep eq).elim
  · rfl

private theorem one_piece (hs : Unsplit E) (hk : AtLevel E r 1) :
    count E r p = 2 ^ Nat.card (Visible E p) := by
  classical
  let _ : Finite V := Set.finite_univ_iff.mp h.1
  let _ : Finite R := Finite.of_injective r h.2.2.1
  have small := unsplit_bound E r p root h hs 1 hk
  let _ : Subsingleton R := by
    constructor
    intro i j
    by_contra he
    have hle := Set.ncard_le_card ({i,j} : Set R)
    rw [Set.ncard_pair he] at hle
    omega
  by_cases all : ∀ i, ¬ E (p i false) (p i true) ∧ ¬ E (p i true) (p i false)
  · have hi := no_triangles E r p root h all
    have hv : Nat.card (Visible E p) = Nat.card R :=
      Nat.card_congr (Equiv.subtypeUnivEquiv all)
    unfold count
    rw [← Nat.card_congr (Equiv.ofInjective _ hi),Nat.card_fun,hv]
    simp
  · obtain ⟨i,hn⟩ := not_forall.mp all
    have empty : IsEmpty (Visible E p) := by
      constructor
      rintro ⟨j,hj⟩
      obtain rfl := Subsingleton.elim j i
      exact hn hj
    have pair : ∃ d b, E (p i d) (p i b) := by
      by_cases he : E (p i false) (p i true)
      · exact ⟨false,true,he⟩
      · exact ⟨true,false,Classical.byContradiction fun h' => hn ⟨he,h'⟩⟩
    obtain ⟨d,b,e⟩ := pair
    have hr : Set.range (family E r p) = {family E r p (fun _ => false)} := by
      ext C
      constructor
      · rintro ⟨σ,rfl⟩
        exact triangle_invariant E r p root h i d b e σ (fun _ => false)
          (fun j hj => (hj (Subsingleton.elim j i)).elim)
      · rintro rfl
        exact ⟨_,rfl⟩
    unfold count
    rw [hr]
    simp

omit h in
/-- On an arbitrary level-one binary tree-child network, a factor of two
is contributed by precisely the reticulations whose parents are nonadjacent.
No supplied block decomposition or cycle normal form is required. -/
theorem level_one {X I : Type*} (D : X → X → Prop) (f : I → X) (g : I → Bool → X)
    (a : X) (hd : BinaryTC D f g a) (hk : AtLevel D f 1) :
    count D f g = 2 ^ Nat.card (Visible D g) := by
  by_cases hs : Unsplit D
  · exact one_piece D f g a hd hs hk
  unfold Unsplit at hs
  push Not at hs
  obtain ⟨u,v,cut,hn⟩ := hs
  obtain ⟨h1,h2,_⟩ := cut_sizes D f g a hd u v cut hn
  obtain ⟨z,b,hU,hL,hp⟩ := cut_factor D f g a hd u v cut hn
  have hu := level_subgraph D f (above D v) 1 hk z (root_path _ _ _ _ hU)
  have hl := level_subgraph D f (under D v) 1 hk ⟨v,.refl⟩ (root_path _ _ _ _ hL)
  have high := level_one _ _ _ _ hU hu
  have low := level_one _ _ _ _ hL hl
  rw [hp,high,low,← pow_add,visible_split D f g a hd u v cut hn z b]
termination_by Nat.card X
decreasing_by all_goals assumption

end TreeChildCount.Structural
