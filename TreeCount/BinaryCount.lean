module
public import TreeCount.BinaryCore
public import TreeCount.Compressed

@[expose] public section
namespace TreeChildCount
open Relation
variable {V ι : Type*} [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)

private theorem ordinary_choice (η : ι → Bool) (b : V → Bool) (x : Extended V ι)
    (z : Node V ι) (h : fullArc opt x (.inl z)) : retainedArc opt η b x (.inl z) := by
  cases x <;> exact h

private theorem trace_iff (η : ι → Bool) (b : V → Bool) (w y : Extended V ι) :
    ReflTransGen (fun r s => ¬ binaryKept opt r ∧ retainedArc opt η b r s) w y ↔
    ReflTransGen (fun r s => ¬ binaryKept opt r ∧ fullArc opt r s) w y := by
  constructor
  · intro p
    induction p with
    | refl => exact .refl
    | tail _ h ih => exact .tail ih ⟨h.1,retained_subgraph opt η b h.2⟩
  · intro p
    induction p with
    | refl => exact .refl
    | @tail u v _ h ih =>
      cases v with
      | inl z => exact .tail ih ⟨h.1,ordinary_choice opt η b u z h.2⟩
      | inr k => exact (h.1 (port_kept opt h.2)).elim

/-- Suppression of the original unary subdivisions commutes with selecting
the reticulation inputs, keeping the same set of network vertices. -/
theorem binary_choice_eq (η : ι → Bool) (b : V → Bool) :
    binaryChoice opt η b = compressed (retainedArc opt η b) (binaryKept opt) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨⟨kx,ky,w,hw,p⟩,hs⟩
    refine ⟨kx,ky,w,?_,(trace_iff opt η b w y).mpr p⟩
    cases w with
    | inl z => exact ordinary_choice opt η b x z hw
    | inr k =>
      have he := stopped opt (.inr ⟨k,rfl⟩) p
      rw [hs k he.symm]
      exact ⟨_,rfl,rfl⟩
  · rintro ⟨kx,ky,w,hw,p⟩
    have hp := (trace_iff opt η b w y).mp p
    refine ⟨⟨kx,ky,w,retained_subgraph opt η b hw,hp⟩,?_⟩
    rintro k rfl
    rcases hp.cases_tail with he | ⟨u,_,hn,e⟩
    · subst w
      cases x with
      | inl z =>
        obtain ⟨t,rfl,ht⟩ := hw
        exact congrArg Sum.inl ht
      | inr r => exact False.elim hw
    · exact (hn (port_kept opt e)).elim

private theorem keep_mono (η : ι → Bool) (b : V → Bool) (x : Extended V ι)
    (h : kept (retainedArc opt η b) x) : binaryKept opt x := by
  rcases h with ht | ⟨u,v,hu,hv,hn⟩
  · exact .inl (.inl ht)
  · exact .inl (.inr ⟨u,v,retained_subgraph opt η b hu,retained_subgraph opt η b hv,hn⟩)

/-- The binary network and the network with subdivisions display exactly
the same descendant leaf sets for each fixed switching. -/
theorem binary_clusters (η : ι → Bool) (b : V → Bool) :
    binaryClusters opt η b = retainedClusters opt η b := by
  have same (x : Extended V ι) (h : binaryKept opt x) :
      {l | ReflTransGen (binaryChoice opt η b) x (.inl (tip l))} =
      {l | ReflTransGen (retainedArc opt η b) x (.inl (tip l))} := by
    rw [binary_choice_eq]
    ext l
    exact compressed_paths h (binary_tip opt l)
  ext C
  constructor
  · rintro ⟨x,⟨hx,hk⟩,rfl⟩
    exact ⟨x,hx,same x hk⟩
  · rw [← suppression opt η b]
    rintro ⟨x,hx,hk,rfl⟩
    have hm := keep_mono opt η b x hk
    refine ⟨x,⟨hx,hm⟩,?_⟩
    rw [same x hm]
    ext l
    exact compressed_paths hk (.inl ⟨l,rfl⟩)

/-- Removing unary subdivisions before switching preserves the number of
distinct displayed cluster families. -/
theorem binary_count : binaryCount opt = treeCount opt := by
  unfold binaryCount treeCount
  simp only [binary_clusters]

end TreeChildCount
