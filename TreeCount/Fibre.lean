module
public import TreeCount.Containment
public import TreeCount.Canonical
@[expose] public section
namespace TreeChildCount.Structural
open Relation
variable {V R : Type*} (E : V → V → Prop) (r : R → V) (p : R → Bool → V)
    (root : V) (h : BinaryTC E r p root) (σ τ : R → Bool)

include h

private theorem realize (sep : separated E r p σ (family E r p τ)) :
    family E r p τ ⊆ family E r p σ := by
  classical
  rintro _ ⟨w,rfl⟩
  let C := below E (switched E r p τ) w
  let D := below E (switched E r p σ)
  have hc : C ∈ family E r p τ := ⟨w,rfl⟩
  let S := {x | C ⊆ D x}
  have hr : root ∈ S := fun l hl => ⟨hl.1,switched_root E r p root h σ l⟩
  have hs : S.Finite := h.1.subset (Set.subset_univ _)
  obtain ⟨f,ord⟩ := h.2.1
  obtain ⟨x,hx,hm⟩ := Finset.exists_min_image hs.toFinset f ⟨root,hs.mem_toFinset.mpr hr⟩
  have cx : C ⊆ D x := hs.mem_toFinset.mp hx
  refine ⟨x,Set.Subset.antisymm cx ?_⟩
  have lower (u : V) (a : switched E r p σ x u) : ¬ C ⊆ D u :=
    fun e => (hm u (hs.mem_toFinset.mpr e)).not_gt
      (ord _ _ (switched_sub E r p root h σ a))
  have step {l : V} (hl : l ∈ D x) (hn : ¬ leaf E x) :
      ∃ u, switched E r p σ x u ∧ l ∈ D u := by
    rcases hl.2.cases_head with he | ⟨u,a,q⟩
    · exact (hn (he.symm ▸ hl.1)).elim
    exact ⟨u,a,hl.1,q⟩
  intro l hl
  obtain ⟨s,ls,ps⟩ := anchor E r p root h w
  have sc : s ∈ C := ⟨ls,forced E r p τ ps⟩
  by_cases leafx : leaf E x
  · have only : ∀ t ∈ D x, x = t := by
      intro t ht
      rcases ht.2.cases_head with e | ⟨u,a,_⟩
      · exact e
      exact (leafx u (switched_sub E r p root h σ a)).elim
    exact ((only s (cx sc)).symm.trans (only l hl)) ▸ sc
  obtain ⟨u,a,su⟩ := step (cx sc) leafx
  obtain ⟨t,tc,tu⟩ := Set.not_subset.mp (lower u a)
  obtain ⟨v,b,tv⟩ := step (cx tc) leafx
  have ne : u ≠ v := by rintro rfl; exact tu tv
  obtain ⟨A,ha,B,hb,dis,ua,vb⟩ := sep x u v a b ne
  have ac : A ⊆ C := (nested E r p root h τ ha hc s (ua su) sc).resolve_right
    (fun q => Set.disjoint_left.mp dis (q tc) (vb tv))
  have bc : B ⊆ C := (nested E r p root h τ hb hc t (vb tv) tc).resolve_right
    (fun q => Set.disjoint_left.mp dis (ua su) (q sc))
  obtain ⟨d,e,ld⟩ := step hl leafx
  rcases two_children E r p root h (switched_sub E r p root h σ a)
    (switched_sub E r p root h σ b) ne d (switched_sub E r p root h σ e) with rfl|rfl
  · exact ac (ua ld)
  · exact bc (vb ld)

/-- The entire fibre of a displayed tree is defined by binary constraints on switches. -/
theorem fibre_test : meets (testPair E r p (family E r p τ)) σ ↔
    family E r p σ = family E r p τ := by
  constructor
  · intro ok
    have sub := realize E r p root h σ τ (test_separates E r p root h σ τ ok)
    refine Set.Subset.antisymm (realize E r p root h τ σ ?_) sub
    intro x u v a b ne
    obtain ⟨A,ha,B,hb,rest⟩ := own_separation E r p root h τ x u v a b ne
    exact ⟨A,sub ha,B,sub hb,rest⟩
  · intro eq
    rw [← eq]
    exact own_meets E r p root h σ

/-- One accepting switch vector per distinct tree, with a check using only
binary constraints and directed reachability. -/
theorem canonical_switchings [Fintype R] [LinearOrder R] :
    count E r p = Nat.card {s : R → Bool //
      canonical (testPair E r p (family E r p s)) s} := by
  exact canonical_count (family E r p) (fun s => testPair E r p (family E r p s))
    (fun s t => fibre_test E r p root h t s)

end TreeChildCount.Structural
