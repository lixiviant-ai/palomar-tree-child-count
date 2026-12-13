module
public import TreeCount.Separation

@[expose] public section
namespace TreeChildCount.Structural
open Relation

variable {V R : Type*} (E : V → V → Prop) (r : R → V) (p : R → Bool → V)
    (root : V) (h : BinaryTC E r p root) (σ τ : R → Bool)

private def near (x : V) : Set V :=
  {l | ∃ i, l ∈ below E (oneArc E r p i (bitAt σ i)) x}

private theorem visible {x l : V} (hl : leaf E l)
    (q : ReflTransGen (ordinary E r) x l) (i : Option R) :
    l ∈ below E (oneArc E r p i (bitAt σ i)) x := by
  refine ⟨hl,?_⟩
  clear hl
  induction q with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih (.inl e)

include h

private theorem side (ok : meets (testPair E r p (family E r p τ)) σ)
    {x u v : V} (a : switched E r p σ x u) (b : switched E r p σ x v) (ne : u ≠ v)
    {s t : V} (hs : leaf E s) (ps : ReflTransGen (ordinary E r) u s)
    (ht : leaf E t) (pt : ReflTransGen (ordinary E r) v t) :
    ∃ C ∈ family E r p τ, s ∈ C ∧ t ∉ C ∧ near E r p σ u ⊆ C := by
  classical
  obtain ⟨i,hi,hj⟩ := split_part E r p root h σ a b ne
  let S := {w | s ∈ below E (switched E r p τ) w ∧ t ∉ below E (switched E r p τ) w}
  have aux (j : Option R) : ∃ w ∈ S,
      below E (oneArc E r p j (bitAt σ j)) u ⊆ below E (switched E r p τ) w := by
    obtain ⟨_,⟨w,rfl⟩,B,_,hd,ha,hb⟩ := ok i j x u v hi hj ne
    exact ⟨w,⟨ha (visible E r p σ hs ps j),fun e =>
      Set.disjoint_left.mp hd e (hb (visible E r p σ ht pt j))⟩,ha⟩
  obtain ⟨z,hz,_⟩ := aux none
  have hf : S.Finite := h.1.subset (Set.subset_univ _)
  obtain ⟨f,ord⟩ := h.2.1
  obtain ⟨w,hw,hm⟩ := Finset.exists_max_image hf.toFinset f ⟨z,hf.mem_toFinset.mpr hz⟩
  have hw' : w ∈ S := hf.mem_toFinset.mp hw
  refine ⟨_,⟨w,rfl⟩,hw'.1,hw'.2,?_⟩
  rintro l ⟨j,hl⟩
  obtain ⟨y,hy,sub⟩ := aux j
  rcases comparable E r p root h τ hw'.1.2 hy.1.2 with q | q
  · exact mono_below E q (sub hl)
  rcases (path_sub E r p root h τ q).cases_head with he | ⟨d,ed,pd⟩
  · subst y; exact sub hl
  have dec : ∀ a b, ReflTransGen E a b → f b ≤ f a := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | tail _ e ih => exact (ord _ _ e).le.trans ih
  exact ((hm y (hf.mem_toFinset.mpr hy)).not_gt ((dec d w pd).trans_lt (ord _ _ ed))).elim

private theorem near_cover (ok : meets (testPair E r p (family E r p τ)) σ)
    {x u v : V} (a : switched E r p σ x u) (b : switched E r p σ x v) (ne : u ≠ v) :
    ∃ A ∈ family E r p τ, ∃ B ∈ family E r p τ, Disjoint A B ∧
      near E r p σ u ⊆ A ∧ near E r p σ v ⊆ B := by
  obtain ⟨s,hs,ps⟩ := anchor E r p root h u
  obtain ⟨t,ht,pt⟩ := anchor E r p root h v
  obtain ⟨A,ha,sa,ta,hu⟩ := side E r p root h σ τ ok a b ne hs ps ht pt
  obtain ⟨B,hb,tb,sb,hv⟩ := side E r p root h σ τ ok b a ne.symm ht pt hs ps
  refine ⟨A,ha,B,hb,Set.disjoint_left.mpr ?_,hu,hv⟩
  intro l la lb
  rcases nested E r p root h τ ha hb l la lb with s' | t'
  · exact sb (s' sa)
  · exact ta (t' tb)

private theorem close_side (ok : meets (testPair E r p (family E r p τ)) σ)
    (x : V) : ∀ C ∈ family E r p τ, near E r p σ x ⊆ C →
      below E (switched E r p σ) x ⊆ C := by
  obtain ⟨f,ord⟩ := h.2.1
  induction x using WellFounded.induction (measure f).wf with
  | h x ih =>
    intro C hc hs l hl
    rcases hl.2.cases_head with he | ⟨u,a,q⟩
    · exact hs ⟨none,hl.1,he ▸ ReflTransGen.refl⟩
    have eu := switched_sub E r p root h σ a
    apply ih u (ord _ _ eu) C hc _ ⟨hl.1,q⟩
    by_cases ho : u ∉ Set.range r
    · rintro k ⟨j,hk,pk⟩
      exact hs ⟨j,hk,.head (.inl ⟨eu,ho⟩) pk⟩
    obtain ⟨v,ev⟩ := h.2.2.2.2.2.2.2.2.2 x (fun hf => hf u eu)
    have ne : u ≠ v := by rintro rfl; exact ho ev.2
    obtain ⟨A,ha,B,_,hd,hu,hv⟩ := near_cover E r p root h σ τ ok a (.inl ev) ne
    obtain ⟨s,ls,ps⟩ := anchor E r p root h u
    obtain ⟨t,lt,pt⟩ := anchor E r p root h v
    obtain ⟨i,hi⟩ := part E r p σ a
    have sa := visible E r p σ ls ps i
    have tb := visible E r p σ lt pt i
    have sc : s ∈ C := hs ⟨i,ls,.head hi sa.2⟩
    have tc : t ∈ C := hs ⟨i,lt,.head (.inl ev) tb.2⟩
    rcases nested E r p root h τ ha hc s (hu ⟨i,sa⟩) sc with ac|ca
    · exact hu.trans ac
    · exact (Set.disjoint_left.mp hd (ca tc) (hv ⟨i,tb⟩)).elim

theorem test_separates (ok : meets (testPair E r p (family E r p τ)) σ) :
    separated E r p σ (family E r p τ) := by
  intro x u v a b ne
  obtain ⟨A,ha,B,hb,d,hu,hv⟩ := near_cover E r p root h σ τ ok a b ne
  exact ⟨A,ha,B,hb,d,close_side E r p root h σ τ ok u A ha hu,
    close_side E r p root h σ τ ok v B hb hv⟩

end TreeChildCount.Structural
