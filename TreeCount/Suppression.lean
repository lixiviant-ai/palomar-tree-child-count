module
public import TreeCount.Model

@[expose] public section
namespace TreeChildCount
open Relation

/-- Keep all tips and all vertices with at least two surviving children. -/
def kept {V ι : Type*} (R : Extended V ι → Extended V ι → Prop) (x : Extended V ι) : Prop :=
  (∃ l, x = .inl (tip l)) ∨ ∃ y z, R x y ∧ R x z ∧ y ≠ z

/-- Join successive kept vertices by bypassing a chain of discarded nodes. -/
def compressed {α : Type*} (R : α → α → Prop) (K : α → Prop) (x y : α) : Prop :=
  K x ∧ K y ∧ ∃ w, R x w ∧ ReflTransGen (fun u v => ¬ K u ∧ R u v) w y

variable {V ι : Type*} [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)

/-- Descendant sets computed on the switched graph after unary suppression. -/
def reducedClusters (η : ι → Bool) (b : V → Bool) : Set (Set (Label V ι)) :=
  let R := retainedArc opt η b
  {C | ∃ x, fullLive opt x ∧ kept R x ∧
    C = {l | ReflTransGen (compressed R (kept R)) x (.inl (tip l))}}

/-- Distinct families of clusters of the suppressed switchings. -/
noncomputable def reducedCount : ℕ :=
  Nat.card (Set.range (fun p : (ι → Bool) × (V → Bool) => reducedClusters opt p.1 p.2))

private theorem paths {α : Type*} {R : α → α → Prop} {K : α → Prop} {x y : α}
    (hx : K x) (hy : K y) :
    ReflTransGen (compressed R K) x y ↔ ReflTransGen R x y := by
  constructor
  · intro p
    clear hy
    induction p with
    | refl => exact .refl
    | tail _ e ih =>
      obtain ⟨_,hy2,w,hw,hp⟩ := e
      apply (ReflTransGen.tail ih hw).trans
      clear ih hw hy2
      induction hp with
      | refl => exact .refl
      | tail _ h h' => exact .tail h' h.2
  · intro p
    have aux : ∀ z, ReflTransGen R x z → ∃ a, K a ∧ ReflTransGen (compressed R K) x a ∧
        (z = a ∨ ∃ w, R a w ∧ ReflTransGen (fun u v => ¬ K u ∧ R u v) w z) := by
      intro z hz
      induction hz with
      | refl => exact ⟨x,hx,.refl,.inl rfl⟩
      | @tail u v _ e ih =>
        obtain ⟨a,ha,pa,h⟩ := ih
        rcases h with rfl | ⟨w,hw,pw⟩
        · exact ⟨_,ha,pa,.inr ⟨_,e,.refl⟩⟩
        by_cases hu : K u
        · exact ⟨u,hu,.tail pa ⟨ha,hu,w,hw,pw⟩,.inr ⟨_,e,.refl⟩⟩
        · exact ⟨a,ha,pa,.inr ⟨w,hw,.tail pw ⟨hu,e⟩⟩⟩
    obtain ⟨a,ha,pa,h⟩ := aux y p
    rcases h with rfl | hw
    · exact pa
    · exact .tail pa ⟨ha,hy,hw⟩

private theorem same_below (η : ι → Bool) (b : V → Bool) (x : Extended V ι)
    (hx : fullLive opt x) (hn : ¬ kept (retainedArc opt η b) x) :
    ∃ y, fullLive opt y ∧ layer x < layer y ∧
      {l | ReflTransGen (retainedArc opt η b) x (.inl (tip l))} =
      {l | ReflTransGen (retainedArc opt η b) y (.inl (tip l))} := by
  have ht : ∀ l, x ≠ .inl (tip l) := fun l h => hn (.inl ⟨l,h⟩)
  obtain ⟨y,hf,hs⟩ := fixed_child opt x hx ht
  have ho := arc_order opt _ _ hf
  refine ⟨_,ho.2.1,ho.2.2,?_⟩
  ext l
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hp
    rcases hp.cases_head with h | ⟨z,hz,pz⟩
    · exact (ht l h).elim
    have he : z = .inl y := by
      by_contra h
      exact hn (.inr ⟨z,_,hz,hs η b,h⟩)
    subst z
    exact pz
  · exact fun p => .head (hs η b) p

/-- Removing every unary vertex of a switching preserves its cluster family. -/
theorem suppression (η : ι → Bool) (b : V → Bool) :
    reducedClusters opt η b = retainedClusters opt η b := by
  classical
  let R := retainedArc opt η b
  let below (x : Extended V ι) := {l | ReflTransGen R x (.inl (tip l))}
  have eq (x : Extended V ι) (hk : kept R x) :
      {l | ReflTransGen (compressed R (kept R)) x (.inl (tip l))} = below x := by
    ext l
    exact paths hk (.inl ⟨l,rfl⟩)
  ext C
  constructor
  · rintro ⟨x,hx,hk,rfl⟩
    exact ⟨x,hx,eq x hk⟩
  · rintro ⟨x,hx,rfl⟩
    let S := {y | fullLive opt y ∧ below x = below y}
    have hs : S.Finite := (finite_network opt).subset (fun _ h => h.1)
    obtain ⟨y,hmem,hmax⟩ := Finset.exists_max_image hs.toFinset layer
      ⟨x,hs.mem_toFinset.mpr ⟨hx,rfl⟩⟩
    have hy : y ∈ S := hs.mem_toFinset.mp hmem
    have hm : ∀ z ∈ S, layer z ≤ layer y := fun z hz => hmax z (hs.mem_toFinset.mpr hz)
    have hk : kept R y := by
      by_contra hn
      obtain ⟨z,hz,lt,he⟩ := same_below opt η b y hy.1 hn
      exact (hm z ⟨hz,hy.2.trans he⟩).not_gt lt
    exact ⟨y,hy.1,hk,hy.2.trans (eq y hk).symm⟩

/-- The same single answer on suppressed switchings gives the total and all coefficients. -/
theorem reduced_recovery {W : Type*} [Fintype W] [LinearOrder W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    let D := reducedCount (route G)
    let m := Fintype.card W
    D ≤ 2 ^ (m + m ^ 2) ∧
    shift m G.edgeFinset.card D = independentCount G ∧
    ∀ k ≤ m, sizeDigit m G.edgeFinset.card D k = independentSize G k := by
  have h : reducedCount (route G) = treeCount (route G) := by
    unfold reducedCount treeCount
    simp only [suppression]
  simp only [h]
  exact recover_from_deletions G

end TreeChildCount
