module

public import TreeCount.Geometry

/-! Reachability in the subdivided switched tree. -/

@[expose] public section

namespace TreeChildCount

/-- Node codes for the switched tree, allowing unary subdivisions.
In order, the summands encode leaves, component roots, spine vertices
and scaffold vertices. Only the codes satisfying live are used. -/
abbrev Node (V ι : Type*) := Label V ι ⊕ (V ⊕ ι) ⊕ (V × ℕ) ⊕ (V ⊕ ι)

variable {V ι : Type*}

/-- Leaf node. -/
abbrev tip (l : Label V ι) : Node V ι := .inl l

/-- Component root. -/
abbrev blockRoot (u : V ⊕ ι) : Node V ι := .inr (.inl u)

/-- The kth position on the spine, starting at zero. -/
abbrev cutNode (v : V) (k : ℕ) : Node V ι := .inr (.inr (.inl (v, k)))

/-- Scaffold node whose side child is component u. -/
abbrev forkNode (u : V ⊕ ι) : Node V ι := .inr (.inr (.inr u))

open Label

variable [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)

/-- Domain of the switched digraph. Every spine has one position per
item and a bottom. Right anchors and their roots exist only for private items. -/
def live (η : ι → Bool) : Node V ι → Prop
  | .inl l => present opt (owner opt η l)
  | .inr (.inl u) => present opt u
  | .inr (.inr (.inl (_, k))) => k ≤ Fintype.card ι
  | .inr (.inr (.inr u)) => present opt u

/-- Consecutive present indices in the order of the scaffold. -/
def adjacentBlock (u w : V ⊕ ι) : Prop :=
  let r := indexOf (V ⊕ ι)
  present opt u ∧ present opt w ∧ r u < r w ∧
    ¬ ∃ t, present opt t ∧ r u < r t ∧ r t < r w

/-- Arcs after choosing the incoming edges and contracting the reticulations.
The scaffold continues to the next component. Each spine runs through all
item positions, retaining unary subdivisions at unused positions. -/
def switchedArc (η : ι → Bool) (b : V → Bool) (x y : Node V ι) : Prop :=
  (∃ u w, adjacentBlock opt u w ∧ x = forkNode u ∧ y = forkNode w) ∨
  (∃ u, present opt u ∧ x = forkNode u ∧ y = blockRoot u) ∨
  (∃ v, x = blockRoot (.inl v) ∧ y = cutNode v 0) ∨
  (∃ v k, k < Fintype.card ι ∧ x = cutNode v k ∧ y = cutNode v (k+1)) ∨
  (∃ v, x = cutNode v (Fintype.card ι) ∧ y = tip (anchor (.inl v))) ∨
  (∃ j, present opt (.inr j) ∧ x = blockRoot (.inr j) ∧ y = tip (anchor (.inr j))) ∨
  (∃ v, x = (if b v then cutNode v (Fintype.card ι) else blockRoot (.inl v)) ∧
    y = tip (second v)) ∨
  (∃ j, x = (opt j (η j)).elim (blockRoot (.inr j))
    (fun v => cutNode v (indexOf ι j).val) ∧ y = tip (marker j))

/-- Distinct sets of leaves reachable from nodes of the switched digraph. -/
def pathClusters (η : ι → Bool) (b : V → Bool) : Set (Set (Label V ι)) :=
  {C | ∃ x, live opt η x ∧ C = {l | Relation.ReflTransGen (switchedArc opt η b) x (tip l)}}

private def below (η : ι → Bool) (b : V → Bool) : Node V ι → Set (Label V ι)
  | .inl l => {l}
  | .inr (.inl u) => owner opt η ⁻¹' {u}
  | .inr (.inr (.inl (v,k))) => spine opt η v (b v) k
  | .inr (.inr (.inr u)) =>
    owner opt η ⁻¹' {w | present opt w ∧ indexOf (V ⊕ ι) u ≤ indexOf (V ⊕ ι) w}

private theorem arc_mono (η : ι → Bool) (b : V → Bool) {x y : Node V ι}
    (e : switchedArc opt η b x y) : below opt η b y ⊆ below opt η b x := by
  intro l hl
  rcases e with ⟨u,w,h,rfl,rfl⟩ | ⟨u,h,rfl,rfl⟩ | ⟨v,rfl,rfl⟩ |
    ⟨v,k,_,rfl,rfl⟩ | ⟨v,rfl,rfl⟩ | ⟨j,_,rfl,rfl⟩ | ⟨v,rfl,rfl⟩ | ⟨j,rfl,rfl⟩
  · exact ⟨hl.1, h.2.2.1.le.trans hl.2⟩
  · change owner opt η l = u at hl
    subst u
    exact ⟨h, le_rfl⟩
  · change owner opt η l = .inl v
    rcases l with u | (w | j)
    · exact hl
    · exact congrArg Sum.inl hl.1
    · change opt j (η j) = some v ∧ _ at hl
      simp [owner, hl.1]
  · rcases l with u | (w | j)
    · exact hl
    · exact hl
    · exact ⟨hl.1, (Nat.le_succ _).trans hl.2⟩
  · obtain rfl := Set.mem_singleton_iff.mp hl
    rfl
  · obtain rfl := Set.mem_singleton_iff.mp hl
    rfl
  · obtain rfl := Set.mem_singleton_iff.mp hl
    split
    · exact ⟨rfl, by assumption⟩
    · rfl
  · obtain rfl := Set.mem_singleton_iff.mp hl
    cases hj : opt j (η j) with
    | none =>
      change owner opt η (marker j) = .inr j
      simp [owner, hj]
    | some v => exact ⟨hj, le_rfl⟩

private theorem path_mono (η : ι → Bool) (b : V → Bool) {x y : Node V ι}
    (p : Relation.ReflTransGen (switchedArc opt η b) x y) :
    below opt η b y ⊆ below opt η b x := by
  induction p with
  | refl => exact Set.Subset.rfl
  | tail _ e ih => exact Set.Subset.trans (arc_mono opt η b e) ih

private theorem along_spine (η : ι → Bool) (b : V → Bool) (v : V)
    {i k : ℕ} (h : i ≤ k) (hk : k ≤ Fintype.card ι) :
    Relation.ReflTransGen (switchedArc opt η b) (cutNode v i) (cutNode v k) := by
  induction k, h using Nat.le_induction with
  | base => exact .refl
  | succ k _ ih =>
    exact .tail (ih (Nat.le_of_succ_le hk))
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, k, hk, rfl, rfl⟩))))

private theorem along_scaffold (η : ι → Bool) (b : V → Bool) (u w : V ⊕ ι)
    (hu : present opt u) (hw : present opt w)
    (hle : indexOf (V ⊕ ι) u ≤ indexOf (V ⊕ ι) w) :
    Relation.ReflTransGen (switchedArc opt η b) (forkNode u) (forkNode w) := by
  let r := indexOf (V ⊕ ι)
  rcases lt_or_eq_of_le hle with h | h
  · by_cases hi : ∃ t, present opt t ∧ r u < r t ∧ r t < r w
    · obtain ⟨t, ht, h₁, h₂⟩ := hi
      exact .trans (along_scaffold η b u t hu ht h₁.le)
        (along_scaffold η b t w ht hw h₂.le)
    · exact .single (Or.inl ⟨u, w, ⟨hu, hw, h, hi⟩, rfl, rfl⟩)
  · obtain rfl := r.injective h
    exact .refl
termination_by (indexOf (V ⊕ ι) w).val - (indexOf (V ⊕ ι) u).val
decreasing_by all_goals unfold r at *; omega

private theorem from_spine (η : ι → Bool) (b : V → Bool)
    (v : V) (k : ℕ) (hk : k ≤ Fintype.card ι) (l : Label V ι)
    (hl : l ∈ spine opt η v (b v) k) :
    Relation.ReflTransGen (switchedArc opt η b) (cutNode v k) (tip l) := by
  rcases l with u | (w | j)
  · change u = .inl v at hl
    subst u
    refine .tail (along_spine opt η b v hk le_rfl) ?_
    right; right; right; right; left
    exact ⟨v, rfl, rfl⟩
  · change w = v ∧ b v = true at hl
    obtain ⟨rfl, hb⟩ := hl
    refine .tail (along_spine opt η b w hk le_rfl) ?_
    right; right; right; right; right; right; left
    exact ⟨w, by simp [hb], rfl⟩
  · change opt j (η j) = some v ∧ k ≤ (indexOf ι j).val at hl
    refine .tail (along_spine opt η b v hl.2 (indexOf ι j).isLt.le) ?_
    right; right; right; right; right; right; right
    exact ⟨j, by simp [hl.1], rfl⟩

private theorem from_block (η : ι → Bool) (b : V → Bool)
    (l : Label V ι) (hl : present opt (owner opt η l)) :
    Relation.ReflTransGen (switchedArc opt η b) (blockRoot (owner opt η l)) (tip l) := by
  have enter (v : V) : switchedArc opt η b (blockRoot (.inl v)) (cutNode v 0) :=
    Or.inr (Or.inr (Or.inl ⟨v, rfl, rfl⟩))
  rcases l with (v | j) | (v | j)
  · exact .head (enter v) (from_spine opt η b v 0 (Nat.zero_le _) _ rfl)
  · apply Relation.ReflTransGen.single
    right; right; right; right; right; left
    exact ⟨j, hl, rfl, rfl⟩
  · cases hb : b v with
    | false =>
      apply Relation.ReflTransGen.single
      right; right; right; right; right; right; left
      exact ⟨v, by simp [hb, owner], rfl⟩
    | true => exact .head (enter v) (from_spine opt η b v 0 (Nat.zero_le _) _ ⟨rfl, hb⟩)
  · simp only [owner]
    cases hj : opt j (η j) with
    | none =>
      apply Relation.ReflTransGen.single
      right; right; right; right; right; right; right
      exact ⟨j, by rw [hj]; rfl, rfl⟩
    | some v =>
      exact .head (enter v) (from_spine opt η b v 0 (Nat.zero_le _) _ ⟨hj, Nat.zero_le _⟩)

private theorem paths_below (η : ι → Bool) (b : V → Bool) (x : Node V ι)
    (hx : live opt η x) :
    {l | Relation.ReflTransGen (switchedArc opt η b) x (tip l)} = below opt η b x := by
  ext l
  constructor
  · intro p
    exact path_mono opt η b p (show l ∈ below opt η b (tip l) from rfl)
  intro h
  rcases x with t | (u | (⟨v,k⟩ | u))
  · change l = t at h
    subst t
    exact Relation.ReflTransGen.refl
  · change owner opt η l = u at h
    subst u
    exact from_block opt η b l hx
  · exact from_spine opt η b v k hx l h
  · have p := along_scaffold opt η b u (owner opt η l) hx h.1 h.2
    have q : switchedArc opt η b (forkNode (owner opt η l)) (blockRoot (owner opt η l)) :=
      Or.inr (Or.inl ⟨_, h.1, rfl, rfl⟩)
    exact (p.tail q).trans (from_block opt η b l h.1)

omit [Fintype V] in
private theorem clamp_spine (η : ι → Bool) (b : V → Bool) (v : V) (k : ℕ) :
    spine opt η v (b v) k = spine opt η v (b v) (min k (Fintype.card ι)) := by
  ext l
  rcases l with u | (w | j)
  · rfl
  · rfl
  · change (opt j (η j) = some v ∧ k ≤ (indexOf ι j).val) ↔
      (opt j (η j) = some v ∧ min k (Fintype.card ι) ≤ (indexOf ι j).val)
    rw [min_le_iff, or_iff_left (not_le.mpr (indexOf ι j).isLt)]

/-- The cluster formula is exactly the family of reachable leaf sets in the
switched graph with unary subdivisions. -/
theorem reach_clusters (η : ι → Bool) (b : V → Bool) :
    pathClusters opt η b = clusters opt η b := by
  ext C
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [paths_below opt η b x hx]
    rcases x with t | (u | (⟨v,k⟩ | u))
    · exact Or.inl ⟨t, hx, rfl⟩
    · exact Or.inr (Or.inl ⟨{u}, ⟨u, hx, Or.inl rfl⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨v, k, rfl⟩)
    · exact Or.inr (Or.inl ⟨_, ⟨u, hx, Or.inr rfl⟩, rfl⟩)
  · rintro (⟨l,h,rfl⟩ | ⟨S,⟨u,h,hS⟩,rfl⟩ | ⟨v,k,rfl⟩)
    · exact ⟨tip l, h, (paths_below opt η b (tip l) h).symm⟩
    · rcases hS with rfl | rfl
      · exact ⟨blockRoot u, h, (paths_below opt η b (blockRoot u) h).symm⟩
      · exact ⟨forkNode u, h, (paths_below opt η b (forkNode u) h).symm⟩
    · let x : Node V ι := cutNode v (min k (Fintype.card ι))
      have hx : live opt η x := min_le_right _ _
      exact ⟨x, hx, (clamp_spine opt η b v k).trans (paths_below opt η b x hx).symm⟩

end TreeChildCount
