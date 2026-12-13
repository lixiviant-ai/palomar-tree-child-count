module

public import TreeCount.Reach

/-! Choosing incoming arcs and contracting leaf reticulations. -/

@[expose] public section

namespace TreeChildCount

/-- Original nodes together with one reticulation for each second leaf
and each item marker. The latter two kinds are indexed by V and ι. -/
abbrev Extended (V ι : Type*) := Node V ι ⊕ (V ⊕ ι)

variable {V ι : Type*}

open Label

/-- Parent of reticulation k at its input t. The local switch selects the
component root or the bottom of the spine. The item switch selects the
item position on the chosen spine or the private component root. -/
noncomputable def parentNode [Fintype ι] [Indexed ι] (opt : ι → Bool → Option V)
    (k : V ⊕ ι) (t : Bool) : Node V ι :=
  match k with
  | .inl v => if t then cutNode v (Fintype.card ι) else blockRoot (.inl v)
  | .inr j => (opt j t).elim (blockRoot (.inr j))
      (fun v => cutNode v (indexOf ι j).val)

variable [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)

/-- Static vertex set, including the reticulations and unary subdivisions. -/
def fullLive : Extended V ι → Prop
  | .inl (.inl (.inl u)) => present opt u
  | .inl (.inl (.inr _)) => True
  | .inl (.inr (.inl u)) => present opt u
  | .inl (.inr (.inr (.inl (_, k)))) => k ≤ Fintype.card ι
  | .inl (.inr (.inr (.inr u))) => present opt u
  | .inr _ => True

/-- Fixed arcs between ordinary nodes, before attaching the reticulations. -/
def backbone (x y : Node V ι) : Prop :=
  (∃ u w, adjacentBlock opt u w ∧ x = forkNode u ∧ y = forkNode w) ∨
  (∃ u, present opt u ∧ x = forkNode u ∧ y = blockRoot u) ∨
  (∃ v, x = blockRoot (.inl v) ∧ y = cutNode v 0) ∨
  (∃ v k, k < Fintype.card ι ∧ x = cutNode v k ∧ y = cutNode v (k+1)) ∨
  (∃ v, x = cutNode v (Fintype.card ι) ∧ y = tip (anchor (.inl v))) ∨
  (∃ j, present opt (.inr j) ∧ x = blockRoot (.inr j) ∧ y = tip (anchor (.inr j)))

/-- Network arcs with a predicate specifying which inputs to keep.
A reticulation has a single outgoing arc to its own leaf. -/
def arcsWith (keep : V ⊕ ι → Bool → Prop) : Extended V ι → Extended V ι → Prop
  | .inl x, .inl y => backbone opt x y
  | .inl x, .inr k => ∃ t, keep k t ∧ x = parentNode opt k t
  | .inr k, .inl y => y = tip (.inr k)
  | .inr _, .inr _ => False

/-- The unswitched subdivided network includes both inputs at every reticulation. -/
def fullArc : Extended V ι → Extended V ι → Prop := arcsWith opt fun _ _ => True

/-- Retain just the selected input at each reticulation. -/
def retainedArc (η : ι → Bool) (b : V → Bool) : Extended V ι → Extended V ι → Prop :=
  arcsWith opt fun k t => t = Sum.elim b η k

/-- Distinct descendant leaf sets after deleting the unchosen inputs,
with every reticulation still present. -/
def retainedClusters (η : ι → Bool) (b : V → Bool) : Set (Set (Label V ι)) :=
  {C | ∃ x, fullLive opt x ∧
    C = {l | Relation.ReflTransGen (retainedArc opt η b) x (.inl (tip l))}}

/-- Every retained arc belongs to the original subdivided network. -/
theorem retained_subgraph (η : ι → Bool) (b : V → Bool) {x y : Extended V ι} :
    retainedArc opt η b x y → fullArc opt x y := by
  cases x <;> cases y <;> try exact id
  rintro ⟨t, _, ht⟩
  exact ⟨t, True.intro, ht⟩

private def project : Extended V ι → Node V ι
  | .inl x => x
  | .inr k => tip (.inr k)

omit [Fintype V] in
omit [Indexed ι] in
private theorem mobile_live (η : ι → Bool) (k : V ⊕ ι) :
    live opt η (tip (.inr k)) := by
  cases k with
  | inl v => exact True.intro
  | inr j =>
    change present opt ((opt j (η j)).elim (.inr j) Sum.inl)
    cases hj : opt j (η j) with
    | none => exact ⟨η j, hj⟩
    | some v => exact True.intro

omit [Fintype V] in
omit [Indexed ι] in
private theorem ordinary_live (η : ι → Bool) (x : Node V ι) :
    fullLive opt (.inl x) ↔ live opt η x := by
  rcases x with (u | k) | (u | (⟨v,i⟩ | u))
  · rfl
  · exact iff_of_true True.intro (mobile_live opt η k)
  · rfl
  · rfl
  · rfl

private theorem arc_split (η : ι → Bool) (b : V → Bool) (x y : Node V ι) :
    switchedArc opt η b x y ↔ backbone opt x y ∨
      ∃ k, x = parentNode opt k (Sum.elim b η k) ∧ y = tip (.inr k) := by
  have hs : (∃ k, x = parentNode opt k (Sum.elim b η k) ∧ y = tip (.inr k)) ↔
      (∃ v, x = (if b v then cutNode v (Fintype.card ι) else blockRoot (.inl v)) ∧
        y = tip (second v)) ∨
      (∃ j, x = (opt j (η j)).elim (blockRoot (.inr j))
        (fun v => cutNode v (indexOf ι j).val) ∧ y = tip (marker j)) := by
    constructor
    · rintro ⟨v | j, h⟩
      · exact Or.inl ⟨v, h⟩
      · exact Or.inr ⟨j, h⟩
    · rintro (⟨v, h⟩ | ⟨j, h⟩)
      · exact ⟨.inl v, h⟩
      · exact ⟨.inr j, h⟩
  rw [hs]
  simp only [backbone, switchedArc, or_assoc]

private theorem project_arc (η : ι → Bool) (b : V → Bool)
    {x y : Extended V ι} (h : retainedArc opt η b x y) :
    Relation.ReflTransGen (switchedArc opt η b) (project x) (project y) := by
  rcases x with x | k <;> rcases y with y | j
  · exact .single ((arc_split opt η b x y).mpr (Or.inl h))
  · obtain ⟨t, rfl, ht⟩ := h
    exact .single ((arc_split opt η b x _).mpr (Or.inr ⟨j, ht, rfl⟩))
  · change y = tip (.inr k) at h
    subst y
    exact .refl
  · exact False.elim h

private theorem expand_arc (η : ι → Bool) (b : V → Bool)
    {x y : Node V ι} (h : switchedArc opt η b x y) :
    Relation.ReflTransGen (retainedArc opt η b) (.inl x) (.inl y) := by
  rcases (arc_split opt η b x y).mp h with he | ⟨k, hx, hy⟩
  · exact .single he
  · have ha : retainedArc opt η b (.inl x) (.inr k) := ⟨_, rfl, hx⟩
    exact .tail (.single ha) hy

private theorem project_path (η : ι → Bool) (b : V → Bool) {x y : Extended V ι}
    (h : Relation.ReflTransGen (retainedArc opt η b) x y) :
    Relation.ReflTransGen (switchedArc opt η b) (project x) (project y) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.trans (project_arc opt η b e)

private theorem expand_path (η : ι → Bool) (b : V → Bool) {x y : Node V ι}
    (h : Relation.ReflTransGen (switchedArc opt η b) x y) :
    Relation.ReflTransGen (retainedArc opt η b) (.inl x) (.inl y) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.trans (expand_arc opt η b e)

private theorem project_cluster (η : ι → Bool) (b : V → Bool) (x : Extended V ι) :
    {l | Relation.ReflTransGen (retainedArc opt η b) x (.inl (tip l))} =
      {l | Relation.ReflTransGen (switchedArc opt η b) (project x) (tip l)} := by
  ext l
  constructor
  · intro h
    exact project_path opt η b (y := .inl (tip l)) h
  intro h
  have hs : Relation.ReflTransGen (retainedArc opt η b) x (.inl (project x)) := by
    cases x with
    | inl u => exact .refl
    | inr k => exact .single rfl
  exact hs.trans (expand_path opt η b h)

/-- Deleting the unchosen inputs in the subdivided network gives exactly
the same descendant leaf sets as contracting the remaining reticulations. -/
theorem deletion_clusters (η : ι → Bool) (b : V → Bool) :
    retainedClusters opt η b = pathClusters opt η b := by
  ext C
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨project x, ?_, project_cluster opt η b x⟩
    cases x with
    | inl u => exact (ordinary_live opt η u).mp hx
    | inr k => exact mobile_live opt η k
  · rintro ⟨x, hx, rfl⟩
    exact ⟨.inl x, (ordinary_live opt η x).mpr hx, (project_cluster opt η b (.inl x)).symm⟩

end TreeChildCount
