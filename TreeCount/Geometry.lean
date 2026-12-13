module

public import TreeCount.Index

/-! Cluster sets of the switched caterpillar construction. -/

@[expose] public section

namespace TreeChildCount

/-- Each component has a permanent anchor. The other leaves are the local
second leaves and the mobile item markers. Only private items have a right anchor. -/
abbrev Label (V ι : Type*) := (V ⊕ ι) ⊕ (V ⊕ ι)

variable {V ι : Type*}

/-- Permanent leaf of a component. -/
abbrev Label.anchor (u : V ⊕ ι) : Label V ι := .inl u

/-- Local leaf with a choice of two positions. -/
abbrev Label.second (v : V) : Label V ι := .inr (.inl v)

/-- Item leaf with a choice of two components. -/
abbrev Label.marker (j : ι) : Label V ι := .inr (.inr j)

open Label

/-- Left indices name vertex components. A right index names the private
component of an item with an outside option. -/
def present (opt : ι → Bool → Option V) : V ⊕ ι → Prop
  | .inl _ => True
  | .inr j => ∃ t, opt j t = none

/-- Component containing a leaf after the marker switches have been fixed. -/
def owner (opt : ι → Bool → Option V) (η : ι → Bool) : Label V ι → V ⊕ ι
  | .inl u => u
  | .inr (.inl v) => .inl v
  | .inr (.inr j) => (opt j (η j)).elim (.inr j) Sum.inl

/-- The component roots and the tails of the ordered binary scaffold.
The fixed enumeration is restricted to the components actually present. -/
def scaffold [Fintype V] [Fintype ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)
    (S : Set (V ⊕ ι)) : Prop :=
  ∃ u, present opt u ∧ (S = {u} ∨
    S = {w | present opt w ∧ indexOf (V ⊕ ι) u ≤ indexOf (V ⊕ ι) w})

/-- Leaves below a cut in the spine of component v. A true local bit
attaches the second leaf at the bottom. Cut zero includes all its markers,
and cut card(ι) excludes them all. -/
def spine [Fintype ι] [Indexed ι] (opt : ι → Bool → Option V) (η : ι → Bool)
    (v : V) (down : Bool) (k : ℕ) : Set (Label V ι) :=
  {l | match l with
    | .inl u => u = .inl v
    | .inr (.inl w) => w = v ∧ down = true
    | .inr (.inr j) => opt j (η j) = some v ∧ k ≤ (indexOf ι j).val}

/-- Distinct descendant leaf sets. They come from single leaves, whole components
under the scaffold, and spine cuts, including cuts that duplicate another cluster. -/
def clusters [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)
    (η : ι → Bool) (b : V → Bool) : Set (Set (Label V ι)) :=
  {C | (∃ l, present opt (owner opt η l) ∧ C = {l}) ∨
    (∃ S, scaffold opt S ∧ C = owner opt η ⁻¹' S) ∨
    (∃ v k, C = spine opt η v (b v) k)}

variable [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)

omit [Fintype V] [Fintype ι] in
private theorem mark_owner (η : ι → Bool) (j : ι) (v : V) :
    owner opt η (marker j) = .inl v ↔ opt j (η j) = some v := by
  cases h : opt j (η j) <;> simp [owner, h]

private theorem carries_anchor (η : ι → Bool) (b : V → Bool)
    (v : V) (j : ι) {C : Set (Label V ι)} (hc : C ∈ clusters opt η b)
    (ha : anchor (.inl v) ∈ C) (hz : marker j ∈ C) :
    anchor (owner opt η (marker j)) ∈ C := by
  rcases hc with ⟨l, _, rfl⟩ | ⟨S, _, rfl⟩ | ⟨w, k, rfl⟩
  · obtain rfl := Set.mem_singleton_iff.mp ha
    simp [marker, anchor] at hz
  · exact hz
  · change owner opt η (marker j) = .inl w
    exact (mark_owner opt η j w).mpr hz.1

private theorem read_mark (η ξ : ι → Bool) (b c : V → Bool)
    (he : clusters opt η b = clusters opt ξ c) (j : ι) (v : V)
    (hj : opt j (η j) = some v) : opt j (ξ j) = some v := by
  have hc : (owner opt η ⁻¹' {Sum.inl v}) ∈ clusters opt ξ c := by
    rw [← he]
    exact Or.inr (Or.inl ⟨_, ⟨.inl v, True.intro, Or.inl rfl⟩, rfl⟩)
  exact (mark_owner opt ξ j v).mp
    (carries_anchor opt ξ c v j hc rfl ((mark_owner opt η j v).mpr hj))

private theorem read_local (η : ι → Bool) (b c : V → Bool)
    (he : clusters opt η b = clusters opt η c) (j : ι) (v : V)
    (hj : opt j (η j) = some v) (hd : c v = true) : b v = true := by
  have hc : spine opt η v (b v) 0 ∈ clusters opt η c := by
    rw [← he]
    exact Or.inr (Or.inr ⟨v, 0, rfl⟩)
  have ha : anchor (.inl v) ∈ spine opt η v (b v) 0 := rfl
  have hz : marker j ∈ spine opt η v (b v) 0 := ⟨hj, Nat.zero_le _⟩
  suffices hs : second v ∈ spine opt η v (b v) 0 from hs.2
  rcases hc with ⟨l, _, hl⟩ | ⟨S, _, hS⟩ | ⟨w, k, hk⟩
  · rw [hl] at ha hz
    obtain rfl := Set.mem_singleton_iff.mp ha
    simp [marker, anchor] at hz
  · rw [hS] at ha ⊢
    exact ha
  · rw [hk] at ha ⊢
    have hv : v = w := Sum.inl.inj ha
    subst w
    exact ⟨rfl, hd⟩

private theorem transfer (η : ι → Bool) (b c : V → Bool)
    (hb : ∀ v, (∃ j, opt j (η j) = some v) → b v = c v) :
    clusters opt η b ⊆ clusters opt η c := by
  rintro C (hs | ht | ⟨v, k, rfl⟩)
  · exact Or.inl hs
  · exact Or.inr (Or.inl ht)
  by_cases hv : ∃ j, opt j (η j) = some v
  · rw [hb v hv]
    exact Or.inr (Or.inr ⟨v, k, rfl⟩)
  have hnone : ∀ j, opt j (η j) ≠ some v := fun j hj => hv ⟨j, hj⟩
  cases b v with
  | false =>
    refine Or.inl ⟨anchor (.inl v), True.intro, ?_⟩
    ext l
    rcases l with u | (w | j)
    · simp [spine, anchor]
    · simp [spine, anchor]
    · simp [spine, anchor, hnone j]
  | true =>
    refine Or.inr (Or.inl ⟨{Sum.inl v}, ⟨.inl v, True.intro, Or.inl rfl⟩, ?_⟩)
    ext l
    rcases l with u | (w | j)
    · simp [spine, owner]
    · simp [spine, owner]
    · change (opt j (η j) = some v ∧ k ≤ (indexOf ι j).val) ↔ owner opt η (marker j) = .inl v
      rw [mark_owner]
      simp [hnone j]

/-- Two switchings display the same cluster set exactly when their item
choices coincide and their local bits agree at every occupied vertex. -/
theorem clusters_eq_iff [DecidableEq V] (h : ∀ j, opt j false ≠ opt j true)
    (η ξ : ι → Bool) (b c : V → Bool) :
    clusters opt η b = clusters opt ξ c ↔
      η = ξ ∧ ∀ v ∈ occupied opt η, b v = c v := by
  constructor
  · intro he
    have heq : η = ξ := by
      funext j
      have hj : opt j (η j) = opt j (ξ j) := by
        cases h₁ : opt j (η j) with
        | some v => exact (read_mark opt η ξ b c he j v h₁).symm
        | none =>
          cases h₂ : opt j (ξ j) with
          | none => rfl
          | some v => exact h₁.symm.trans (read_mark opt ξ η c b he.symm j v h₂)
      generalize η j = x, ξ j = y at hj ⊢
      cases x <;> cases y <;> first | rfl | exact (h j hj).elim | exact (h j hj.symm).elim
    subst ξ
    refine ⟨rfl, ?_⟩
    intro v hv
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hv).2
    exact Bool.eq_iff_iff.mpr ⟨read_local opt η c b he.symm j v hj,
      read_local opt η b c he j v hj⟩
  · rintro ⟨rfl, hb⟩
    have hbc : ∀ v, (∃ j, opt j (η j) = some v) → b v = c v :=
      fun v hv => hb v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    exact Set.Subset.antisymm (transfer opt η b c hbc)
      (transfer opt η c b fun v hv => (hbc v hv).symm)

end TreeChildCount
