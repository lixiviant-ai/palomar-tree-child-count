module

public import TreeCount.Basic

/-!
# A uniformly padded graph

Index the marker slots at each vertex by *all* vertices, including itself.
For an edge, identify its two opposite slots as the two choices on one item.
Keep every other slot separate and supply it with a private alternative.
-/

@[expose] public section

open Finset

namespace TreeChildCount

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Increasing edges and ordered nonedges (including the diagonal). -/
abbrev Item := {p : V × V // ¬ G.Adj p.1 p.2 ∨ p.1 < p.2}

/-- An edge sends its marker to either endpoint. A nonedge sends it to the first
vertex or to a private component belonging to the item. -/
def route (j : Item G) (b : Bool) : Option V :=
  if b then (if G.Adj j.val.1 j.val.2 then some j.val.2 else none)
  else some j.val.1

omit [Fintype V] in
/-- The two options of every marker have different destinations. -/
theorem route_distinct (j : Item G) : route G j false ≠ route G j true := by
  by_cases h : G.Adj j.val.1 j.val.2
  · simpa [route, h] using h.ne
  · simp [route, h]

omit [Fintype V] in
/-- The diagonal slot at each vertex supplies a private marker. -/
theorem route_private (v : V) : ∃ j : Item G, route G j false = some v ∧ route G j true = none := by
  have h : ¬ G.Adj v v := fun ha => ha.ne rfl
  exact ⟨⟨(v,v), Or.inl h⟩, rfl, by simp [route]⟩

/-- Each edge merges two slots into one item, saving exactly one marker. -/
theorem item_card_eq : Fintype.card (Item G) + #G.edgeFinset = Fintype.card V ^ 2 := by
  let kept (p : V × V) := ¬ G.Adj p.1 p.2 ∨ p.1 < p.2
  let _ : DecidablePred kept := fun p => by unfold kept; infer_instance
  have removed : #{p : V × V | ¬ kept p} = #G.edgeFinset := by
    refine card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rw [SimpleGraph.mem_edgeFinset]
      exact not_not.mp (fun hn => (mem_filter.mp hp).2 (.inl hn))
    · intro p hp q hq he
      rcases Sym2.mk_eq_mk_iff.mp he with h | h
      · exact h
      subst p
      have ha : G.Adj q.1 q.2 := not_not.mp (fun hn => (mem_filter.mp hq).2 (.inl hn))
      rcases lt_or_gt_of_ne ha.ne with hlt | hgt
      · exact ((mem_filter.mp hq).2 (.inr hlt)).elim
      · exact ((mem_filter.mp hp).2 (.inr hgt)).elim
    · intro e
      induction e using Sym2.inductionOn with
      | _ x y =>
        intro he
        have ha : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
        rcases lt_or_gt_of_ne ha.ne with hlt | hgt
        · exact ⟨(y,x), mem_filter.mpr ⟨mem_univ _,
            not_or.mpr ⟨not_not.mpr ha.symm, not_lt_of_gt hlt⟩⟩, Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩)⟩
        · exact ⟨(x,y), mem_filter.mpr ⟨mem_univ _,
            not_or.mpr ⟨not_not.mpr ha, not_lt_of_gt hgt⟩⟩, rfl⟩
  change Fintype.card {p // kept p} + _ = _
  rw [Fintype.card_subtype, ← removed, card_filter_add_card_filter_not, card_univ,
    Fintype.card_prod, pow_two]

/-- A quadratic bound on the number of markers. -/
theorem item_card_le : Fintype.card (Item G) ≤ Fintype.card V ^ 2 := by
  simpa [Fintype.card_prod, pow_two] using
    Fintype.card_le_of_injective (fun j : Item G => j.val) Subtype.val_injective

/-- The item and choice corresponding to slot `w` at vertex `v`. -/
def port (v w : V) : Item G × Bool :=
  if h : ¬ G.Adj v w ∨ v < w then (⟨(v,w), h⟩, false)
  else (⟨(w,v), Or.inr (lt_of_le_of_ne (le_of_not_gt (fun hlt => h (.inr hlt)))
    ((show G.Adj v w from not_not.mp (fun hn => h (.inl hn))).ne.symm))⟩, true)

omit [Fintype V] in
lemma port_injective (v : V) : Function.Injective (port G v) := by
  have inv : Function.LeftInverse
      (fun p : Item G × Bool => if p.2 then p.1.val.1 else p.1.val.2) (port G v) := by
    intro w
    unfold port
    split <;> rfl
  exact inv.injective

omit [Fintype V] in
lemma route_port (v w : V) : route G (port G v w).1 (port G v w).2 = some v := by
  unfold port
  split
  · rfl
  · rename_i h
    have ha : G.Adj v w := not_not.mp (fun hn => h (.inl hn))
    simp [route, ha.symm]

omit [Fintype V] in
lemma port_onto (v : V) (p : Item G × Bool) (hp : route G p.1 p.2 = some v) :
    ∃ w, port G v w = p := by
  rcases p with ⟨⟨⟨x,y⟩, h⟩, b⟩
  change ¬ G.Adj x y ∨ x < y at h
  cases b
  · simp [route] at hp
    subst v
    exact ⟨y, by simp [port, h]⟩
  · by_cases ha : G.Adj x y
    · simp [route, ha] at hp
      subst v
      have hr : ¬ (¬ G.Adj y x ∨ y < x) :=
        not_or.mpr ⟨not_not.mpr ha.symm, not_lt_of_gt (h.resolve_left (not_not.mpr ha))⟩
      exact ⟨x, by simp [port, hr]⟩
    · simp [route, ha] at hp

/-- Every vertex has exactly one slot per vertex of the input graph. -/
theorem route_deg (v : V) : deg (route G) v = Fintype.card V := by
  have slots : ({p : Item G × Bool | route G p.1 p.2 = some v} : Finset _) =
      (univ.image (port G v) : Finset (Item G × Bool)) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · exact port_onto G v p
    · rintro ⟨w, rfl⟩
      exact route_port G v w
  calc
    _ = #{p : Item G × Bool | route G p.1 p.2 = some v} := by
      simp only [deg, card_filter, Fintype.sum_prod_type]
    _ = _ := by rw [slots, card_image_of_injective _ (port_injective G v), card_univ]

omit [Fintype V] in
lemma route_mult (I : Finset V) (j : Item G) :
    mult (route G) I j ≤ 1 ↔
      (G.Adj j.val.1 j.val.2 → j.val.1 ∈ I → j.val.2 ∈ I → False) := by
  have hb (s : Finset Bool) : #s ≤ 1 ↔ (false ∈ s → true ∈ s → False) := by
    rw [card_le_one]
    constructor
    · intro h hx hy
      cases h false hx true hy
    · intro h x hx y hy
      cases x <;> cases y
      · rfl
      · exact (h hx hy).elim
      · exact (h hy hx).elim
      · rfl
  rw [mult, hb]
  by_cases ha : G.Adj j.val.1 j.val.2 <;> simp [route, ha]

omit [Fintype V] in
/-- Avoiding both ends of every item is exactly graph independence. -/
theorem route_indep (I : Finset V) : Indep (route G) I ↔ G.IsIndepSet (I : Set V) := by
  constructor
  · intro h x hx y hy hxy ha
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · let j : Item G := ⟨(x,y), Or.inr hlt⟩
      exact (route_mult G I j).mp (h j) ha hx hy
    · let j : Item G := ⟨(y,x), Or.inr hgt⟩
      exact (route_mult G I j).mp (h j) ha.symm hy hx
  · intro h j
    exact (route_mult G I j).mpr fun ha hx hy => h hx hy ha.ne ha

end TreeChildCount
