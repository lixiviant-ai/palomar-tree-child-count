module

public import TreeCount.Graph
public import TreeCount.Deletion

/-! Distinct parent positions in the unswitched construction. -/

@[expose] public section

namespace TreeChildCount

variable {V ι : Type*} [Fintype ι] [Indexed ι] (opt : ι → Bool → Option V)

private lemma different_kinds (v : V) (j : ι) (b c : Bool) :
    parentNode opt (.inl v) b ≠ parentNode opt (.inr j) c := by
  have hlast : Fintype.card ι ≠ (indexOf ι j).val :=
    (indexOf ι j).isLt.ne'
  cases b <;> cases ho : opt j c <;>
    simp [parentNode, blockRoot, cutNode, ho, hlast]

private lemma same_item {j k : ι} {b c : Bool}
    (he : parentNode opt (.inr j) b = parentNode opt (.inr k) c) :
    j = k ∧ opt j b = opt k c := by
  cases hj : opt j b <;> cases hk : opt k c <;>
    simp [parentNode, blockRoot, cutNode, hj, hk] at he ⊢
  · exact he
  · exact ⟨(indexOf ι).injective (Fin.ext he.2), he.1⟩

/-- Two distinct choices at each marker ensure that no node supplies two
incoming arcs, even across different reticulations. -/
theorem slots_injective (h : ∀ j, opt j false ≠ opt j true) :
    Function.Injective (fun p : (V ⊕ ι) × Bool => parentNode opt p.1 p.2) := by
  rintro ⟨(v|j),b⟩ ⟨(w|k),c⟩ he
  · cases b <;> cases c <;> simp [parentNode, blockRoot, cutNode] at he ⊢ <;> exact he
  · exact (different_kinds opt v k b c he).elim
  · exact (different_kinds opt w j c b he.symm).elim
  · obtain ⟨rfl, hc⟩ := same_item opt he
    have hb : b = c := by
      cases b <;> cases c
      · rfl
      · exact (h j hc).elim
      · exact (h j hc.symm).elim
      · rfl
    rw [hb]

variable [Fintype V] [Indexed (V ⊕ ι)] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Each potential reticulation arc uses its own parent node. -/
theorem parent_slots :
    Function.Injective (fun p : (V ⊕ Item G) × Bool => parentNode (route G) p.1 p.2) :=
  slots_injective _ (route_distinct G)

/-- Every reticulation has two distinct parents. -/
theorem parent_pair (k : V ⊕ Item G) :
    parentNode (route G) k false ≠ parentNode (route G) k true := by
  intro he
  have hh : (k, false) = (k, true) := parent_slots G he
  cases hh

/-- On each vertex spine a diagonal marker has one parent strictly before
the bottom and the other at its private component. -/
theorem spine_slot (v : V) :
    ∃ j : Item G,
      parentNode (route G) (.inr j) false = cutNode v (indexOf (Item G) j).val ∧
      parentNode (route G) (.inr j) true = blockRoot (.inr j) := by
  obtain ⟨j, hf, ht⟩ := route_private G v
  exact ⟨j, by simp [parentNode, hf], by simp [parentNode, ht]⟩

omit [Fintype V] [LinearOrder V] in
private lemma port_not_tip (k : V ⊕ ι) (t : Bool) (l : Label V ι) :
    tip l ≠ parentNode opt k t := by
  rcases k with v | j
  · cases t <;> simp [tip, parentNode, blockRoot, cutNode]
  · cases h : opt j t <;> simp [tip, parentNode, blockRoot, cutNode, h]

omit [Fintype V] [LinearOrder V] in
private lemma port_not_fork (k : V ⊕ ι) (t : Bool) (u : V ⊕ ι) :
    forkNode u ≠ parentNode opt k t := by
  rcases k with v | j
  · cases t <;> simp [forkNode, parentNode, blockRoot, cutNode]
  · cases h : opt j t <;> simp [forkNode, parentNode, blockRoot, cutNode, h]

omit [LinearOrder V] in
private lemma tip_terminal (l : Label V ι) (y : Extended V ι) :
    ¬ fullArc opt (.inl (tip l)) y := by
  rcases y with x | k
  · simp [fullArc, arcsWith, backbone, tip, forkNode, blockRoot, cutNode]
  · rintro ⟨t, _, h⟩
    exact port_not_tip opt k t l h

omit [Fintype V] [LinearOrder V] in
private lemma input_live (k : V ⊕ ι) (t : Bool) :
    fullLive opt (.inl (parentNode opt k t)) := by
  rcases k with v | j
  · cases t <;> simp [parentNode, fullLive, blockRoot, cutNode, present]
  · cases h : opt j t with
    | none =>
      simp only [parentNode, h, Option.elim, blockRoot, fullLive, present]
      exact ⟨t, h⟩
    | some v =>
      simp only [parentNode, h, Option.elim, cutNode, fullLive]
      exact (indexOf ι j).isLt.le

/-- In the full arc relation each reticulation has exactly its two live input
positions as parents. Its sole child is a live terminal leaf. -/
theorem reticulation_profile (k : V ⊕ Item G) :
    (∀ t, fullLive (route G) (.inl (parentNode (route G) k t))) ∧
    (∀ x, fullArc (route G) x (.inr k) ↔
      x = .inl (parentNode (route G) k false) ∨ x = .inl (parentNode (route G) k true)) ∧
    (∀ y, fullArc (route G) (.inr k) y ↔ y = .inl (tip (.inr k))) ∧
    fullLive (route G) (.inl (tip (.inr k))) ∧
    (∀ y, ¬ fullArc (route G) (.inl (tip (.inr k))) y) := by
  refine ⟨input_live _ _, ?_, ?_, True.intro, tip_terminal _ _⟩
  · rintro (x | j)
    · constructor
      · rintro ⟨(_|_), _, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (h | h)
        · exact ⟨false, trivial, Sum.inl.inj h⟩
        · exact ⟨true, trivial, Sum.inl.inj h⟩
    · simp [fullArc, arcsWith]
  · rintro (y | j) <;> simp [fullArc, arcsWith]

private def fixedChild : Node V ι → Node V ι
  | .inl l => tip l
  | .inr (.inl (.inl v)) => cutNode v 0
  | .inr (.inl (.inr j)) => tip (Label.anchor (.inr j))
  | .inr (.inr (.inl (v,k))) =>
    if k < Fintype.card ι then cutNode v (k+1) else tip (Label.anchor (.inl v))
  | .inr (.inr (.inr u)) => blockRoot u

omit [LinearOrder V] in
omit [Indexed ι] in
private lemma fixed_or_fork {x y : Node V ι} (h : backbone opt x y) :
    y = fixedChild x ∨ ∃ u w, x = forkNode u ∧ adjacentBlock opt u w ∧ y = forkNode w := by
  rcases h with ⟨u,w,ha,rfl,rfl⟩ | ⟨u,_,rfl,rfl⟩ | ⟨v,rfl,rfl⟩ |
    ⟨v,k,hk,rfl,rfl⟩ | ⟨v,rfl,rfl⟩ | ⟨j,_,rfl,rfl⟩
  · exact Or.inr ⟨u,w,rfl,ha,rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl (by simp [fixedChild, cutNode, hk])
  · exact Or.inl (by simp [fixedChild, tip])
  · exact Or.inl rfl

omit [LinearOrder V] in
omit [Indexed ι] in
private lemma fork_unique {u w z : V ⊕ ι}
    (h : adjacentBlock opt u w) (g : adjacentBlock opt u z) : w = z := by
  let r := indexOf (V ⊕ ι)
  rcases lt_trichotomy (r w) (r z) with he | he | he
  · exact (g.2.2.2 ⟨w,h.2.1,h.2.2.1,he⟩).elim
  · exact r.injective he
  · exact (h.2.2.2 ⟨z,g.2.1,g.2.2.1,he⟩).elim

private lemma second_child_unique (x : Node V (Item G)) {y z : Extended V (Item G)}
    (hy : fullArc (route G) (.inl x) y) (hz : fullArc (route G) (.inl x) z)
    (ny : y ≠ .inl (fixedChild x)) (nz : z ≠ .inl (fixedChild x)) : y = z := by
  rcases y with y | j
  · obtain h | ⟨u,w,rfl,hu,rfl⟩ := fixed_or_fork (route G) hy
    · exact (ny (congrArg Sum.inl h)).elim
    rcases z with z | k
    · obtain h | ⟨u',w',he,hu',rfl⟩ := fixed_or_fork (route G) hz
      · exact (nz (congrArg Sum.inl h)).elim
      have he' : u = u' := by simpa [forkNode] using he
      subst u'
      rw [fork_unique _ hu hu']
    · obtain ⟨t,_,ht⟩ := hz
      exact (port_not_fork _ k t u ht).elim
  · obtain ⟨t,_,ht⟩ := hy
    rcases z with z | k
    · obtain h | ⟨u,w,rfl,_,_⟩ := fixed_or_fork (route G) hz
      · exact (nz (congrArg Sum.inl h)).elim
      exact (port_not_fork _ j t u ht).elim
    · obtain ⟨s,_,hs⟩ := hz
      have he : (j,t) = (k,s) := parent_slots G (ht.symm.trans hs)
      exact congrArg Sum.inr (congrArg Prod.fst he)

/-- Every code has at most two children. The two listed candidates need
not be distinct or actual children when the outdegree is smaller. -/
theorem outdegree_two (x : Extended V (Item G)) :
    ∃ a b, ∀ y, fullArc (route G) x y → y = a ∨ y = b := by
  rcases x with x | k
  · refine ⟨.inl (fixedChild x), ?_⟩
    by_cases h : ∃ z, fullArc (route G) (.inl x) z ∧ z ≠ .inl (fixedChild x)
    · obtain ⟨z,hz,nz⟩ := h
      refine ⟨z, fun y hy => or_iff_not_imp_left.mpr ?_⟩
      exact fun ny => second_child_unique G x hy hz ny nz
    · refine ⟨.inl (fixedChild x), fun y hy => Or.inl ?_⟩
      exact Classical.byContradiction fun ny => h ⟨y,hy,ny⟩
  · exact ⟨.inl (tip (.inr k)), .inl (tip (.inr k)),
      fun y hy => Or.inl (((reticulation_profile G k).2.2.1 y).mp hy)⟩

/-- No leaf code has an outgoing arc. -/
theorem terminal (l : Label V (Item G)) (y : Extended V (Item G)) :
    ¬ fullArc (route G) (.inl (tip l)) y :=
  tip_terminal _ l y

end TreeChildCount
