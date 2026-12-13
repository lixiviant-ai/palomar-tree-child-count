module
public import TreeCount.BinaryValid
public import TreeCount.BinaryCount
public import TreeCount.Structural
public import TreeCount.Triangles

@[expose] public section
namespace TreeChildCount
open Relation
variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

namespace BridgeAux

private abbrev W := {x // binaryLive (route G) x}

private def arc (x y : W G) : Prop := binaryArc (route G) x.val y.val

private def ret (i : V ⊕ Item G) : W G := ⟨.inr i,True.intro,.inr ⟨i,rfl⟩⟩

private noncomputable def par (i : V ⊕ Item G) (t : Bool) : W G :=
  ⟨.inl (parentNode (route G) i t), (reticulation_profile G i).1 t,binary_parent _ _ _⟩

private theorem par_arc (i : V ⊕ Item G) (x : W G) :
    arc G x (ret G i) ↔ x = par G i false ∨ x = par G i true := by
  have h := (binary_input (route G) x.val i).trans ((reticulation_profile G i).2.1 x.val)
  rw [Subtype.ext_iff, Subtype.ext_iff]
  exact h

private theorem ret_eq (x : W G) :
    x ∈ Set.range (ret G) ↔ ∃ i, x.val = .inr i := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,h⟩
    exact ⟨i,Subtype.ext h.symm⟩

variable [Nonempty V]

private theorem leaf_eq (x : W G) :
    Structural.leaf (arc G) x ↔ ∃ l, x.val = .inl (tip l) := by
  obtain ⟨_,_,_,_,ht,hc,_,_⟩ := binary_valid G
  constructor
  · intro h
    by_contra hn
    obtain ⟨v,e⟩ := hc x.val x.property (fun l he => hn ⟨l,he⟩)
    exact h ⟨_,(binary_order _ _ _ e).2.1⟩ e
  · rintro ⟨l,he⟩ y h
    exact ht l y.val (he ▸ (show binaryArc (route G) x.val y.val from h))

private theorem structural_valid :
    ∃ root : W G, Structural.BinaryTC (arc G) (ret G) (par G) root := by
  classical
  obtain ⟨hf,ho,⟨r,hr,hs,hp,ht,_⟩,hu,_,hc,hd,hk⟩ := binary_valid G
  let root : W G := ⟨r,hr⟩
  have fin : Finite (W G) := hf
  have hfin : (Set.univ : Set (W G)).Finite := Set.finite_univ
  refine ⟨root,hfin,?_,?_,?_,fun x => hs x.val,?_,?_,?_,?_,?_⟩
  · obtain ⟨m,_,hm⟩ := Finset.exists_max_image hfin.toFinset (fun x => layer x.val)
      ⟨root,hfin.mem_toFinset.mpr (Set.mem_univ _)⟩
    refine ⟨fun x => layer m.val - layer x.val, ?_⟩
    intro x y e
    have hl := (ho x.val y.val e).2.2
    have hb : layer y.val ≤ layer m.val := hm y (hfin.mem_toFinset.mpr (Set.mem_univ _))
    change layer m.val - layer y.val < layer m.val - layer x.val
    omega
  · intro i j he
    exact Sum.inr.inj (congrArg Subtype.val he)
  · intro i
    exact ⟨fun he => (hk i).2.1 (Sum.inl.inj (congrArg Subtype.val he)),par_arc G i⟩
  · intro y hy hn
    rcases (hp y.val y.property).cases_tail with h | ⟨z,_,hz⟩
    · exact (hy (Subtype.ext h)).elim
    refine ⟨⟨z,(ho _ _ hz).1⟩,hz,?_⟩
    intro w hw
    apply Subtype.ext
    change binaryArc (route G) w.val y.val at hw
    change w.val = z
    cases he : y.val with
    | inr i => exact (hn ((ret_eq G y).mpr ⟨i,he⟩)).elim
    | inl u =>
      rw [he] at hw hz
      exact hu u _ _ hw hz
  · intro i
    have e := (hk i).2.2.2
    have ha := (e _).mpr rfl
    refine ⟨⟨_,(ho _ _ ha).2.1⟩,ha,fun y h => Subtype.ext ((e y.val).mp h)⟩
  · intro h
    obtain ⟨l,he⟩ := (leaf_eq G root).mp h
    exact ht l he
  · rintro ⟨u|i,hx⟩ hn hl
    · have hi : ∀ l, u ≠ tip l := fun l he =>
        hl ((leaf_eq G _).mpr ⟨l,congrArg Sum.inl he⟩)
      obtain ⟨y,z,hyz,h⟩ := hd u hx hi
      have ey := (h y).mpr (.inl rfl)
      have ez := (h z).mpr (.inr rfl)
      refine ⟨⟨y,(ho _ _ ey).2.1⟩,⟨z,(ho _ _ ez).2.1⟩,
        fun he => hyz (congrArg Subtype.val he),fun w => ?_⟩
      rw [Subtype.ext_iff, Subtype.ext_iff]
      exact h w.val
    · exact (hn ⟨i,rfl⟩).elim
  · intro x hl
    obtain ⟨u,e⟩ := hc x.val x.property (fun l he => hl ((leaf_eq G x).mpr ⟨l,he⟩))
    refine ⟨⟨_,(ho _ _ e).2.1⟩,e,?_⟩
    rintro ⟨i,he⟩
    have bad : (Sum.inr i : Extended V (Item G)) = .inl u := congrArg Subtype.val he
    cases bad

omit [Nonempty V] in
private theorem edge_iff (η : Item G → Bool) (b : V → Bool) (x y : W G) :
    Structural.switched (arc G) (ret G) (par G) (Sum.elim b η) x y ↔
      binaryChoice (route G) η b x.val y.val := by
  constructor
  · rintro (⟨ha,hn⟩ | ⟨i,rfl,rfl⟩)
    · exact ⟨ha,fun k he => (hn ((ret_eq G y).mpr ⟨k,he⟩)).elim⟩
    · constructor
      · apply (par_arc G i _).mpr
        cases Sum.elim b η i
        · exact .inl rfl
        · exact .inr rfl
      · intro k he
        obtain rfl : i = k := Sum.inr.inj he
        rfl
  · rintro ⟨ha,hp⟩
    by_cases h : y ∈ Set.range (ret G)
    · obtain ⟨i,rfl⟩ := h
      exact .inr ⟨i,Subtype.ext (hp i rfl),rfl⟩
    · exact .inl ⟨ha,h⟩

omit [Nonempty V] in
private theorem path_iff (η : Item G → Bool) (b : V → Bool) (x y : W G) :
    ReflTransGen (Structural.switched (arc G) (ret G) (par G) (Sum.elim b η)) x y ↔
      ReflTransGen (binaryChoice (route G) η b) x.val y.val := by
  constructor
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ e ih => exact .tail ih ((edge_iff G η b _ _).mp e)
  · have aux (z : Extended V (Item G))
        (p : ReflTransGen (binaryChoice (route G) η b) x.val z) :
        ∃ w : W G, w.val = z ∧
          ReflTransGen (Structural.switched (arc G) (ret G) (par G) (Sum.elim b η)) x w := by
      induction p with
      | refl => exact ⟨x,rfl,.refl⟩
      | @tail u v _ e ih =>
        obtain ⟨w,rfl,h⟩ := ih
        let t : W G := ⟨v,(binary_order _ _ _ e.1).2.1⟩
        exact ⟨t,rfl,.tail h ((edge_iff G η b w t).mpr e)⟩
    intro p
    obtain ⟨w,he,h⟩ := aux _ p
    exact (show w = y from Subtype.ext he) ▸ h

private def erase (C : Set (W G)) : Set (Label V (Item G)) :=
  {l | ∃ w ∈ C, w.val = .inl (tip l)}

private def liftLabels (C : Set (Label V (Item G))) : Set (W G) :=
  {w | ∃ l ∈ C, w.val = .inl (tip l)}

private def descendants (η : Item G → Bool) (b : V → Bool) (x : W G) : Set (W G) :=
  {y | Structural.leaf (arc G) y ∧
    ReflTransGen (Structural.switched (arc G) (ret G) (par G) (Sum.elim b η)) x y}

private def labels (η : Item G → Bool) (b : V → Bool) (x : W G) : Set (Label V (Item G)) :=
  {l | ReflTransGen (binaryChoice (route G) η b) x.val (.inl (tip l))}

omit [Nonempty V] in
private theorem live_end (η : Item G → Bool) (b : V → Bool) (x : W G)
    {z} (h : ReflTransGen (binaryChoice (route G) η b) x.val z) : binaryLive (route G) z := by
  induction h with
  | refl => exact x.property
  | tail _ e _ => exact (binary_order _ _ _ e.1).2.1

private theorem map_labels (η : Item G → Bool) (b : V → Bool) (x : W G) :
    erase G (descendants G η b x) = labels G η b x ∧
    liftLabels G (labels G η b x) = descendants G η b x := by
  constructor
  · ext l
    constructor
    · rintro ⟨w,⟨_,h⟩,he⟩
      have hp := (path_iff G η b x w).mp h
      rw [he] at hp
      exact hp
    · intro h
      let w : W G := ⟨.inl (tip l),live_end G η b x h⟩
      exact ⟨w,⟨(leaf_eq G w).mpr ⟨l,rfl⟩,(path_iff G η b x w).mpr h⟩,rfl⟩
  · ext w
    constructor
    · rintro ⟨l,h,he⟩
      exact ⟨(leaf_eq G w).mpr ⟨l,he⟩,(path_iff G η b x w).mpr (by rw [he]; exact h)⟩
    · rintro ⟨hl,h⟩
      obtain ⟨l,he⟩ := (leaf_eq G w).mp hl
      refine ⟨l,?_,he⟩
      have hp := (path_iff G η b x w).mp h
      rw [he] at hp
      exact hp

private theorem map_families (η : Item G → Bool) (b : V → Bool) :
    let F := Structural.family (arc G) (ret G) (par G) (Sum.elim b η)
    let B := binaryClusters (route G) η b
    erase G '' F = B ∧ liftLabels G '' B = F := by
  constructor
  · ext C
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x.val,x.property,(map_labels G η b x).1⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨⟨x,hx⟩,rfl⟩,(map_labels G η b ⟨x,hx⟩).1⟩
  · ext C
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨⟨x,hx⟩,(map_labels G η b ⟨x,hx⟩).2⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,⟨x.val,x.property,rfl⟩,(map_labels G η b x).2⟩

private theorem match_count :
    Structural.count (arc G) (ret G) (par G) = binaryCount (route G) := by
  let F := Structural.family (arc G) (ret G) (par G)
  let B := fun t : (Item G → Bool) × (V → Bool) => binaryClusters (route G) t.1 t.2
  have split (σ : V ⊕ Item G → Bool) :
      σ = Sum.elim (fun v => σ (.inl v)) (fun j => σ (.inr j)) := by
    funext k
    cases k <;> rfl
  have f (s : Set.range F) : erase G '' s.val ∈ Set.range B := by
    obtain ⟨_,σ,rfl⟩ := s
    rw [split σ]
    exact ⟨(fun j => σ (.inr j),fun v => σ (.inl v)),(map_families G _ _).1.symm⟩
  have g (t : Set.range B) : liftLabels G '' t.val ∈ Set.range F := by
    obtain ⟨_,⟨η,b⟩,rfl⟩ := t
    exact ⟨_,(map_families G η b).2.symm⟩
  refine Nat.card_congr (show Set.range F ≃ Set.range B from
    ⟨fun s => ⟨_,f s⟩,fun t => ⟨_,g t⟩,?_,?_⟩)
  · rintro ⟨_,σ,rfl⟩
    apply Subtype.ext
    change liftLabels G '' (erase G '' F σ) = F σ
    rw [split σ]
    exact (congrArg (Set.image (liftLabels G)) (map_families G _ _).1).trans
      (map_families G _ _).2
  · rintro ⟨_,⟨η,b⟩,rfl⟩
    apply Subtype.ext
    exact (congrArg (Set.image (erase G)) (map_families G η b).2).trans
      (map_families G η b).1

end BridgeAux

open BridgeAux

/-- The live vertices support the actual binary arc relation as a finite rooted
binary tree-child network. Its abstract display count is the query count,
all reticulations lead to leaves, and its underlying graph has no triangle. -/
theorem bridge [Nonempty V] :
    let W := {x // binaryLive (route G) x}
    ∃ (E : W → W → Prop) (r : V ⊕ Item G → W) (p : V ⊕ Item G → Bool → W) (root : W),
      Structural.BinaryTC E r p root ∧ Structural.count E r p = binaryCount (route G) ∧
      (∀ i y, E (r i) y → Structural.leaf E y) ∧
      (∀ x y z, ¬ ((E x y ∨ E y x) ∧ (E y z ∨ E z y) ∧ (E z x ∨ E x z))) ∧
      (∀ x y, E x y ↔ binaryArc (route G) x.val y.val) := by
  obtain ⟨root,hr⟩ := structural_valid G
  refine ⟨arc G,ret G,par G,root,hr,match_count G,?_,?_,fun _ _ => Iff.rfl⟩
  · intro i y e
    obtain ⟨_,_,_,_,_,_,_,hk⟩ := binary_valid G
    exact (leaf_eq G y).mpr ⟨_,((hk i).2.2.2 y.val).mp e⟩
  · exact fun x y z => binary_triangle_free G x.val y.val z.val

end TreeChildCount
