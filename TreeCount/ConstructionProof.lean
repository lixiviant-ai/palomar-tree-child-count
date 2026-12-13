module
public import TreeCount.Construction

@[expose] public section
namespace TreeChildCount.Build
set_option synthInstance.maxSize 512
open Label Relation
variable {V ι : Type*}

variable [Fintype ι]

/-- The address loops cover every finite slot. -/
theorem rows_complete (L : List V) (J : List ι) (hv : ∀ v, v ∈ L) (hj : ∀ j, j ∈ J)
    (s : Slot V ι) : s ∈ rows L J := by
  have hu (x : V ⊕ ι) : x ∈ L.map Sum.inl ++ J.map Sum.inr := by
    cases x <;> simp [hv,hj]
  rcases s with (u|u) | (u | (⟨v,k⟩ | (u | u))) <;>
    simp only [rows,List.mem_append,List.mem_map] <;>
    first | grind | simp [hv,hj]

/-- Different finite addresses represent different vertices. -/
theorem decode_injective : Function.Injective (decode (V := V) (ι := ι)) := by
  rintro (l | (u | (⟨v,k⟩ | (u | r)))) (t | (w | (⟨z,i⟩ | (w | s)))) h <;>
    simp [decode,tip,blockRoot,cutNode,forkNode] at h ⊢ <;> grind

variable (opt : ι → Bool → Option V)

theorem covers (x : Extended V ι) (h : fullLive opt x) : ∃ s, decode s = x := by
  rcases x with (l | (u | (⟨v,k⟩ | u))) | r
  · exact ⟨.inl l,rfl⟩
  · exact ⟨.inr (.inl u),rfl⟩
  · have hk : k ≤ Fintype.card ι := h
    exact ⟨.inr (.inr (.inl (v,⟨k,Nat.lt_succ_of_le hk⟩))),rfl⟩
  · exact ⟨.inr (.inr (.inr (.inl u))),rfl⟩
  · exact ⟨.inr (.inr (.inr (.inr r))),rfl⟩

variable [DecidableEq V] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] [DecidableEq V] in
private theorem active_iff (u : V ⊕ ι) : active opt u = true ↔ present opt u := by
  cases u <;> simp [active,present]

omit [DecidableEq ι] [DecidableEq V] in
private theorem preLive_iff (x : Slot V ι) : preLive opt x = true ↔ fullLive opt (decode x) := by
  rcases x with (u|u) | (u | (⟨v,k⟩ | (u | r)))
  · exact active_iff opt u
  · exact iff_of_true rfl True.intro
  · exact active_iff opt u
  · exact iff_of_true rfl (Nat.le_of_lt_succ k.isLt)
  · exact active_iff opt u
  · exact iff_of_true rfl True.intro

variable [Fintype V] [Indexed ι] [Indexed (V ⊕ ι)]

omit [Indexed ι] in
private theorem fixed_iff (x y : Node V ι) :
    fixedBit opt (fun u => (indexOf (V ⊕ ι) u).val) x y = true ↔ backbone opt x y := by
  rcases x with l | ((v|j) | (⟨v,k⟩ | u)) <;>
    simp [fixedBit,backbone,active_iff,tip,cutNode,forkNode,blockRoot,adjacentBlock,
      -Sum.exists]
  grind

private theorem preArc_iff (a b : Slot V ι) :
    preArc opt (fun j => (indexOf ι j).val)
      (fun u => (indexOf (V ⊕ ι) u).val) a b = true ↔
      fullArc opt (decode a) (decode b) := by
  have hp (k : V ⊕ ι) (t : Bool) :
      parentAt opt (fun j => (indexOf ι j).val) k t = parentNode opt k t := by
    cases k <;> rfl
  unfold preArc
  cases decode a <;> cases decode b <;> simp [fixed_iff,fullArc,arcsWith,hp]


private theorem mark_iff (L : List (Slot V ι)) (hL : ∀ i, i ∈ L)
    (A : Slot V ι → Slot V ι → Bool)
    (hA : ∀ i j, A i j = true ↔ fullArc opt (decode i) (decode j))
    (x : Slot V ι) : mark opt L A x = true ↔ binaryLive opt (decode x) := by
  have hb : (L.any fun y => L.any fun z => A x y && A x z && decide (y ≠ z)) = true ↔
      ∃ y z, fullArc opt (decode x) y ∧ fullArc opt (decode x) z ∧ y ≠ z := by
    simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,hA,hL,true_and]
    constructor
    · rintro ⟨y,z,⟨a,b⟩,hn⟩
      exact ⟨_,_,a,b,fun h => hn (decode_injective h)⟩
    · rintro ⟨y,z,a,b,hn⟩
      obtain ⟨v,rfl⟩ := covers opt y (arc_order _ _ _ a).2.1
      obtain ⟨w,rfl⟩ := covers opt z (arc_order _ _ _ b).2.1
      exact ⟨v,w,⟨a,b⟩,fun e => hn (congrArg decode e)⟩
  unfold mark binaryLive binaryKept kept
  rw [Bool.and_eq_true,preLive_iff]
  apply and_congr_right
  intro _
  rcases hx : decode x with (l|u)|r
  · simp [tip,-Sum.exists]
  · rw [hx] at hb
    simpa [tip,-Sum.exists,-List.any_eq_true] using hb
  · simp [-Sum.exists]

private theorem trace_iff (L : List (Slot V ι)) (hL : ∀ i, i ∈ L)
    (A : Slot V ι → Slot V ι → Bool)
    (hA : ∀ i j, A i j = true ↔ fullArc opt (decode i) (decode j))
    (x y : Slot V ι) :
    warshall (fun u v => mark opt L A u = false ∧ A u v = true) L x y = true ↔
    ReflTransGen (fun u v => ¬ binaryKept opt u ∧ fullArc opt u v) (decode x) (decode y) := by
  rw [warshall_iff _ _ hL]
  constructor
  · intro p
    induction p with
    | refl => exact .refl
    | @tail u v _ e ih =>
      have a := (hA u v).mp e.2
      have hn : ¬ binaryKept opt (decode u) := by
        intro hk
        have hm := (mark_iff opt L hL A hA u).mpr ⟨(arc_order _ _ _ a).1,hk⟩
        exact Bool.false_ne_true (e.1.symm.trans hm)
      exact .tail ih ⟨hn,a⟩
  · have aux (z : Extended V ι)
        (p : ReflTransGen (fun u v => ¬ binaryKept opt u ∧ fullArc opt u v) (decode x) z) :
        ∃ j, decode j = z ∧ ReflTransGen (fun u v => mark opt L A u = false ∧ A u v = true) x j := by
      induction p with
      | refl => exact ⟨_,rfl,.refl⟩
      | @tail u v _ e ih =>
        obtain ⟨i,rfl,q⟩ := ih
        obtain ⟨j,rfl⟩ := covers opt v (arc_order _ _ _ e.2).2.1
        have hn : mark opt L A i = false := by
          apply Bool.eq_false_iff.mpr
          exact fun h => e.1 ((mark_iff opt L hL A hA i).mp h).2
        exact ⟨j,rfl,.tail q ⟨hn,(hA i j).mpr e.2⟩⟩
    intro p
    obtain ⟨j,hj,q⟩ := aux _ p
    exact decode_injective hj ▸ q

/-- With the rank tables of the construction, the two output tables give
exactly its surviving vertex set and binary arc relation. -/
theorem table_correct (L : List (Slot V ι)) (hL : ∀ i, i ∈ L) :
    let T := tables opt (fun j => (indexOf ι j).val)
      (fun u => (indexOf (V ⊕ ι) u).val) L
    (∀ x, T.1 x = true ↔ binaryLive opt (decode x)) ∧
    (∀ x y, T.2 x y = true ↔ binaryArc opt (decode x) (decode y)) := by
  let A := preArc opt (fun j => (indexOf ι j).val)
      (fun u => (indexOf (V ⊕ ι) u).val)
  have ha : ∀ x y, A x y = true ↔ fullArc opt (decode x) (decode y) := preArc_iff opt
  have hk := mark_iff opt L hL A ha
  refine ⟨hk,?_⟩
  intro x y
  change (mark opt L A x && mark opt L A y && L.any fun z => A x z &&
    warshall (fun u v => mark opt L A u = false ∧ A u v = true) L z y) = true ↔ _
  simp only [Bool.and_eq_true,List.any_eq_true,hL,true_and,hk,ha,trace_iff opt L hL A ha]
  constructor
  · rintro ⟨⟨hx,hy⟩,z,e,p⟩
    exact ⟨hx.2,hy.2,_,e,p⟩
  · intro h
    have ho := binary_order opt _ _ h
    obtain ⟨_,_,w,e,p⟩ := h
    obtain ⟨z,rfl⟩ := covers opt w (arc_order _ _ _ e).2.1
    exact ⟨⟨ho.1,ho.2.1⟩,z,e,p⟩

end TreeChildCount.Build
