module

public import TreeCount.BlobColour
public import TreeCount.Compressed
public import TreeCount.Source

@[expose] public section
namespace TreeChildCount

open Relation
namespace Blob

variable {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

private abbrev X := Extended V (Item G)
private abbrev R := V ⊕ Item G
private abbrev E := binaryArc (route G)

private lemma three (z : X G) :
    ∃ a b c, ∀ x, E G z x ∨ E G x z → x = a ∨ x = b ∨ x = c := by
  obtain ⟨_,ho,_,hu,ht,_,hd,hk⟩ := binary_valid G
  rcases z with w | k
  · have par : ∃ y, ∀ x, E G x (.inl w) → x = y := by
      by_cases h : ∃ y, E G y (.inl w)
      · obtain ⟨y,hy⟩ := h
        exact ⟨y,fun x hx => hu w x y hx hy⟩
      · exact ⟨.inl w,fun x hx => (h ⟨x,hx⟩).elim⟩
    obtain ⟨y,hy⟩ := par
    by_cases h : ∃ x, E G (.inl w) x
    · obtain ⟨x,hx⟩ := h
      obtain ⟨a,b,_,f⟩ := hd w (ho _ _ hx).1 (by rintro l rfl; exact ht l _ hx)
      exact ⟨y,a,b,fun t e => e.symm.imp (hy t) (f t).mp⟩
    · refine ⟨y,y,y,fun x hx => .inl (hy x (hx.resolve_left ?_))⟩
      exact fun e => h ⟨x,e⟩
  · exact ⟨_,_,_,fun x hx => hx.imp ((hk k).2.2.2 x).mp ((hk k).2.2.1 x).mp⟩

private lemma parent_eq (P : X G → Prop) (u v : X G) (h : OneCross (E G) P u v)
    (k : R G) (t : Bool) :
    P (.inl (parentNode (route G) k t)) = P (.inr k) := by
  obtain ⟨_,ho,⟨r,_,_,hr,_,_⟩,_,_,_,_,hk⟩ := binary_valid G
  let a : Bool → X G := fun b => Sum.inl (parentNode (route G) k b)
  have e (b : Bool) : E G (a b) (.inr k) := by
    apply ((hk k).2.2.1 _).mpr
    cases b
    · exact .inl rfl
    · exact .inr rfl
  by_contra hn
  obtain ⟨hu,hv⟩ := h _ _ (e t) hn
  have old (w : X G) (p : ReflTransGen (E G) r w) (hw : layer w < layer v) : P r = P w := by
    induction p with
    | refl => rfl
    | @tail a b _ f ih =>
      have eq : P a = P b := by
        by_contra hne
        exact (ne_of_lt hw) (congrArg layer (h _ _ f hne).2)
      exact (ih ((ho _ _ f).2.2.trans hw)).trans eq
  have hp (b : Bool) : P r = P (a b) :=
    old _ (hr _ (ho _ _ (e b)).1) (by rw [← hv]; exact (ho _ _ (e b)).2.2)
  have bad : P (a (!t)) ≠ P (.inr k) :=
    fun eq => hn ((hp t).symm.trans ((hp _).trans eq))
  have eq := Sum.inl.inj ((h _ _ (e (!t)) bad).1.trans hu.symm)
  cases t
  · exact (hk k).2.1 eq.symm
  · exact (hk k).2.1 eq

omit [Nonempty V] in
private lemma spine (x : V) (a b : ℕ) (ha : a ≤ b) (hb : b ≤ Fintype.card (Item G)) :
    ReflTransGen (fullArc (route G)) (.inl (cutNode x a)) (.inl (cutNode x b)) := by
  induction b,ha using Nat.le_induction with
  | base => exact .refl
  | succ b _ ih =>
    exact .tail (ih (Nat.le_of_succ_le hb)) (.inr (.inr (.inr (.inl ⟨x,b,hb,rfl,rfl⟩))))

private lemma link (P : X G → Prop) (u v : X G) (h : OneCross (E G) P u v)
    (j : Item G) (b : Bool) (x : V) (he : route G j b = some x) :
    P (.inr (.inr j)) = P (.inr (.inl x)) := by
  let i := (indexOf (Item G) j).val
  have hi : i ≤ Fintype.card (Item G) := (indexOf (Item G) j).isLt.le
  have hm : parentNode (route G) (.inr j) b = cutNode x i := by
    simp [parentNode,he,i]
  have kp := binary_parent (route G) (.inr j) b
  rw [hm] at kp
  have a : fullArc (route G) (.inl (blockRoot (.inl x))) (.inl (cutNode x 0)) :=
    .inr (.inr (.inl ⟨x,rfl,rfl⟩))
  have hl : ReflTransGen (E G) (.inl (blockRoot (.inl x))) (.inl (cutNode x i)) :=
    (compressed_paths (binary_parent (route G) (.inl x) false) kp).mpr
      (.head a (spine G x 0 i (Nat.zero_le _) hi))
  have hr : ReflTransGen (E G) (.inl (cutNode x i))
      (.inl (cutNode x (Fintype.card (Item G)))) :=
    (compressed_paths kp (binary_parent (route G) (.inl x) true)).mpr
      (spine G x i _ hi le_rfl)
  have hs := parent_eq G P u v h (.inr j) b
  rw [hm] at hs
  have ht := parent_eq G P u v h (.inl x) false
  have hb := parent_eq G P u v h (.inl x) true
  exact hs.symm.trans ((between h hl hr (ht.trans hb.symm)).trans ht)

private lemma same (hc : ∀ x y, ReflTransGen G.Adj x y)
    (P : X G → Prop) (u v : X G) (h : OneCross (E G) P u v)
    (i j : R G) : P (.inr i) = P (.inr j) := by
  let f := fun x : V => P (.inr (.inl x))
  have pair (x y : V) (ha : G.Adj x y) (hlt : x < y) : f x = f y := by
    let k : Item G := ⟨(x,y),.inr hlt⟩
    exact (link G P u v h k false x rfl).symm.trans
      (link G P u v h k true y (by simp [route,k,ha]))
  have chain (x y : V) (p : ReflTransGen G.Adj x y) : f x = f y := by
    induction p with
    | refl => rfl
    | @tail x y _ e ih =>
      apply ih.trans
      rcases lt_or_gt_of_ne e.ne with hlt | hlt
      · exact pair _ _ e hlt
      · exact (pair _ _ e.symm hlt).symm
  have anchor (k : R G) : ∃ x, P (.inr k) = f x := by
    cases k with
    | inl x => exact ⟨x,rfl⟩
    | inr a => exact ⟨a.val.1,link G P u v h a false _ rfl⟩
  obtain ⟨x,hx⟩ := anchor i
  obtain ⟨y,hy⟩ := anchor j
  exact hx.trans ((chain x y (hc x y)).trans hy.symm)

end Blob

/-- **One blob, connected source.** In the compressed binary query for
a connected graph, deleting any one vertex leaves every pair of surviving
reticulations joined by an undirected walk. The scaffold order is fixed
by the construction. -/
theorem single_blob {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : ∀ x y, ReflTransGen G.Adj x y) :
    ∀ (z : Extended V (Item G)) (i j : V ⊕ Item G), .inr i ≠ z → .inr j ≠ z →
      ReflTransGen (withoutVertex (binaryArc (route G)) z) (.inr i) (.inr j) := by
  intro z i j hi hj
  refine Blob.vertex_path z _ _ hi hj (Blob.three G z) ?_ (fun P u v h => Blob.same G hc P u v h i j)
  exact fun _ e f => lt_asymm (binary_order _ _ _ e).2.2 (binary_order _ _ _ f).2.2

/-- The record asserting a false output conflicts with every other record,
so even a circuit with disconnected wiring has a connected conflict graph. -/
theorem conflict_connected {n : ℕ} (C : Circuit n) (x y : SourceVertex n) :
    ReflTransGen (conflict C).Adj x y := by
  let a : SourceVertex n := (C.output,false,false,false)
  have edge (z : SourceVertex n) (hz : a ≠ z) : (conflict C).Adj a z :=
    ⟨hz,.inl (.inr (fun ht => Bool.false_ne_true (ht.1 rfl)))⟩
  have l : ReflTransGen (conflict C).Adj x a := by
    by_cases h : a = x
    · exact h ▸ ReflTransGen.refl
    · exact .single (edge x h).symm
  by_cases h : a = y
  · exact h ▸ l
  · exact l.tail (edge y h)

/-- Every circuit query places all its reticulations in one blob in the
sense that no single vertex deletion separates two surviving reticulations. -/
theorem conflict_single_blob {n : ℕ} (C : Circuit n) :
    letI := sourceOrder n
    let G := conflict C
    ∀ (z : Extended (SourceVertex n) (Item G)) (i j : SourceVertex n ⊕ Item G),
      .inr i ≠ z → .inr j ≠ z →
      ReflTransGen (withoutVertex (binaryArc (route G)) z) (.inr i) (.inr j) := by
  let _ := sourceOrder n
  let _ : Nonempty (SourceVertex n) := ⟨C.output,false,false,false⟩
  exact single_blob (conflict C) (conflict_connected C)

end TreeChildCount
