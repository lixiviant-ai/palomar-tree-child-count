module

public import TreeCount.Structural

/-! Temporal networks, incomparable parent pairs and distinct switchings. -/

@[expose] public section
namespace TreeChildCount.Structural

open Relation

variable {V R : Type*} (E : V → V → Prop) (r : R → V) (p : R → Bool → V) (root : V)
    (h : BinaryTC E r p root)

include h

private theorem parent_ordinary (i : R) (b : Bool) : p i b ∉ Set.range r := by
  rintro ⟨j,hj⟩
  have hi := input E r p root h i b
  rw [← hj] at hi
  obtain ⟨y,hy⟩ := h.2.2.2.2.2.2.2.2.2 (r j) (fun hl => hl _ hi)
  have he := (h.2.2.2.2.2.2.1 j).unique hi hy.1
  exact hy.2 ⟨i, he⟩

/-- A time assignment over any linear order prevents comparable parents.
Both parents have the child's time but the last step into either parent
would have to increase time strictly. -/
theorem temporal_normal {T : Type*} [LinearOrder T] (τ : V → T) (ht : Temporal E r τ) :
    Normal E p := by
  intro i b c hbc q
  have he : τ (p i b) = τ (p i c) :=
    ((ht _ _ (input E r p root h i b)).2 ⟨i,rfl⟩).trans
      ((ht _ _ (input E r p root h i c)).2 ⟨i,rfl⟩).symm
  rcases q.cases_tail with hq | ⟨w,pw,hw⟩
  · have hn := (h.2.2.2.1 i).1
    cases b <;> cases c
    · exact hbc rfl
    · exact hn hq.symm
    · exact hn hq
    · exact hbc rfl
  have mono : τ (p i b) ≤ τ w := by
    clear hw
    induction pw with
    | refl => exact le_rfl
    | @tail u v _ e ih =>
      by_cases hv : v ∈ Set.range r
      · exact ih.trans ((ht u v e).2 hv).le
      · exact ih.trans ((ht u v e).1 hv).le
  exact (mono.trans_lt ((ht _ _ hw).1 (parent_ordinary E r p root h i c))).ne he

/-- If a switched path meets the end of an ordinary path, it either passes
through the start of that path or starts on the path itself. -/
theorem anchor_path (σ : R → Bool) {x y l : V}
    (a : ReflTransGen (switched E r p σ) x l) (b : ReflTransGen (ordinary E r) y l) :
    ReflTransGen (switched E r p σ) x y ∨ ReflTransGen (ordinary E r) y x := by
  induction b with
  | refl => exact .inl a
  | tail q e ih =>
    rcases a.cases_tail with rfl | ⟨u,hu,eu⟩
    · exact .inr (.tail q e)
    obtain rfl := ordinary_unique E r p root h e (switched_sub E r p root h σ eu)
    exact ih hu

private theorem no_cross (hn : Normal E p) (σ : R → Bool) (i : R) {b c : Bool}
    (hbc : b ≠ c) {l : V} (a : ReflTransGen (ordinary E r) (p i c) l) :
    ¬ ReflTransGen (switched E r p σ) (p i b) l := by
  intro q
  rcases anchor_path E r p root h σ q a with q' | q'
  · exact hn i b c hbc (path_sub E r p root h σ q')
  · exact hn i c b hbc.symm (path_sub E r p root h σ (forced E r p σ q'))

private theorem no_below (σ : R → Bool) (i : R) (b : Bool) {l : V}
    (a : ReflTransGen (ordinary E r) (p i b) l) :
    ¬ ReflTransGen (switched E r p σ) (r i) l := by
  intro q
  rcases anchor_path E r p root h σ q a with q' | q'
  · exact no_reverse E r p root h (input E r p root h i b) (path_sub E r p root h σ q')
  · rcases q'.cases_tail with he | ⟨_,_,e⟩
    · exact parent_ordinary E r p root h i b ⟨i, he⟩
    · exact e.2 ⟨i,rfl⟩

/-- In a normal network the switched cluster family determines every bit.
A parent and the reticulation each have an ordinary path to a leaf. The
cluster at the chosen parent contains both and omits the other parent's leaf. -/
theorem family_injective (hn : Normal E p) : Function.Injective (family E r p) := by
  intro σ τ he
  funext i
  by_contra hd
  obtain ⟨a,la,pa⟩ := anchor E r p root h (p i (σ i))
  obtain ⟨b,lb,pb⟩ := anchor E r p root h (p i (τ i))
  obtain ⟨c,lc,pc⟩ := anchor E r p root h (r i)
  let C := {l | leaf E l ∧ ReflTransGen (switched E r p σ) (p i (σ i)) l}
  have mem : C ∈ family E r p τ := he ▸ (show C ∈ family E r p σ from ⟨_,rfl⟩)
  obtain ⟨x,hx⟩ := mem
  have ha : a ∈ C := ⟨la,forced E r p σ pa⟩
  have hc : c ∈ C := ⟨lc,.head (.inr ⟨i,rfl,rfl⟩) (forced E r p σ pc)⟩
  rw [hx] at ha hc
  have nx : ¬ ReflTransGen (switched E r p τ) (r i) x :=
    fun q => no_below E r p root h τ i (σ i) pa (q.trans ha.2)
  have hp : ReflTransGen (switched E r p τ) x (r i) := by
    rcases anchor_path E r p root h τ hc.2 pc with q | q
    · exact q
    · exact (nx (forced E r p τ q)).elim
  rcases hp.cases_tail with rfl | ⟨y,py,ey⟩
  · exact nx .refl
  have hy := switched_unique E r p root h τ ey
    (show switched E r p τ (p i (τ i)) (r i) from .inr ⟨i,rfl,rfl⟩)
  rw [hy] at py
  have hb : b ∈ C := by
    rw [hx]
    exact ⟨lb, py.trans (forced E r p τ pb)⟩
  exact no_cross E r p root h hn σ i hd pb hb.2

/-- Every switching gives a distinct displayed cluster family on a normal
binary tree-child network. -/
theorem normal_count [Fintype R] (hn : Normal E p) : count E r p = 2 ^ Fintype.card R := by
  classical
  unfold count
  rw [← Nat.card_congr (Equiv.ofInjective _ (family_injective E r p root h hn)),
    Nat.card_eq_fintype_card]
  simp

/-- The displayed-tree count of a temporal binary tree-child network. -/
theorem temporal_count [Fintype R] {T : Type*} [LinearOrder T] (τ : V → T)
    (ht : Temporal E r τ) : count E r p = 2 ^ Fintype.card R :=
  normal_count E r p root h (temporal_normal E r p root h τ ht)

end TreeChildCount.Structural
