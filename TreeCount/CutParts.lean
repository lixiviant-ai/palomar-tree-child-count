module
public import TreeCount.Cut

/-! Upper collapse and lower restriction at a bridge. -/

@[expose] public section
namespace TreeChildCount.Structural
open Relation

variable {V R : Type*} (E : V → V → Prop) (r : R → V) (p : R → Bool → V)
  (root u v : V)

/-- Collapse a nonempty lower intersection to the new upper tip. -/
def collapse (C : Set V) : Set V :=
  {l | (l = v ∧ ∃ z ∈ C, under E v z) ∨ (¬ under E v l ∧ l ∈ C)}

/-- Undo collapse by replacing the new tip with all the original lower leaves. -/
def expand (C : Set V) : Set V :=
  {l | (under E v l ∧ leaf E l ∧ v ∈ C) ∨ (¬ under E v l ∧ l ∈ C)}

/-- Keep only clusters entirely contained in the lower region. -/
def restrictBelow (F : Set (Set V)) : Set (Set V) :=
  {C | C ∈ F ∧ ∀ l ∈ C, under E v l}

variable (h : BinaryTC E r p root) (cut : Bridge E u v) (σ : R → Bool)

private def wholeAt (x : V) : Set V :=
  {l | leaf E l ∧ ReflTransGen (switched E r p σ) x l}

private def topAt (x : V) : Set V :=
  {l | (l = v ∨ (¬ under E v l ∧ leaf E l)) ∧
    ReflTransGen (induced (switched E r p σ) (above E v)) x l}

include h

private theorem witness (x : V) : (wholeAt E r p σ x).Nonempty := by
  obtain ⟨l,hl,q⟩ := anchor E r p root h x
  exact ⟨l,hl,forced E r p σ q⟩

private theorem lower_at (x : V) (hx : under E v x) :
    wholeAt E r p σ x ∈ bottomFamily E r p v σ := by
  refine ⟨x,hx,?_⟩
  ext l
  constructor
  · rintro ⟨hl,q⟩
    exact ⟨hx.trans (path_sub E r p root h σ q),hl,bottom_lift E r p root v h σ q hx⟩
  · rintro ⟨_,hl,q⟩
    exact ⟨hl,lift_forget q⟩

include cut

private theorem upper_at (x : V) (hx : above E v x) :
    wholeAt E r p σ x = expand E v (topAt E r p v σ x) := by
  ext l
  constructor
  · rintro ⟨hl,q⟩
    by_cases hn : under E v l
    · refine .inl ⟨hn,hl,.inl rfl,?_⟩
      rcases hx with rfl | hx
      · exact .refl
      · exact top_lift E r p root v h σ (through E r p root u v h cut σ q hx hn).1 (.inl rfl)
    · exact .inr ⟨hn,.inr ⟨hn,hl⟩,top_lift E r p root v h σ q (.inr hn)⟩
  · rintro (⟨hn,hl,_,q⟩ | ⟨hn,(rfl | ⟨_,hl⟩),q⟩)
    · exact ⟨hl,(lift_forget q).trans (lower_root E r p root u v h cut σ hn)⟩
    · exact (hn .refl).elim
    · exact ⟨hl,lift_forget q⟩

private theorem recover_upper (x : V) (hx : above E v x) :
    collapse E v (wholeAt E r p σ x) = topAt E r p v σ x := by
  rw [upper_at E r p root u v h cut σ x hx]
  ext l
  constructor
  · rintro (⟨rfl,z,(⟨_,_,hv⟩ | ⟨hz,_⟩),hunder⟩ | ⟨hn,(⟨hl,_⟩ | ⟨_,hl⟩)⟩)
    · exact hv
    · exact (hz hunder).elim
    · exact (hn hl).elim
    · exact hl
  · intro hl
    by_cases he : l = v
    · subst l
      obtain ⟨z,hz,q⟩ := anchor E r p root h v
      have hz' := path_sub E r p root h σ (forced E r p σ q)
      exact .inl ⟨rfl,z,.inl ⟨hz',hz,hl⟩,hz'⟩
    · have hn := (hl.1.resolve_left he).1
      exact .inr ⟨hn,.inr ⟨hn,hl⟩⟩

/-- Collapsing every displayed cluster recovers the upper switched tree. -/
theorem top_projection :
    topFamily E r p v σ = collapse E v '' family E r p σ := by
  ext C
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,rfl⟩,recover_upper E r p root u v h cut σ x hx⟩
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    by_cases hx : under E v x
    · refine ⟨v,.inl rfl,?_⟩
      change collapse E v (wholeAt E r p σ x) = topAt E r p v σ v
      rw [← recover_upper E r p root u v h cut σ v (.inl rfl)]
      have single (y : V) (hy : under E v y) :
          collapse E v (wholeAt E r p σ y) = {v} := by
        ext l
        constructor
        · rintro (⟨he,_⟩ | ⟨hn,_,q⟩)
          · exact he
          · exact (hn (hy.trans (path_sub E r p root h σ q))).elim
        · rintro rfl
          obtain ⟨z,hz⟩ := witness E r p root h σ y
          exact .inl ⟨rfl,z,hz,hy.trans (path_sub E r p root h σ hz.2)⟩
      rw [single x hx,single v .refl]
    · exact ⟨x,.inr hx,recover_upper E r p root u v h cut σ x (.inr hx)⟩

/-- Selecting the wholly lower clusters recovers the lower switched tree. -/
theorem bottom_projection :
    bottomFamily E r p v σ = restrictBelow E v (family E r p σ) := by
  ext C
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨x,?_⟩,fun _ h' => h'.1⟩
    ext l
    constructor
    · rintro ⟨_,hl,q⟩
      exact ⟨hl,lift_forget q⟩
    · rintro ⟨hl,q⟩
      exact ⟨hx.trans (path_sub E r p root h σ q),hl,bottom_lift E r p root v h σ q hx⟩
  · rintro ⟨⟨x,rfl⟩,ha⟩
    by_cases hx : under E v x
    · exact lower_at E r p root v h σ x hx
    obtain ⟨l,hl⟩ := witness E r p root h σ x
    have q := (through E r p root u v h cut σ hl.2 hx (ha l hl)).1
    have he : wholeAt E r p σ x = wholeAt E r p σ v := by
      ext z
      constructor
      · intro hz
        exact ⟨hz.1,lower_root E r p root u v h cut σ (ha z hz)⟩
      · exact fun hz => ⟨hz.1,q.trans hz.2⟩
    change wholeAt E r p σ x ∈ _
    rw [he]
    exact lower_at E r p root v h σ v .refl

/-- Grafting the two restricted cluster families produces precisely the
original family. -/
theorem bridge_graft : family E r p σ =
    bottomFamily E r p v σ ∪ expand E v '' topFamily E r p v σ := by
  ext C
  constructor
  · rintro ⟨x,rfl⟩
    by_cases hx : under E v x
    · exact .inl (lower_at E r p root v h σ x hx)
    · exact .inr ⟨_,⟨x,.inr hx,rfl⟩,(upper_at E r p root u v h cut σ x (.inr hx)).symm⟩
  · rintro (hc | ⟨_,⟨x,hx,rfl⟩,rfl⟩)
    · rw [bottom_projection E r p root u v h cut σ] at hc
      exact hc.1
    · exact ⟨x,(upper_at E r p root u v h cut σ x hx).symm⟩

end TreeChildCount.Structural
