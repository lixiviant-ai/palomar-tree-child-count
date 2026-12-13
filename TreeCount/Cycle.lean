module
public import TreeCount.Graft

/-! Two-arm cycle blocks and level-one decompositions. -/

@[expose] public section
namespace TreeChildCount.Blocks

/-- A side leaf at each position of either arm, plus the reticulation leaf
`none`. Lengths count internal vertices, excluding the split and merge. -/
abbrev CycleLeaf (n : Bool → ℕ) := Option (Σ d, Fin (n d))

/-- Leaves below arm position `i` after retaining input `b`. -/
def arm (n : Bool → ℕ) (b d : Bool) (i : Fin (n d)) : Set (CycleLeaf n)
  | none => d = b
  | some ⟨e,j⟩ => e = d ∧ i.val ≤ j.val

/-- Whole-cycle, singleton and arm clusters of a switched cycle block. -/
def cycle (n : Bool → ℕ) (b : Bool) : Set (Set (CycleLeaf n)) :=
  {C | C = Set.univ ∨ (∃ l, C = {l}) ∨ ∃ d i, C = arm n b d i}

theorem cycle_rooted (n : Bool → ℕ) (b : Bool) : rooted (cycle n b) := by
  refine ⟨.inl rfl,fun l => .inr (.inl ⟨l,rfl⟩),?_⟩
  rintro C (rfl | ⟨l,rfl⟩ | ⟨d,i,rfl⟩)
  · exact ⟨none,trivial⟩
  · exact ⟨l,rfl⟩
  · exact ⟨some ⟨d,i⟩,rfl,le_rfl⟩

private theorem triangle_family (n : Bool → ℕ) (h : n false + n true = 1) (b : Bool) :
    cycle n b = {C | C = Set.univ ∨ ∃ l, C = {l}} := by
  ext C
  constructor
  · rintro (rfl | h' | ⟨d,i,rfl⟩)
    · exact .inl rfl
    · exact .inr h'
    have only : ∀ e (j : Fin (n e)), (⟨e,j⟩ : Σ a, Fin (n a)) = ⟨d,i⟩ := by
      intro e j
      have hi := i.isLt
      have hj := j.isLt
      have hd : e = d := by cases e <;> cases d <;> first | rfl | omega
      subst e
      have hi : j = i := Fin.ext (by cases d <;> omega)
      rw [hi]
    by_cases hd : d = b
    · left
      apply Set.eq_univ_of_forall
      rintro (_ | ⟨e,j⟩)
      · exact hd
      · rw [only e j]
        exact ⟨rfl,le_rfl⟩
    · right
      refine ⟨some ⟨d,i⟩,?_⟩
      ext l
      rcases l with _ | ⟨e,j⟩
      · exact iff_of_false hd (by simp)
      · rw [only e j]
        exact iff_of_true ⟨rfl,le_rfl⟩ rfl
  · rintro (h' | h')
    · exact .inl h'
    · exact .inr (.inl h')

private theorem distinguish (n : Bool → ℕ) (h : 2 ≤ n false + n true)
    (b c : Bool) (hb : 0 < n b) (hne : b ≠ c) : cycle n b ≠ cycle n c := by
  let i : Fin (n b) := ⟨n b - 1,by omega⟩
  let l : CycleLeaf n := some ⟨b,i⟩
  have hβ : none ∈ arm n b b i := rfl
  have hl : l ∈ arm n b b i := ⟨rfl,le_rfl⟩
  intro he
  have hm : arm n b b i ∈ cycle n c := by
    rw [← he]
    exact .inr (.inr ⟨b,i,rfl⟩)
  rcases hm with ht | ⟨x,hx⟩ | ⟨e,j,hj⟩
  · by_cases hb' : 1 < n b
    · have h0 : some ⟨b,⟨0,hb⟩⟩ ∈ arm n b b i := by rw [ht]; trivial
      have hi : n b - 1 ≤ 0 := h0.2
      omega
    · have hc : 0 < n c := by cases b <;> cases c <;> first | contradiction | omega
      have h0 : some ⟨c,⟨0,hc⟩⟩ ∈ arm n b b i := by rw [ht]; trivial
      exact hne h0.1.symm
  · rw [hx] at hβ hl
    have h1 : (none : CycleLeaf n) = x := hβ
    have h2 : l = x := hl
    have eh : (none : CycleLeaf n) = some ⟨b,i⟩ := h1.trans h2.symm
    contradiction
  · rw [hj] at hβ hl
    exact hne (hl.1.trans hβ)

/-- A nonempty pair of arms contributes one displayed family in the
triangle case and two otherwise. -/
theorem cycle_count (n : Bool → ℕ) (h : 0 < n false + n true) :
    Nat.card (Set.range (cycle n)) = 2 ^ (if n false + n true = 1 then 0 else 1 : ℕ) := by
  split
  · rename_i he
    have hr : Set.range (cycle n) = {cycle n false} := by
      ext C
      constructor
      · rintro ⟨b,rfl⟩
        exact (triangle_family n he b).trans (triangle_family n he false).symm
      · rintro rfl
        exact ⟨false,rfl⟩
    rw [hr]
    simp
  · rename_i he
    have h2 : 2 ≤ n false + n true := by omega
    have hi : Function.Injective (cycle n) := by
      intro b c hbc
      by_contra hne
      by_cases hb : 0 < n b
      · exact distinguish n h2 b c hb hne hbc
      · have hc : 0 < n c := by cases b <;> cases c <;> first | contradiction | omega
        exact distinguish n h2 c b hc (Ne.symm hne) hbc.symm
    rw [← Nat.card_congr (Equiv.ofInjective _ hi), Nat.card_eq_fintype_card]
    simp

end TreeChildCount.Blocks
