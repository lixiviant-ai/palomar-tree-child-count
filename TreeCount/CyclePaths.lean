module
public import TreeCount.Cycle
public import TreeCount.GraftPaths

/-! The two-arm formula from switched paths, with the merge suppressed. -/

@[expose] public section
namespace TreeChildCount.Blocks

open Relation

/-- A split vertex, internal arm positions, and all labelled leaves. -/
abbrev CycleNode (n : Bool → ℕ) := Option ((Σ d, Fin (n d)) ⊕ CycleLeaf n)

variable (n : Bool → ℕ) (b : Bool)

/-- Internal position on one arm. -/
abbrev side (d : Bool) (i : Fin (n d)) : CycleNode n := some (.inl ⟨d,i⟩)

/-- Leaf code in the switched cycle. -/
abbrev endLeaf (l : CycleLeaf n) : CycleNode n := some (.inr l)

/-- After input selection and contraction of the merge into its leaf,
both arms retain their side leaves. Only the selected arm leads to the
merge leaf. If that arm is empty, the split leads directly to the leaf. -/
def cycleArc (x y : CycleNode n) : Prop :=
  (∃ d, ∃ i : Fin (n d), i.val = 0 ∧ x = none ∧ y = side n d i) ∨
  (∃ d, ∃ i j : Fin (n d), i.val + 1 = j.val ∧ x = side n d i ∧ y = side n d j) ∨
  (∃ d i, x = side n d i ∧ y = endLeaf n (some ⟨d,i⟩)) ∨
  (∃ i : Fin (n b), i.val + 1 = n b ∧ x = side n b i ∧ y = endLeaf n none) ∨
  (n b = 0 ∧ x = none ∧ y = endLeaf n none)

private def under : CycleNode n → Set (CycleLeaf n)
  | none => Set.univ
  | some (.inl ⟨d,i⟩) => arm n b d i
  | some (.inr l) => {l}

private theorem mono_arc {x y : CycleNode n} (h : cycleArc n b x y) :
    under n b y ⊆ under n b x := by
  rcases h with ⟨d,i,_,rfl,rfl⟩ | ⟨d,i,j,hij,rfl,rfl⟩ | ⟨d,i,rfl,rfl⟩ |
    ⟨i,_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
  · exact Set.subset_univ _
  · rintro (_ | ⟨e,k⟩) hm
    · exact hm
    · exact ⟨hm.1,(Nat.le_of_succ_le (le_of_eq hij)).trans hm.2⟩
  · rintro l hl
    obtain rfl : l = some ⟨d,i⟩ := hl
    exact ⟨rfl,le_rfl⟩
  · rintro l hl
    obtain rfl : l = none := hl
    exact rfl
  · exact Set.subset_univ _

private theorem along (d : Bool) (i j : Fin (n d)) (h : i.val ≤ j.val) :
    ReflTransGen (cycleArc n b) (side n d i) (side n d j) := by
  rcases j with ⟨m,hm⟩
  change i.val ≤ m at h
  induction m with
  | zero =>
    have he : i = ⟨0,hm⟩ := Fin.ext (by simp only; omega)
    rw [he]
  | succ m ih =>
    by_cases he : i.val = m + 1
    · have he' : i = ⟨m+1,hm⟩ := Fin.ext he
      rw [he']
    exact .tail (ih (by omega) (by omega)) (.inr (.inl ⟨d,_,_,rfl,rfl,rfl⟩))

private theorem to_merge (i : Fin (n b)) :
    ReflTransGen (cycleArc n b) (side n b i) (endLeaf n none) := by
  have hi := i.isLt
  let j : Fin (n b) := ⟨n b - 1,by omega⟩
  have h : j.val + 1 = n b := by unfold j; simp only; omega
  exact .tail (along n b b i j (by omega)) (.inr (.inr (.inr (.inl ⟨j,h,rfl,rfl⟩))))

private theorem to_side (d : Bool) (i : Fin (n d)) :
    ReflTransGen (cycleArc n b) none (side n d i) := by
  have hi := i.isLt
  let j : Fin (n d) := ⟨0,by omega⟩
  exact .head (.inl ⟨d,j,rfl,rfl,rfl⟩) (along n b d j i (Nat.zero_le _))

private theorem below_eq (x : CycleNode n) :
    {l | ReflTransGen (cycleArc n b) x (endLeaf n l)} = under n b x := by
  ext l
  constructor
  · intro q
    have h : ∀ y, ReflTransGen (cycleArc n b) x y → under n b y ⊆ under n b x := by
      intro y hy
      induction hy with
      | refl => exact Set.Subset.rfl
      | tail _ e ih => exact (mono_arc n b e).trans ih
    exact h (endLeaf n l) q rfl
  · intro h
    rcases x with _ | (⟨d,i⟩ | z)
    · rcases l with _ | ⟨e,j⟩
      · by_cases hb : n b = 0
        · exact .single (.inr (.inr (.inr (.inr ⟨hb,rfl,rfl⟩))))
        · let i : Fin (n b) := ⟨0,by omega⟩
          exact (to_side n b b i).trans (to_merge n b i)
      · exact .tail (to_side n b e j) (.inr (.inr (.inl ⟨e,j,rfl,rfl⟩)))
    · rcases l with _ | ⟨e,j⟩
      · obtain rfl : d = b := h
        exact to_merge n _ i
      · obtain ⟨rfl,hj⟩ := (show e = d ∧ i.val ≤ j.val from h)
        exact .tail (along n b _ i j hj) (.inr (.inr (.inl ⟨_,j,rfl,rfl⟩)))
    · obtain rfl : l = z := h
      exact ReflTransGen.refl

/-- The cut-position cycle formula agrees with the actual path clusters. -/
theorem cycle_paths : paths (cycleArc n b) (endLeaf n) = cycle n b := by
  ext C
  constructor
  · rintro ⟨x,rfl⟩
    rw [below_eq]
    rcases x with _ | (⟨d,i⟩ | z)
    · exact .inl rfl
    · exact .inr (.inr ⟨d,i,rfl⟩)
    · exact .inr (.inl ⟨z,rfl⟩)
  · rintro (rfl | ⟨l,rfl⟩ | ⟨d,i,rfl⟩)
    · exact ⟨none,(below_eq n b none).symm⟩
    · exact ⟨endLeaf n l,(below_eq n b (endLeaf n l)).symm⟩
    · exact ⟨side n d i,(below_eq n b (side n d i)).symm⟩

end TreeChildCount.Blocks
