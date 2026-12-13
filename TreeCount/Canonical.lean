module

public import TreeCount.Predicate
public import Mathlib.Order.PiLex
public import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section

namespace TreeChildCount

variable {R : Type*}

/-- Flipping the first bit while keeping the second fixed violates at
least one of their ordered constraints. Only distinct coordinates are used. -/
def forcesFlip (B : Option R → Bool → Option R → Bool → Prop) (σ : R → Bool) (i j : R) : Prop :=
  i ≠ j ∧ (¬ B (some i) (!(σ i)) (some j) (σ j) ∨
    ¬ B (some j) (σ j) (some i) (!(σ i)))

/-- Flip the pivot and every coordinate reachable from it by forced flips. -/
noncomputable def flipClosure (B : Option R → Bool → Option R → Bool → Prop)
    (σ : R → Bool) (i j : R) : Bool := by
  classical
  exact if Relation.ReflTransGen (forcesFlip B σ) i j then !(σ j) else σ j

/-- An assignment is earlier when its first differing bit is false. -/
def earlier [LinearOrder R] (τ σ : R → Bool) : Prop :=
  ∃ i, τ i = false ∧ σ i = true ∧ ∀ j < i, τ j = σ j

/-- No true pivot has a forced-flip closure that avoids all earlier
positions and passes every binary constraint. -/
def canonical [LinearOrder R] (B : Option R → Bool → Option R → Bool → Prop)
    (σ : R → Bool) : Prop :=
  ∀ i, σ i = true →
    (∀ j < i, ¬ Relation.ReflTransGen (forcesFlip B σ) i j) →
      ¬ meets B (flipClosure B σ i)

private lemma bool_diff {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private lemma forced {B : Option R → Bool → Option R → Bool → Prop} {τ σ : R → Bool}
    (ht : meets B τ) {i j : R} (hi : τ i ≠ σ i)
    (hr : Relation.ReflTransGen (forcesFlip B σ) i j) : τ j ≠ σ j := by
  induction hr with
  | refl => exact hi
  | @tail j k _ h ih =>
    intro hk
    rcases h.2 with h | h
    · apply h
      rw [← bool_diff ih, ← hk]
      exact ht (some j) (some k)
    · apply h
      rw [← bool_diff ih, ← hk]
      exact ht (some k) (some j)

private lemma closure_meets {B : Option R → Bool → Option R → Bool → Prop} {τ σ : R → Bool}
    (hs : meets B σ) (ht : meets B τ) {i : R} (hi : τ i ≠ σ i) :
    meets B (flipClosure B σ i) := by
  classical
  let P := Relation.ReflTransGen (forcesFlip B σ) i
  have yes (j : R) (hj : P j) : flipClosure B σ i j = τ j := by
    rw [flipClosure, ite_eq_left hj, bool_diff (forced ht hi hj)]
  have no (j : R) (hj : ¬ P j) : flipClosure B σ i j = σ j := by
    rw [flipClosure, ite_eq_right hj]
  have cross (j k : R) (hj : P j) (hk : ¬ P k) :
      B (some j) (τ j) (some k) (σ k) ∧ B (some k) (σ k) (some j) (τ j) := by
    rw [bool_diff (forced ht hi hj)]
    have hne : j ≠ k := fun e => hk (e ▸ hj)
    constructor
    · by_contra h
      exact hk (hj.tail ⟨hne,.inl h⟩)
    · by_contra h
      exact hk (hj.tail ⟨hne,.inr h⟩)
  intro a b
  cases a with
  | none =>
    cases b with
    | none => exact hs none none
    | some k =>
      change B none false (some k) (flipClosure B σ i k)
      by_cases hk : P k
      · rw [yes k hk]; exact ht none (some k)
      · rw [no k hk]; exact hs none (some k)
  | some j =>
    cases b with
    | none =>
      change B (some j) (flipClosure B σ i j) none false
      by_cases hj : P j
      · rw [yes j hj]; exact ht (some j) none
      · rw [no j hj]; exact hs (some j) none
    | some k =>
      change B (some j) (flipClosure B σ i j) (some k) (flipClosure B σ i k)
      by_cases hj : P j <;> by_cases hk : P k
      · rw [yes j hj, yes k hk]; exact ht (some j) (some k)
      · rw [yes j hj, no k hk]; exact (cross j k hj hk).1
      · rw [no j hj, yes k hk]; exact (cross k j hk hj).2
      · rw [no j hj, no k hk]; exact hs (some j) (some k)

/-- On a satisfying assignment, the forced-flip test is equivalent to
having no lexicographically earlier satisfying assignment. -/
theorem canonical_iff [LinearOrder R] (B : Option R → Bool → Option R → Bool → Prop)
    (σ : R → Bool) (h : meets B σ) :
    canonical B σ ↔ ∀ τ, meets B τ → ¬ earlier τ σ := by
  classical
  constructor
  · rintro hc τ ht ⟨i,htf,hst,hlt⟩
    have hi : τ i ≠ σ i := by simp [htf,hst]
    exact hc i hst (fun j hj hr => forced ht hi hr (hlt j hj)) (closure_meets h ht hi)
  · intro hc i hi hprev ht
    apply hc _ ht
    refine ⟨i,?_,hi,?_⟩
    · rw [flipClosure, ite_eq_left Relation.ReflTransGen.refl, hi]
      rfl
    · intro j hj
      rw [flipClosure, ite_eq_right (hprev j hj)]

private lemma earlier_lt [LinearOrder R] (τ σ : R → Bool) :
    earlier τ σ ↔ toLex τ < toLex σ := by
  constructor
  · rintro ⟨i,hf,ht,h⟩
    exact ⟨i,h,show τ i < σ i by rw [hf,ht]; decide⟩
  · rintro ⟨i,h,hl⟩
    change τ i < σ i at hl
    refine ⟨i,?_,?_,h⟩ <;> cases ha : τ i <;> cases hb : σ i <;> simp_all <;>
      exact (by decide : ¬ true < false) hl

/-- Every nonempty family of assignments on finitely many linearly
ordered coordinates has a unique lexicographically first member. -/
theorem first_unique [Fintype R] [LinearOrder R] (S : Set (R → Bool)) (h : S.Nonempty) :
    ∃! σ, σ ∈ S ∧ ∀ τ ∈ S, ¬ earlier τ σ := by
  classical
  obtain ⟨σ,hs,hm⟩ := Set.exists_min_image S toLex (Set.toFinite _) h
  refine ⟨σ,⟨hs,fun τ ht he => (not_lt_of_ge (hm τ ht)) ((earlier_lt τ σ).mp he)⟩,?_⟩
  rintro τ ⟨ht,he⟩
  apply toLex.injective
  exact le_antisymm (le_of_not_gt fun hlt => he σ hs ((earlier_lt σ τ).mpr hlt)) (hm τ ht)

/-- If each constraint system describes exactly the assignments with
the same image as its reference assignment, one canonical assignment
survives per distinct image. -/
theorem canonical_count {R Y : Type*} [Fintype R] [LinearOrder R] (f : (R → Bool) → Y)
    (B : (R → Bool) → Option R → Bool → Option R → Bool → Prop)
    (hf : ∀ σ τ, meets (B σ) τ ↔ f τ = f σ) :
    Nat.card (Set.range f) = Nat.card {σ : R → Bool // canonical (B σ) σ} := by
  let g : {σ : R → Bool // canonical (B σ) σ} → Set.range f :=
    fun σ => ⟨f σ.val,σ.val,rfl⟩
  have hb : Function.Bijective g := by
    constructor
    · rintro ⟨σ,hs⟩ ⟨τ,ht⟩ he
      have h : f σ = f τ := congrArg Subtype.val he
      have hm := canonical_iff (B σ) σ ((hf σ σ).mpr rfl) |>.mp hs
      have hn := canonical_iff (B τ) τ ((hf τ τ).mpr rfl) |>.mp ht
      apply Subtype.ext
      apply toLex.injective
      exact le_antisymm
        (le_of_not_gt fun hlt => hm τ ((hf σ τ).mpr h.symm) ((earlier_lt τ σ).mpr hlt))
        (le_of_not_gt fun hlt => hn σ ((hf τ σ).mpr h) ((earlier_lt σ τ).mpr hlt))
    · rintro ⟨_,σ,rfl⟩
      obtain ⟨τ,⟨ht,hm⟩,_⟩ := first_unique {τ | f τ = f σ} ⟨σ,rfl⟩
      refine ⟨⟨τ,?_⟩,Subtype.ext ht⟩
      apply (canonical_iff _ _ ((hf τ τ).mpr rfl)).mpr
      exact fun ρ hr => hm ρ (((hf τ ρ).mp hr).trans ht)
  exact (Nat.card_congr (Equiv.ofBijective g hb)).symm

end TreeChildCount
