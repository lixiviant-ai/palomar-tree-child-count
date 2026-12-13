module
public import TreeCount.Display

@[expose] public section
namespace TreeChildCount.Structural
open Relation

variable {V W : Type} (e : V ≃ W)
  (E : V → V → Prop) (F : W → W → Prop) (a : ∀ x y, E x y ↔ F (e x) (e y))

/-- Counting directly on an adjacency relation, with neither a switching
description nor reticulation indices supplied to the oracle. -/
noncomputable def displayCount : ℕ := Nat.card {C // ∃ S u, displays E S u C}

theorem display_count {R : Type} (r : R → V) (p : R → Bool → V) (o : V)
    (h : BinaryTC E r p o) : displayCount E = count E r p := by
  have he : {C | ∃ S u, displays E S u C} = Set.range (family E r p) := by
    ext C
    exact display_iff E r p o h C
  exact congrArg (fun s : Set (Set (Set V)) => Nat.card s) he

private theorem reach_map {S : W → W → Prop} {x y : V} :
    ReflTransGen (fun i j => S (e i) (e j)) x y ↔ ReflTransGen S (e x) (e y) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail h
  · suffices ∀ z, ReflTransGen S (e x) z →
        ReflTransGen (fun i j => S (e i) (e j)) x (e.symm z) by
      simpa using this (e y)
    intro z h
    induction h with
    | refl => rw [e.symm_apply_apply]
    | tail _ h ih => exact ih.tail (by simpa)

private def pull (C : Set (Set W)) : Set (Set V) := {A | e '' A ∈ C}

private theorem cancel (C : Set (Set W)) : pull e.symm (pull e C) = C := by
  ext A
  simp [pull, Set.image_image]

include a in
private theorem pull_display {C : Set (Set W)} (h : ∃ S u, displays F S u C) :
    ∃ S u, displays E S u (pull e C) := by
  obtain ⟨S,u,h₁,h₂,h₃,h₄,h₅,rfl⟩ := h
  have le (x : V) : leaf E x ↔ leaf F (e x) := by
    unfold leaf
    rw [← e.forall_congr_right]
    simp only [a]
  refine ⟨fun x y => S (e x) (e y),e.symm u,
    fun x y h => (a x y).mpr (h₁ _ _ h),
    fun _ _ _ h k => e.injective (h₂ _ _ _ h k),
    fun x h => h₃ _ (by simpa using h),?_,?_,?_⟩
  · intro l hl
    rw [reach_map]
    simpa using h₄ _ ((le _).mp hl)
  · intro x y h
    obtain ⟨hx,l,hl,hy⟩ := h₅ _ _ h
    exact ⟨(reach_map e).mpr (by simpa),e.symm l,(le _).mpr (by simpa),
      (reach_map e).mpr (by simpa)⟩
  · ext D
    simp only [pull,Set.mem_ofPred,reach_map,e.apply_symm_apply,le]
    rw [← e.exists_congr_right]
    refine exists_congr fun x => and_congr_right fun _ => and_congr ?_ ?_
    · rw [← e.exists_congr_right]
    · rw [Set.ext_iff,Set.ext_iff,← e.forall_congr_right]
      simp

include a in
theorem relabel : displayCount E = displayCount F := by
  have b (x y) : F x y ↔ E (e.symm x) (e.symm y) := by simp [a]
  symm
  refine Nat.card_congr (show {C // ∃ S u, displays F S u C} ≃
    {C // ∃ S u, displays E S u C} from ⟨fun C => ⟨_,pull_display e E F a C.property⟩,
      fun C => ⟨_,pull_display e.symm F E b C.property⟩,
      fun C => Subtype.ext (cancel e C.val), fun C => Subtype.ext (cancel e.symm C.val)⟩)

end TreeChildCount.Structural
