module

public import TreeCount.Basic
public import Mathlib.Data.List.ProdSigma

@[expose] public section
namespace TreeChildCount
open Relation

variable {α : Type*}

/-- The pivot, row and column of each table update. A right fold over
the pivots processes them in reverse enumeration order. -/
def warshallUpdates (L : List α) : List (α × α × α) :=
  L.reverse ×ˢ (L ×ˢ L)

variable [DecidableEq α]

/-- One full pass reads a fixed table and writes one entry at a time into
a second table. Each cell tests the old path and the path via the pivot. -/
def warshallPass (L : List α) (k : α) (T : α × α → Bool) : α × α → Bool :=
  (L.product L).foldl
    (fun U p => Function.update U p (T p || (T (p.1,k) && T (k,p.2)))) T

/-- Initialise with the diagonal and the given relation. Process one
pivot at a time, materialising every cell of the next table. -/
def warshall (r : α → α → Prop) [DecidableRel r] (L : List α) (i j : α) : Bool :=
  (L.foldr (warshallPass L) (fun p => decide (p.1 = p.2 ∨ r p.1 p.2))) (i,j)

omit [DecidableEq α] in
/-- The update schedule has at most `n³` cells for a duplicate-free list
of vertices in an `n`-element type. Initialisation is separate. -/
theorem warshall_cost [Fintype α] (L : List α) (h : L.Nodup) :
    (warshallUpdates L).length ≤ (Fintype.card α)^3 := by
  classical
  have hle : L.length ≤ Fintype.card α := by
    simpa [List.toFinset_card_of_nodup h] using Finset.card_le_univ L.toFinset
  rw [warshallUpdates, List.length_product, List.length_reverse, List.length_product,
    ← mul_assoc, ← pow_two, ← pow_succ]
  exact Nat.pow_le_pow_left hle _

private lemma fill_cells {β : Type*} [DecidableEq β] (f : β → Bool) (l : List β)
    (T : β → Bool) (p : β) (hp : p ∈ l ∨ T p = f p) :
    (l.foldl (fun U q => Function.update U q (f q)) T) p = f p := by
  induction l generalizing T with
  | nil => exact hp.resolve_left (by simp)
  | cons q l ih =>
    apply ih
    by_cases he : p = q
    · exact .inr (by simp [he])
    · simpa [List.mem_cons,he,Function.update_of_ne he] using hp

private lemma pass_iff (L : List α) (hl : ∀ i, i ∈ L) (k : α) (T : α × α → Bool) (i j : α) :
    warshallPass L k T (i,j) = true ↔
      T (i,j) = true ∨ T (i,k) = true ∧ T (k,j) = true := by
  have h := fill_cells (fun p : α × α => T p || (T (p.1,k) && T (k,p.2)))
    (L.product L) T (i,j) (.inl (List.mem_product.mpr ⟨hl i,hl j⟩))
  unfold warshallPass
  rw [h]
  simp

private lemma table_spec (r : α → α → Prop) [DecidableRel r]
    (L : List α) (hl : ∀ i, i ∈ L) (P : List α) :
    let T := P.foldr (warshallPass L) (fun p => decide (p.1 = p.2 ∨ r p.1 p.2))
    (∀ i j, T (i,j) = true → ReflTransGen r i j) ∧
    (∀ i j, i = j ∨ r i j → T (i,j) = true) ∧
    (∀ k ∈ P, ∀ i j, T (i,k) = true → T (k,j) = true → T (i,j) = true) := by
  induction P with
  | nil =>
    simp only [List.foldr_nil, decide_eq_true_eq]
    refine ⟨?_,fun _ _ h => h,by simp⟩
    rintro i j (rfl | h)
    · exact .refl
    · exact .single h
  | cons p P ih =>
    obtain ⟨sound,base,close⟩ := ih
    simp only [List.foldr_cons, pass_iff L hl, List.mem_cons]
    refine ⟨?_,fun i j h => .inl (base i j h),?_⟩
    · rintro i j (h | ⟨h₁,h₂⟩)
      · exact sound i j h
      · exact (sound i p h₁).trans (sound p j h₂)
    · rintro k (rfl | hk) i j (h | ⟨a,b⟩) (g | ⟨c,d⟩)
      · exact .inr ⟨h,g⟩
      · exact .inr ⟨h,d⟩
      · exact .inr ⟨a,g⟩
      · exact .inr ⟨a,d⟩
      · exact .inl (close k hk i j h g)
      · exact .inr ⟨close k hk i p h c,d⟩
      · exact .inr ⟨a,close k hk p j b g⟩
      · exact .inr ⟨a,d⟩

/-- Given an enumeration covering the vertex type, the final Boolean
table decides reflexive transitive reachability, including isolated vertices. -/
theorem warshall_iff (r : α → α → Prop) [DecidableRel r]
    (L : List α) (hL : ∀ i, i ∈ L) (i j : α) :
    warshall r L i j = true ↔ ReflTransGen r i j := by
  obtain ⟨sound,base,close⟩ := table_spec r L hL L
  refine ⟨sound i j,?_⟩
  intro h
  induction h with
  | refl => exact base _ _ (.inl rfl)
  | @tail k j _ e ih => exact close k (hL k) i j ih (base _ _ (.inr e))

end TreeChildCount
