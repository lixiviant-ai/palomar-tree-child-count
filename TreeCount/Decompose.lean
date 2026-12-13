module
public import TreeCount.LevelBlock

/-! Recursive factorisation and local switching budget, with no decomposition input. -/

@[expose] public section
namespace TreeChildCount.Structural

variable {V R : Type*} (E : V → V → Prop) (r : R → V) (p : R → Bool → V)
    (root : V) (h : BinaryTC E r p root)

include h in
theorem cut_sizes (u v : V) (cut : Bridge E u v) (hn : ¬ leaf E v) :
    Nat.card (Subtype (above E v)) < Nat.card V ∧
    Nat.card (Subtype (under E v)) < Nat.card V ∧
    Nat.card (Subtype (above E v)) + Nat.card (Subtype (under E v)) = Nat.card V + 1 := by
  let _ : Finite V := Set.finite_univ_iff.mp h.1
  let A : Set V := {x | above E v x}
  let B : Set V := {x | under E v x}
  have hu : A ∪ B = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : under E v x
    · exact .inr hx
    · exact .inl (.inr hx)
  have hi : A ∩ B = {v} := by
    ext x
    constructor
    · rintro ⟨(rfl | hn'),hx⟩
      · rfl
      · exact (hn' hx).elim
    · rintro rfl
      exact ⟨.inl rfl,.refl⟩
  have hs := Set.ncard_union_add_ncard_inter A B
  rw [hu,hi,Set.ncard_univ,Set.ncard_singleton] at hs
  refine ⟨Set.ncard_lt_card (s := A) ?_,Set.ncard_lt_card (s := B) ?_,hs.symm⟩
  · intro he
    obtain ⟨y,e,_⟩ := h.2.2.2.2.2.2.2.2.2 v hn
    have hy : y ∈ A := he.symm ▸ Set.mem_univ y
    rcases hy with rfl | hy
    · exact no_reverse E r p root h e .refl
    · exact hy (.single e)
  · intro he
    have hu' : u ∈ B := he.symm ▸ Set.mem_univ u
    exact no_reverse E r p root h cut.1 hu'

include h in
theorem card_two : 2 ≤ Nat.card V := by
  let _ : Finite V := Set.finite_univ_iff.mp h.1
  obtain ⟨y,e,_⟩ := h.2.2.2.2.2.2.2.2.2 root h.2.2.2.2.2.2.2.1
  have ne : root ≠ y := by
    rintro rfl
    exact h.2.2.2.2.1 root e
  have he := Set.ncard_le_card ({root,y} : Set V)
  rw [Set.ncard_pair ne] at he
  exact he

/-- Each row lists a genuine unsplittable network's vertex count, switching
space size and number of distinct displayed families, in this order. -/
def PieceEvidence (k : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  ∃ (X I : Type) (e : X → X → Prop) (f : I → X) (g : I → Bool → X) (a : X),
    BinaryTC e f g a ∧ Unsplit e ∧ AtLevel e f k ∧
    t = (Nat.card X, Nat.card (I → Bool), count e f g)

/-- An arbitrary finite network at level k can be factored by recursively
cutting bridges. Each resulting piece has at most two to the k switchings.
Total piece sizes, local switchings and vertex visits for exhaustive local
enumeration are bounded independently of any supplied decomposition. -/
theorem decompose {X I : Type} (D : X → X → Prop) (f : I → X) (g : I → Bool → X)
    (a : X) (hd : BinaryTC D f g a) (k : ℕ) (hk : AtLevel D f k) :
    ∃ L : List (ℕ × ℕ × ℕ),
      (∀ t ∈ L, PieceEvidence k t ∧ t.2.1 ≤ 2 ^ k) ∧
      (L.map Prod.fst).sum ≤ 2 * (Nat.card X - 1) ∧
      (L.map (fun t => t.2.1)).sum ≤ (Nat.card X - 1) * 2 ^ k ∧
      (L.map (fun t => t.1 * t.2.1)).sum ≤ 2 * (Nat.card X - 1) * 2 ^ k ∧
      (L.map (fun t => t.2.2)).prod = count D f g := by
  classical
  by_cases hs : Unsplit D
  · have size := card_two D f g a hd
    let _ : Finite X := Set.finite_univ_iff.mp hd.1
    let _ : Finite I := Finite.of_injective f hd.2.2.1
    have hb : Nat.card (I → Bool) ≤ 2 ^ k := by
      rw [Nat.card_fun,Nat.card_eq_fintype_card,Fintype.card_bool]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (unsplit_bound D f g a hd hs k hk)
    refine ⟨[(Nat.card X,Nat.card (I → Bool),count D f g)],?_,?_,?_,?_,?_⟩
    · intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact ⟨⟨X,I,D,f,g,a,hd,hs,hk,rfl⟩,hb⟩
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      omega
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      exact hb.trans (Nat.le_mul_of_pos_left _ (by omega))
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      exact Nat.mul_le_mul (by omega) hb
    · simp
  · unfold Unsplit at hs
    push Not at hs
    obtain ⟨u,v,cut,hn⟩ := hs
    obtain ⟨h1,h2,he⟩ := cut_sizes D f g a hd u v cut hn
    obtain ⟨z,b,hU,hL,hp⟩ := cut_factor D f g a hd u v cut hn
    have hu := level_subgraph D f (above D v) k hk z (root_path _ _ _ _ hU)
    have hl := level_subgraph D f (under D v) k hk ⟨v,.refl⟩ (root_path _ _ _ _ hL)
    obtain ⟨U,eU,sU,wU,cU,dU⟩ := decompose _ _ _ _ hU k hu
    obtain ⟨L,eL,sL,wL,cL,dL⟩ := decompose _ _ _ _ hL k hl
    have hu' := card_two _ _ _ _ hU
    have hl' := card_two _ _ _ _ hL
    have hh : (Nat.card (Subtype (above D v)) - 1) +
        (Nat.card (Subtype (under D v)) - 1) = Nat.card X - 1 := by omega
    refine ⟨U ++ L,?_,?_,?_,?_,?_⟩
    · intro t ht
      exact (List.mem_append.mp ht).elim (eU t) (eL t)
    · rw [List.map_append,List.sum_append,← hh,mul_add]
      exact Nat.add_le_add sU sL
    · rw [List.map_append,List.sum_append,← hh,add_mul]
      exact Nat.add_le_add wU wL
    · rw [List.map_append,List.sum_append,← hh,mul_add,add_mul]
      exact Nat.add_le_add cU cL
    · rw [List.map_append,List.prod_append,dU,dL,hp]
termination_by Nat.card X
decreasing_by all_goals assumption

end TreeChildCount.Structural
