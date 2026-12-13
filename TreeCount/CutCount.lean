module
public import TreeCount.CutParts

/-! Counting at a bridge using independent switching choices. -/

@[expose] public section
namespace TreeChildCount.Structural

variable {V R : Type*} (E : V → V → Prop) (r : R → V) (p : R → Bool → V)
  (root u v : V)

private theorem same_region (A : V → Prop) (σ τ : R → Bool)
    (ha : ∀ i, A (r i) → σ i = τ i) :
    induced (switched E r p σ) A = induced (switched E r p τ) A := by
  funext x y
  apply propext
  constructor
  · rintro ⟨(e | ⟨i,rfl,rfl⟩),hx,hy⟩
    · exact ⟨.inl e,hx,hy⟩
    · exact ⟨.inr ⟨i,by rw [ha i hy],rfl⟩,hx,hy⟩
  · rintro ⟨(e | ⟨i,rfl,rfl⟩),hx,hy⟩
    · exact ⟨.inl e,hx,hy⟩
    · exact ⟨.inr ⟨i,by rw [ha i hy],rfl⟩,hx,hy⟩

variable (h : BinaryTC E r p root) (cut : Bridge E u v)
include h cut

/-- Every pair of upper and lower switchings can be realized simultaneously.
The only shared vertex is the bridge head, which has no choice bit. -/
theorem splice (σ τ : R → Bool) :
    ∃ ρ, topFamily E r p v ρ = topFamily E r p v σ ∧
      bottomFamily E r p v ρ = bottomFamily E r p v τ := by
  classical
  let ρ (i : R) := if under E v (r i) then τ i else σ i
  refine ⟨ρ,?_,?_⟩
  · have hu : ∀ i, above E v (r i) → ρ i = σ i := by
      rintro i (he | hn)
      · exact ((bridge_ordinary E r p root u v h cut).2 ⟨i,he⟩).elim
      · simp [ρ,hn]
    unfold topFamily
    rw [same_region E r p _ _ _ hu]
  · have hl : ∀ i, under E v (r i) → ρ i = τ i := fun i hi => by simp [ρ,hi]
    unfold bottomFamily
    rw [same_region E r p _ _ _ hl]

/-- At any undirected bridge of a binary tree-child network, the number of
distinct displayed families factors into the count above (with the bridge
head as a new leaf) and the count on its induced descendant region. -/
theorem bridge_count : count E r p =
    Nat.card (Set.range (topFamily E r p v)) * Nat.card (Set.range (bottomFamily E r p v)) := by
  let f : Set.range (family E r p) →
      Set.range (topFamily E r p v) × Set.range (bottomFamily E r p v) :=
    fun C => (⟨collapse E v '' C.val,by
      obtain ⟨σ,hs⟩ := C.property
      exact ⟨σ,by rw [← hs,top_projection E r p root u v h cut σ]⟩⟩,
      ⟨restrictBelow E v C.val,by
        obtain ⟨σ,hs⟩ := C.property
        exact ⟨σ,by rw [← hs,bottom_projection E r p root u v h cut σ]⟩⟩)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨_,⟨σ,rfl⟩⟩ ⟨_,⟨τ,rfl⟩⟩ he
      have hu : topFamily E r p v σ = topFamily E r p v τ := by
        rw [top_projection E r p root u v h cut σ,top_projection E r p root u v h cut τ]
        exact congrArg (fun z => z.1.val) he
      have hl : bottomFamily E r p v σ = bottomFamily E r p v τ := by
        rw [bottom_projection E r p root u v h cut σ,bottom_projection E r p root u v h cut τ]
        exact congrArg (fun z => z.2.val) he
      apply Subtype.ext
      change family E r p σ = family E r p τ
      rw [bridge_graft E r p root u v h cut σ,bridge_graft E r p root u v h cut τ,hu,hl]
    · rintro ⟨⟨_,⟨σ,rfl⟩⟩,⟨_,⟨τ,rfl⟩⟩⟩
      obtain ⟨ρ,hu,hl⟩ := splice E r p root u v h cut σ τ
      refine ⟨⟨_,ρ,rfl⟩,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
      · exact (top_projection E r p root u v h cut ρ).symm.trans hu
      · exact (bottom_projection E r p root u v h cut ρ).symm.trans hl
  unfold count
  rw [Nat.card_congr (Equiv.ofBijective f hf),Nat.card_prod]

end TreeChildCount.Structural
