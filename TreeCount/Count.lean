module
public import TreeCount.Geometry

@[expose] public section
open Finset
namespace TreeChildCount
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)]

/-- Number of distinct cluster families as both parts of the switching vary. -/
noncomputable def displayed (opt : ι → Bool → Option V) : ℕ :=
  Nat.card (Set.range (fun p : (ι → Bool) × (V → Bool) => clusters opt p.1 p.2))

/-- Each attachment contributes one tree per bit vector on its occupied vertices. -/
theorem displayed_eq [DecidableEq ι] (opt : ι → Bool → Option V) (h : ∀ j, opt j false ≠ opt j true) :
    displayed opt = ∑ η : ι → Bool, 2 ^ #(occupied opt η) := by
  classical
  let ext (η : ι → Bool) (f : ↥(occupied opt η) → Bool) (v : V) :=
    if hv : v ∈ occupied opt η then f ⟨v,hv⟩ else false
  let F : (Σ η : ι → Bool, ↥(occupied opt η) → Bool) →
      Set.range (fun p : (ι → Bool) × (V → Bool) => clusters opt p.1 p.2) :=
    fun ⟨η,f⟩ => ⟨clusters opt η (ext η f), ⟨(η,ext η f),rfl⟩⟩
  have hf : Function.Bijective F := by
    constructor
    · rintro ⟨η,f⟩ ⟨ξ,g⟩ he
      have hh := (clusters_eq_iff opt h η ξ (ext η f) (ext ξ g)).mp (congrArg Subtype.val he)
      obtain ⟨rfl, hb⟩ := hh
      have : f = g := by
        funext v
        simpa [ext, v.property] using hb v.val v.property
      rw [this]
    · rintro ⟨_,⟨⟨η,b⟩,rfl⟩⟩
      refine ⟨⟨η,fun v => b v.val⟩, Subtype.ext ?_⟩
      apply (clusters_eq_iff opt h η η _ b).mpr
      exact ⟨rfl,fun v hv => by simp [ext,hv]⟩
  unfold displayed
  rw [← Nat.card_congr (Equiv.ofBijective F hf), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp

end TreeChildCount
