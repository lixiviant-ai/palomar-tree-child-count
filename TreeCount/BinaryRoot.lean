module
public import TreeCount.BinaryCore
public import TreeCount.Compressed
public import TreeCount.Root

@[expose] public section
namespace TreeChildCount
open Relation
variable {V ι : Type*} [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)

private theorem bypass {x y : Extended V ι}
    (h : ReflTransGen (fun u v => ¬ binaryKept opt u ∧ fullArc opt u v) x y)
    (z : Extended V ι) (hz : binaryKept opt z)
    (p : ReflTransGen (fullArc opt) x z) : ReflTransGen (fullArc opt) y z := by
  induction h with
  | refl => exact p
  | @tail u v _ e ih =>
    rcases ih.cases_head with he | ⟨w,hw,pw⟩
    · exact (e.1 (he.symm ▸ hz)).elim
    have he : v = w := by
      by_contra hn
      exact e.1 (.inl (.inr ⟨v,w,e.2,hw,hn⟩))
    exact he.symm ▸ pw

/-- The first surviving vertex reaches all live compressed vertices and has no parent. -/
theorem binary_rooted [Nonempty V] : ∃ root, binaryLive opt root ∧
    (∀ x, ¬ binaryArc opt x root) ∧ ∀ y, binaryLive opt y →
      ReflTransGen (binaryArc opt) root y := by
  obtain ⟨x,hx,_,hpath⟩ := rooted opt
  obtain ⟨u,hu,hs⟩ := finish_chain opt x hx
  have hp : ∀ y, binaryLive opt y → ReflTransGen (binaryArc opt) u y := by
    intro y hy
    exact (compressed_paths hu.2 hy.2).mpr (bypass opt hs y hy.2 (hpath y hy.1))
  refine ⟨u,hu,?_,hp⟩
  intro z hz
  have ho := binary_order opt z u hz
  have hle : ∀ w, ReflTransGen (binaryArc opt) u w → layer u ≤ layer w := by
    intro w hw
    induction hw with
    | refl => exact le_rfl
    | tail _ e ih => exact ih.trans (binary_order opt _ _ e).2.2.le
  exact (hle z (hp z ho.1)).not_gt ho.2.2

end TreeChildCount
