module
public import TreeCount.Binary

@[expose] public section
namespace TreeChildCount

variable {V ι : Type*} [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)

private theorem spine_unique (v : V) (k : ℕ) (x y : Node V ι)
    (a : fullArc opt (.inl (cutNode v k)) (.inl x))
    (b : fullArc opt (.inl (cutNode v k)) (.inl y)) : x = y := by
  simp [fullArc, arcsWith, backbone, cutNode, blockRoot, forkNode] at a b
  grind

private theorem spine_port (v : V) (k : ℕ)
    (h : binaryKept opt (.inl (cutNode v k))) :
    ∃ r t, cutNode v k = parentNode opt r t := by
  rcases h with (⟨l,he⟩ | ⟨x,y,hx,hy,hn⟩) | ⟨r,he⟩
  · cases he
  · rcases x with x | r
    · rcases y with y | r
      · exact (hn (congrArg Sum.inl (spine_unique opt v k x y hx hy))).elim
      · obtain ⟨t,_,ht⟩ := hy
        exact ⟨r,t,ht⟩
    · obtain ⟨t,_,ht⟩ := hx
      exact ⟨r,t,ht⟩
  · cases he

/-- After compression there are at most seven vertices per vertex or
item index. Every surviving spine position is a reticulation input. -/
theorem binary_size :
    Nat.card {x // binaryLive opt x} ≤ 7 * (Fintype.card V + Fintype.card ι) := by
  let Code := Label V ι ⊕ (V ⊕ ι) ⊕ (V ⊕ ι) ⊕ (V ⊕ ι) ⊕ ((V ⊕ ι) × Bool)
  let f : Code → Extended V ι := Sum.elim (fun l => .inl (tip l))
    (Sum.elim (fun u => .inl (blockRoot u)) (Sum.elim (fun u => .inl (forkNode u))
      (Sum.elim Sum.inr (fun p => .inl (parentNode opt p.1 p.2)))))
  have hex (x : {x // binaryLive opt x}) : ∃ c, f c = x.val := by
    rcases x with ⟨((l | (u | (⟨v,k⟩ | u))) | r),hx⟩
    · exact ⟨.inl l,rfl⟩
    · exact ⟨.inr (.inl u),rfl⟩
    · obtain ⟨r,t,he⟩ := spine_port opt v k hx.2
      exact ⟨.inr (.inr (.inr (.inr (r,t)))),congrArg Sum.inl he.symm⟩
    · exact ⟨.inr (.inr (.inl u)),rfl⟩
    · exact ⟨.inr (.inr (.inr (.inl r))),rfl⟩
  choose g hg using hex
  have hinj : Function.Injective g := by
    intro x y h
    exact Subtype.ext ((hg x).symm.trans ((congrArg f h).trans (hg y)))
  refine (Nat.card_le_card_of_injective g hinj).trans ?_
  simp [Code,Label,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_prod]
  omega

/-- The query network has at most seven times the sum of the number of
vertices of the input graph and its square. -/
theorem query_size [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.card {x // binaryLive (route G) x} ≤ 7 * (Fintype.card V + Fintype.card V ^ 2) :=
  (binary_size (route G)).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (item_card_le G) _))

end TreeChildCount
