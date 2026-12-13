module
public import TreeCount.Binary

@[expose] public section
namespace TreeChildCount
open Relation
variable {V ι : Type*} [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)

theorem binary_tip (l : Label V ι) : binaryKept opt (.inl (tip l)) :=
  .inl (.inl ⟨l,rfl⟩)

theorem port_kept {x : Extended V ι} {k : V ⊕ ι} (h : fullArc opt x (.inr k)) :
    binaryKept opt x := by
  have hi : ∀ l, x ≠ .inl (tip l) := by
    rintro l rfl
    obtain ⟨t,_,ht⟩ := h
    rcases k with v|j
    · cases t <;> simp [tip, parentNode, blockRoot, cutNode] at ht
    · cases he : opt j t <;> simp [tip, parentNode, he, blockRoot, cutNode] at ht
  obtain ⟨y,hf,_⟩ := fixed_child opt x (arc_order opt _ _ h).1 hi
  exact .inl (.inr ⟨_,_,hf,h,by simp⟩)

theorem binary_parent (k : V ⊕ ι) (t : Bool) :
    binaryKept opt (.inl (parentNode opt k t)) :=
  port_kept opt (k := k) ⟨t, True.intro, rfl⟩

theorem binary_input (x : Extended V ι) (k : V ⊕ ι) :
    binaryArc opt x (.inr k) ↔ fullArc opt x (.inr k) := by
  constructor
  · rintro ⟨_,_,w,h,p⟩
    rcases p.cases_tail with h₁ | ⟨u,_,hn,e⟩
    · exact h₁.symm ▸ h
    · exact (hn (port_kept opt e)).elim
  · intro h
    exact ⟨port_kept opt h,.inr ⟨_,rfl⟩,_,h,.refl⟩

theorem binary_order (x y : Extended V ι) (h : binaryArc opt x y) :
    binaryLive opt x ∧ binaryLive opt y ∧ layer x < layer y := by
  obtain ⟨kx,ky,w,e,p⟩ := h
  have ho := arc_order opt _ _ e
  refine ⟨⟨ho.1,kx⟩,⟨?_,ky⟩,?_⟩
  · clear ky
    induction p with
    | refl => exact ho.2.1
    | tail _ g _ => exact (arc_order opt _ _ g.2).2.1
  · clear ky
    induction p with
    | refl => exact ho.2.2
    | tail _ g ih => exact ih.trans (arc_order opt _ _ g.2).2.2

theorem finish_chain (x : Extended V ι) (hx : fullLive opt x) :
    ∃ y, binaryLive opt y ∧
      ReflTransGen (fun u v => ¬ binaryKept opt u ∧ fullArc opt u v) x y := by
  classical
  let S := {y | fullLive opt y ∧
      ReflTransGen (fun u v => ¬ binaryKept opt u ∧ fullArc opt u v) x y}
  have hs : S.Finite := (finite_network opt).subset fun _ h => h.1
  obtain ⟨y,hy,hm⟩ := Finset.exists_max_image hs.toFinset layer
    ⟨x,hs.mem_toFinset.mpr ⟨hx,.refl⟩⟩
  have h : y ∈ S := hs.mem_toFinset.mp hy
  refine ⟨y,⟨h.1,?_⟩,h.2⟩
  by_contra hn
  have hi : ∀ l, y ≠ .inl (tip l) := fun l he => hn (.inl (.inl ⟨l,he⟩))
  obtain ⟨z,hz,_⟩ := fixed_child opt y h.1 hi
  have ho := arc_order opt _ _ hz
  exact (hm _ (hs.mem_toFinset.mpr ⟨ho.2.1,h.2.tail ⟨hn,hz⟩⟩)).not_gt ho.2.2

theorem stopped {x y : Extended V ι} (hx : binaryKept opt x)
    (p : ReflTransGen (fun u v => ¬ binaryKept opt u ∧ fullArc opt u v) x y) :
    x = y := by
  rcases p.cases_head with h | ⟨z,hz,_⟩
  · exact h
  · exact (hz.1 hx).elim

theorem ordinary_end (z : Node V ι) {y : Extended V ι}
    (p : ReflTransGen (fun u v => ¬ binaryKept opt u ∧ fullArc opt u v) (.inl z) y) :
    ∃ w, y = .inl w := by
  induction p with
  | refl => exact ⟨_,rfl⟩
  | @tail a b _ g _ =>
    cases b with
    | inl w => exact ⟨w,rfl⟩
    | inr k => exact (g.1 (port_kept opt g.2)).elim

theorem chain_unique {x y z : Extended V ι}
    (p : ReflTransGen (fun u v => ¬ binaryKept opt u ∧ fullArc opt u v) x y)
    (q : ReflTransGen (fun u v => ¬ binaryKept opt u ∧ fullArc opt u v) x z)
    (hy : binaryKept opt y) (hz : binaryKept opt z) : y = z := by
  induction p using ReflTransGen.head_induction_on with
  | refl => exact stopped opt hy q
  | @head a b g _ ih =>
    rcases q.cases_head with h | ⟨c,hc,k⟩
    · exact (g.1 (h.symm ▸ hz)).elim
    · have he : b = c := by
        by_contra hn
        exact g.1 (.inl (.inr ⟨_,_,g.2,hc.2,hn⟩))
      subst c
      exact ih k


theorem chain_origin (z : Extended V ι)
    (hz : ∃ v, z = .inl v) (x y w u : Extended V ι)
    (hx : binaryKept opt x) (hy : binaryKept opt y)
    (a : fullArc opt x w) (b : fullArc opt y u)
    (p : ReflTransGen (fun r s => ¬ binaryKept opt r ∧ fullArc opt r s) w z)
    (q : ReflTransGen (fun r s => ¬ binaryKept opt r ∧ fullArc opt r s) u z) :
    x = y ∧ w = u := by
  induction z using WellFounded.induction (measure (layer (V := V) (ι := ι))).wf with
  | h z ih =>
    obtain ⟨v,rfl⟩ := hz
    rcases p.cases_tail with h | ⟨r,hp,hn,hr⟩ <;>
      rcases q.cases_tail with g | ⟨s,hq,hm,hs⟩
    · subst w
      subst u
      exact ⟨single_input opt v x y a b,rfl⟩
    · subst w
      exact (hm ((single_input opt v x _ a hs) ▸ hx)).elim
    · subst u
      exact (hn ((single_input opt v y _ b hr) ▸ hy)).elim
    · have he := single_input opt v r s hr hs
      subst s
      have ho : ∃ w, r = .inl w := by
        cases r with
        | inl w => exact ⟨_,rfl⟩
        | inr k => exact (hn (.inr ⟨_,rfl⟩)).elim
      exact ih r (arc_order opt _ _ hr).2.2 ho hp hq

theorem binary_single_input (z : Node V ι) (x y : Extended V ι)
    (hx : binaryArc opt x (.inl z)) (hy : binaryArc opt y (.inl z)) : x = y := by
  obtain ⟨kx,_,w,a,p⟩ := hx
  obtain ⟨ky,_,u,b,q⟩ := hy
  exact (chain_origin opt _ ⟨_,rfl⟩ x y w u kx ky a b p q).1

end TreeChildCount
