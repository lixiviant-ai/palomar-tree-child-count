module
public import TreeCount.BinarySpec
public import TreeCount.BinaryRoot

@[expose] public section
namespace TreeChildCount
open Relation
variable {V ι : Type*} [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)

private theorem ordinary_child (x : Extended V ι) (hx : binaryLive opt x)
    (hi : ∀ l, x ≠ .inl (tip l)) : ∃ y, binaryArc opt x (.inl y) := by
  obtain ⟨z,hz,_⟩ := fixed_child opt x hx.1 hi
  obtain ⟨y,hy,p⟩ := finish_chain opt _ (arc_order opt _ _ hz).2.1
  obtain ⟨u,rfl⟩ := ordinary_end opt z p
  exact ⟨u,hx.2,hy.2,_,hz,p⟩

private theorem same_start {x w u z : Extended V ι}
    (hx : binaryKept opt x)
    (a : fullArc opt x w) (b : fullArc opt x u)
    (p : ReflTransGen (fun r s => ¬ binaryKept opt r ∧ fullArc opt r s) w z)
    (q : ReflTransGen (fun r s => ¬ binaryKept opt r ∧ fullArc opt r s) u z) : w = u := by
  cases z with
  | inl v => exact (chain_origin opt _ ⟨v,rfl⟩ x x w u hx hx a b p q).2
  | inr k =>
    have hu : ∀ r, ReflTransGen (fun r s => ¬ binaryKept opt r ∧ fullArc opt r s) r
        (.inr k) → .inr k = r := by
      intro r h
      rcases h.cases_tail with he | ⟨_,_,hn,hg⟩
      · exact he
      · exact (hn (port_kept opt hg)).elim
    exact (hu w p).symm.trans (hu u q)

private theorem binary_degree (x : Node V ι) (hx : binaryLive opt (.inl x))
    (hi : ∀ l, x ≠ tip l)
    (hmax : ∃ a b, ∀ y, fullArc opt (.inl x) y → y = a ∨ y = b) :
    ∃ y z, y ≠ z ∧ ∀ w, binaryArc opt (.inl x) w ↔ w = y ∨ w = z := by
  obtain ⟨a,b,ha,hb,hn⟩ : ∃ a b, fullArc opt (.inl x) a ∧ fullArc opt (.inl x) b ∧ a ≠ b := by
    rcases hx.2 with (⟨l,he⟩|h) | ⟨_,he⟩
    · exact (hi l (Sum.inl.inj he)).elim
    · exact h
    · cases he
  obtain ⟨y,hy,p⟩ := finish_chain opt _ (arc_order opt _ _ ha).2.1
  obtain ⟨z,hz,q⟩ := finish_chain opt _ (arc_order opt _ _ hb).2.1
  refine ⟨y,z,?_,?_⟩
  · rintro rfl
    exact hn (same_start opt hx.2 ha hb p q)
  intro w
  constructor
  · rintro ⟨_,kw,u,hu,pw⟩
    obtain ⟨s,t,h⟩ := hmax
    have he : u = a ∨ u = b := by
      have h₁ := h a ha
      have h₂ := h b hb
      have h₃ := h u hu
      grind
    rcases he with rfl|rfl
    · exact .inl (chain_unique opt pw p kw hy.2)
    · exact .inr (chain_unique opt pw q kw hz.2)
  · rintro (rfl|rfl)
    · exact ⟨hx.2,hy.2,_,ha,p⟩
    · exact ⟨hx.2,hz.2,_,hb,q⟩

private theorem binary_output (k : V ⊕ ι) (y : Extended V ι) :
    binaryArc opt (.inr k) y ↔ y = .inl (tip (.inr k)) := by
  constructor
  · rintro ⟨_,_,w,e,p⟩
    cases w with
    | inr j => exact False.elim e
    | inl z =>
      change z = tip (.inr k) at e
      subst z
      exact (stopped opt (binary_tip opt _) p).symm
  · rintro rfl
    exact ⟨.inr ⟨_,rfl⟩,binary_tip opt _,.inl (tip (.inr k)),rfl,.refl⟩

variable [LinearOrder V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Suppressing the pre-switch unary vertices yields a finite rooted binary
tree-child network for every nonempty input graph. -/
theorem binary_valid : BinarySpec (route G) := by
  let f := route G
  have ht (l : Label V (Item G)) (y) : ¬ binaryArc f (.inl (tip l)) y := by
    rintro ⟨_,_,w,e,_⟩
    exact terminal G l w e
  have hk (k : V ⊕ Item G) : binaryLive f (.inr k) := ⟨True.intro,.inr ⟨k,rfl⟩⟩
  refine ⟨(finite_network f).subset (fun _ h => h.1),binary_order f,?_,
    binary_single_input f,ht,ordinary_child f,?_,?_⟩
  · obtain ⟨r,hr,hs,hp⟩ := binary_rooted f
    refine ⟨r,hr,hs,hp,?_,?_⟩
    · rintro l rfl
      obtain ⟨v⟩ := ‹Nonempty V›
      rcases (hp _ (hk (.inl v))).cases_head with he | ⟨z,hz,_⟩
      · cases he
      · exact ht _ z hz
    · rintro k rfl
      exact hs _ ((binary_input f _ k).mpr
        (show fullArc f (.inl (parentNode f k false)) (.inr k) from ⟨false,True.intro,rfl⟩))
  · intro x hx hi
    exact binary_degree f x hx hi (outdegree_two G _)
  · intro k
    exact ⟨hk k,parent_pair G k,fun x =>
      (binary_input f x k).trans ((reticulation_profile G k).2.1 x),binary_output f k⟩

end TreeChildCount
