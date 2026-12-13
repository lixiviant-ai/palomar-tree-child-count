module
public import TreeCount.Structural

/-! Product formula for joining displayed trees at cut arcs. -/

@[expose] public section
namespace TreeChildCount.Blocks

variable {A S : Type*} {B T : A → Type*}

/-- Cluster conditions used to invert a graft: the whole label set and every
singleton occur, and no cluster is empty. -/
def rooted (F : Set (Set A)) : Prop :=
  Set.univ ∈ F ∧ (∀ a, {a} ∈ F) ∧ ∀ C ∈ F, Set.Nonempty C

/-- Substitute a lower tree at each upper label. Every label retains its
component index. Upper clusters expand to whole groups of leaves, while
a lower cluster stays in its own group. -/
def graft (F : Set (Set A)) (G : ∀ a, Set (Set (B a))) : Set (Set (Σ a, B a)) :=
  {C | (∃ U ∈ F, C = Sigma.fst ⁻¹' U) ∨
    ∃ a, ∃ W ∈ G a, C = Sigma.mk a '' W}

/-- Independent choices of switchings above and below the cut arcs. -/
def join (F : S → Set (Set A)) (G : ∀ a, T a → Set (Set (B a)))
    (u : S × (∀ a, T a)) : Set (Set (Σ a, B a)) :=
  graft (F u.1) (fun a => G a (u.2 a))

variable {F : Set (Set A)} {G : ∀ a, Set (Set (B a))}

/-- Grafting preserves the cluster conditions. -/
theorem graft_rooted (h : rooted F) (k : ∀ a, rooted (G a)) : rooted (graft F G) := by
  refine ⟨.inl ⟨_,h.1,rfl⟩,?_,?_⟩
  · rintro ⟨a,b⟩
    exact .inr ⟨a,_,(k a).2.1 b,by simp⟩
  · rintro C (⟨U,hu,rfl⟩ | ⟨a,W,hw,rfl⟩)
    · obtain ⟨a,ha⟩ := h.2.2 U hu
      obtain ⟨b,_⟩ := (k a).2.2 _ (k a).1
      exact ⟨⟨a,b⟩,ha⟩
    · exact ((k a).2.2 W hw).image _

private theorem group_eq (h : rooted F) (k : ∀ a, rooted (G a))
    {U : Set A} {a : A} {W : Set (B a)} (hu : U ∈ F ∨ W ∈ G a)
    (he : Sigma.fst ⁻¹' U = (Sigma.mk a '' W : Set (Σ a, B a))) :
    U = {a} ∧ W = Set.univ := by
  have ha : a ∈ U := by
    rcases hu with hu | hw
    · obtain ⟨x,hx⟩ := h.2.2 U hu
      obtain ⟨y,_⟩ := (k x).2.2 _ (k x).1
      have hm : (⟨x,y⟩ : Sigma B) ∈ Sigma.fst ⁻¹' U := hx
      rw [he] at hm
      obtain ⟨_,_,heq⟩ := hm
      exact (show a = x from congrArg Sigma.fst heq).symm ▸ hx
    · obtain ⟨y,hy⟩ := (k a).2.2 W hw
      have hm : (⟨a,y⟩ : Sigma B) ∈ Sigma.fst ⁻¹' U := by
        rw [he]
        exact ⟨y,hy,rfl⟩
      exact hm
  constructor
  · ext x
    constructor
    · intro hx
      obtain ⟨y,_⟩ := (k x).2.2 _ (k x).1
      have hm : (⟨x,y⟩ : Sigma B) ∈ Sigma.fst ⁻¹' U := hx
      rw [he] at hm
      obtain ⟨_,_,heq⟩ := hm
      exact (show a = x from congrArg Sigma.fst heq).symm
    · rintro rfl
      exact ha
  · apply Set.eq_univ_of_forall
    intro b
    have hm : (⟨a,b⟩ : Sigma B) ∈ Sigma.fst ⁻¹' U := ha
    rw [he] at hm
    obtain ⟨y,hy,heq⟩ := hm
    cases heq
    exact hy

/-- Collapsing whole groups recovers the upper tree. -/
theorem upper (h : rooted F) (k : ∀ a, rooted (G a)) (U : Set A) :
    Sigma.fst ⁻¹' U ∈ graft F G ↔ U ∈ F := by
  constructor
  · rintro (⟨U',hu,he⟩ | ⟨a,W,hw,he⟩)
    · have hs : Function.Surjective (Sigma.fst : Sigma B → A) := by
        intro x
        obtain ⟨y,_⟩ := (k x).2.2 _ (k x).1
        exact ⟨⟨x,y⟩,rfl⟩
      rw [Set.preimage_injective.mpr hs he]
      exact hu
    · rw [(group_eq h k (.inr hw) he).1]
      exact h.2.1 a
  · exact fun hu => .inl ⟨U,hu,rfl⟩

/-- Looking only inside one group recovers the corresponding lower tree. -/
theorem lower (h : rooted F) (k : ∀ a, rooted (G a)) (a : A) (W : Set (B a)) :
    Sigma.mk a '' W ∈ graft F G ↔ W ∈ G a := by
  constructor
  · rintro (⟨U,hu,he⟩ | ⟨x,D,hd,he⟩)
    · rw [(group_eq h k (.inl hu) he.symm).2]
      exact (k a).1
    · obtain ⟨y,hy⟩ := (k x).2.2 D hd
      have hm : (⟨x,y⟩ : Sigma B) ∈ Sigma.mk a '' W := by
        rw [he]
        exact ⟨y,hy,rfl⟩
      obtain ⟨_,_,heq⟩ := hm
      obtain rfl : a = x := congrArg Sigma.fst heq
      have hi : Function.Injective (Sigma.mk a : B a → Sigma B) := by
        intro u v huv
        cases huv
        rfl
      rw [Set.image_injective.mpr hi he]
      exact hd
  · exact fun hw => .inr ⟨a,W,hw,rfl⟩

/-- The range counts multiply for simultaneous cut-arc substitutions.
The count uses distinct leaf-labelled cluster families in every factor. -/
theorem join_count [Fintype A] (F : S → Set (Set A)) (G : ∀ a, T a → Set (Set (B a)))
    (h : ∀ s, rooted (F s)) (k : ∀ a t, rooted (G a t)) :
    Nat.card (Set.range (join F G)) =
      Nat.card (Set.range F) * ∏ a, Nat.card (Set.range (G a)) := by
  let f : Set.range F × (∀ a, Set.range (G a)) → Set.range (join F G) :=
    fun z => ⟨graft z.1.val (fun a => (z.2 a).val), by
      obtain ⟨s,hs⟩ := z.1.property
      choose t ht using (fun a => (z.2 a).property)
      exact ⟨(s,t),by simp only [join,hs,ht]⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨u,g⟩ ⟨v,j⟩ he
      have hu : rooted u.val := by obtain ⟨s,hs⟩ := u.property; rw [← hs]; exact h s
      have hv : rooted v.val := by obtain ⟨s,hs⟩ := v.property; rw [← hs]; exact h s
      have hg : ∀ a, rooted (g a).val := by
        intro a; obtain ⟨t,ht⟩ := (g a).property; rw [← ht]; exact k a t
      have hj : ∀ a, rooted (j a).val := by
        intro a; obtain ⟨t,ht⟩ := (j a).property; rw [← ht]; exact k a t
      have eq : graft u.val (fun a => (g a).val) = graft v.val (fun a => (j a).val) :=
        congrArg Subtype.val he
      apply Prod.ext
      · apply Subtype.ext
        change u.val = v.val
        ext U
        rw [← upper hu hg U, ← upper hv hj U, eq]
      · funext a
        apply Subtype.ext
        change (g a).val = (j a).val
        ext W
        rw [← lower hu hg a W, ← lower hv hj a W, eq]
    · rintro ⟨_,⟨⟨s,t⟩,rfl⟩⟩
      exact ⟨(⟨_,s,rfl⟩,fun a => ⟨_,t a,rfl⟩),rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_pi]

end TreeChildCount.Blocks
