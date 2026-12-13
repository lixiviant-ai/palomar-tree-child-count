module
public import TreeCount.Structural
public import TreeCount.Predicate

@[expose] public section
namespace TreeChildCount.Structural
open Relation

variable {V R : Type*} (E : V → V → Prop) (r : R → V) (p : R → Bool → V)

/-- Ordinary arcs and at most one additional reticulation input. -/
def oneArc (i : Option R) (b : Bool) (x y : V) : Prop :=
  ordinary E r x y ∨ ∃ k, i = some k ∧ x = p k b ∧ y = r k

/-- Terminal descendants in a specified arc relation. -/
def below (D : V → V → Prop) (x : V) : Set V :=
  {l | leaf E l ∧ ReflTransGen D x l}

/-- An ordered pair of literal choices is compatible with a target hierarchy if
each split activated by the first separates the leaf sets visible using the second. -/
def testPair (H : Set (Set V)) (i : Option R) (b : Bool) (j : Option R) (c : Bool) : Prop :=
  ∀ x u v, oneArc E r p i b x u → oneArc E r p i b x v → u ≠ v →
    ∃ A ∈ H, ∃ B ∈ H, Disjoint A B ∧
      below E (oneArc E r p j c) u ⊆ A ∧ below E (oneArc E r p j c) v ⊆ B

/-- A split is separated by the target if both full child subtrees fit in
disjoint target clusters. -/
def separated (σ : R → Bool) (H : Set (Set V)) : Prop :=
  ∀ x u v, switched E r p σ x u → switched E r p σ x v → u ≠ v →
    ∃ A ∈ H, ∃ B ∈ H, Disjoint A B ∧
      below E (switched E r p σ) u ⊆ A ∧ below E (switched E r p σ) v ⊆ B

variable (root : V) (h : BinaryTC E r p root) (σ : R → Bool) {x y z : V}

theorem mono_below {D : V → V → Prop} (q : ReflTransGen D x y) :
    below E D y ⊆ below E D x := fun _ hl => ⟨hl.1,q.trans hl.2⟩

theorem chosen (i : Option R) (a : oneArc E r p i (bitAt σ i) x y) :
    switched E r p σ x y := by
  rcases a with ha | ⟨k,rfl,rfl,rfl⟩
  · exact .inl ha
  · exact .inr ⟨k,rfl,rfl⟩

theorem sub_below (i : Option R) :
    below E (oneArc E r p i (bitAt σ i)) x ⊆ below E (switched E r p σ) x := by
  rintro l ⟨hl,q⟩
  refine ⟨hl,?_⟩
  clear hl
  induction q with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih (chosen E r p σ i e)

theorem part (a : switched E r p σ x y) :
    ∃ i, oneArc E r p i (bitAt σ i) x y := by
  rcases a with e | ⟨k,rfl,rfl⟩
  · exact ⟨none,.inl e⟩
  · exact ⟨some k,.inr ⟨k,rfl,rfl,rfl⟩⟩

include h

theorem two_children (a : E x y) (b : E x z) (ne : y ≠ z) :
    ∀ w, E x w → w = y ∨ w = z := by
  have hn : x ∉ Set.range r := by
    rintro ⟨i,rfl⟩
    exact ne ((h.2.2.2.2.2.2.1 i).unique a b)
  obtain ⟨u,v,_,hh⟩ := h.2.2.2.2.2.2.2.2.1 x hn (fun hf => hf y a)
  intro w hw
  have := (hh w).mp hw
  have := (hh y).mp a
  have := (hh z).mp b
  grind

theorem split_part (a : switched E r p σ x y) (b : switched E r p σ x z) (ne : y ≠ z) :
    ∃ i, oneArc E r p i (bitAt σ i) x y ∧ oneArc E r p i (bitAt σ i) x z := by
  have ay := switched_sub E r p root h σ a
  have az := switched_sub E r p root h σ b
  obtain ⟨t,ht⟩ := h.2.2.2.2.2.2.2.2.2 x (fun hf => hf y ay)
  rcases two_children E r p root h ay az ne t ht.1 with rfl | rfl
  · obtain ⟨i,hi⟩ := part E r p σ b
    exact ⟨i,.inl ht,hi⟩
  · obtain ⟨i,hi⟩ := part E r p σ a
    exact ⟨i,hi,.inl ht⟩

theorem siblings (a : switched E r p σ x y) (b : switched E r p σ x z) (ne : y ≠ z) :
    Disjoint (below E (switched E r p σ) y) (below E (switched E r p σ) z) := by
  have aux : ∀ {u v}, switched E r p σ x u → switched E r p σ x v →
      ReflTransGen (switched E r p σ) u v → u = v := by
    intro u v hu hv hp
    rcases hp.cases_tail with he | ⟨w,hw,he⟩
    · exact he.symm
    obtain rfl := switched_unique E r p root h σ he hv
    exact (no_reverse E r p root h (switched_sub E r p root h σ hu)
      (path_sub E r p root h σ hw)).elim
  apply Set.disjoint_left.mpr
  intro l hl hr
  rcases comparable E r p root h σ hl.2 hr.2 with q|q
  · exact ne (aux a b q)
  · exact ne.symm (aux b a q)

theorem nested {A B : Set V} (ha : A ∈ family E r p σ) (hb : B ∈ family E r p σ)
    (l : V) (hl : l ∈ A) (hr : l ∈ B) : A ⊆ B ∨ B ⊆ A := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  rcases comparable E r p root h σ hl.2 hr.2 with q|q
  · exact .inr (mono_below E q)
  · exact .inl (mono_below E q)

theorem own_separation : separated E r p σ (family E r p σ) := by
  intro x u v a b ne
  exact ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,siblings E r p root h σ a b ne,Set.Subset.rfl,Set.Subset.rfl⟩

theorem own_meets : meets (testPair E r p (family E r p σ)) σ := by
  intro i j x u v a b ne
  exact ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,siblings E r p root h σ
    (chosen E r p σ i a) (chosen E r p σ i b) ne,sub_below E r p σ j,sub_below E r p σ j⟩

end TreeChildCount.Structural
