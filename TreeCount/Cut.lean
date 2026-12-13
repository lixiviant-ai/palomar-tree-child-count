module
public import TreeCount.Structural

/-! A bridge of a binary tree-child network separates one descendant region. -/

@[expose] public section
namespace TreeChildCount.Structural

open Relation

variable {V R : Type*} (E : V → V → Prop) (r : R → V) (p : R → Bool → V)
  (root u v : V)

/-- The underlying undirected adjacency after removing the arc from u to v. -/
def bypass (x y : V) : Prop :=
  (E x y ∧ ¬ (x = u ∧ y = v)) ∨ (E y x ∧ ¬ (y = u ∧ x = v))

/-- The endpoints of a bridge disconnect on deletion of the arc. -/
def Bridge : Prop := E u v ∧ ¬ ReflTransGen (bypass E u v) u v

/-- The lower region includes its head. -/
abbrev under (x : V) : Prop := ReflTransGen E v x

/-- The upper region retains the head of the bridge as a new tip. -/
def above (x : V) : Prop := x = v ∨ ¬ under E v x

/-- Upper and lower subgraphs of the switched network are induced subgraphs. -/
def induced (D : V → V → Prop) (A : V → Prop) (x y : V) : Prop :=
  D x y ∧ A x ∧ A y

/-- Upper cluster family in the switched network truncated at v. -/
def topFamily (σ : R → Bool) : Set (Set V) :=
  {C | ∃ x, above E v x ∧ C = {l | (l = v ∨ (¬ under E v l ∧ leaf E l)) ∧
    ReflTransGen (induced (switched E r p σ) (above E v)) x l}}

/-- Lower cluster family in the switched subgraph rooted at v. -/
def bottomFamily (σ : R → Bool) : Set (Set V) :=
  {C | ∃ x, under E v x ∧ C = {l | under E v l ∧ leaf E l ∧
    ReflTransGen (induced (switched E r p σ) (under E v)) x l}}

variable (h : BinaryTC E r p root) (cut : Bridge E u v) {x y : V}

private theorem reverse_bypass (q : ReflTransGen (bypass E u v) x y) :
    ReflTransGen (bypass E u v) y x := by
  induction q with
  | refl => exact .refl
  | tail _ e ih => exact .head (Or.symm e) ih

private theorem outside_walk (q : ReflTransGen E x y) (hy : ¬ under E v y) :
    ReflTransGen (bypass E u v) x y := by
  induction q with
  | refl => exact .refl
  | tail _ e ih =>
    exact .tail (ih (fun g => hy (.tail g e))) (.inl ⟨e,by rintro ⟨_,rfl⟩; exact hy .refl⟩)

include h cut

/-- Every entrance into the descendant region is the bridge itself. -/
theorem entrance (e : E x y) (hx : ¬ under E v x) (hy : under E v y) :
    x = u ∧ y = v := by
  by_contra ne
  have up (z : V) (hz : ¬ under E v z) : ReflTransGen (bypass E u v) root z :=
    outside_walk E u v (path_sub E r p root h _ (switched_root E r p root h (fun _ => false) z)) hz
  have down : ReflTransGen (bypass E u v) v y := by
    clear ne e
    induction hy with
    | refl => exact .refl
    | tail q a ih =>
      refine .tail ih (.inl ⟨a,?_⟩)
      rintro ⟨rfl,_⟩
      exact no_reverse E r p root h cut.1 q
  apply cut.2
  have start := reverse_bypass E u v (up u (no_reverse E r p root h cut.1))
  exact ((start.trans (up x hx)).tail (.inl ⟨e,ne⟩)).trans (reverse_bypass E u v down)

/-- The lower head is an ordinary vertex, so every switching retains the bridge. -/
theorem bridge_ordinary : ordinary E r u v := by
  refine ⟨cut.1,?_⟩
  rintro ⟨i,rfl⟩
  have both (b : Bool) : p i b = u := by
    have e := input E r p root h i b
    exact (entrance E r p root u _ h cut e (no_reverse E r p root h e) .refl).1
  exact (h.2.2.2.1 i).1 ((both false).trans (both true).symm)

/-- A switched path crossing the cut factors through the head. -/
theorem through (σ : R → Bool) (q : ReflTransGen (switched E r p σ) x y)
    (hx : ¬ under E v x) (hy : under E v y) :
    ReflTransGen (switched E r p σ) x v ∧ ReflTransGen (switched E r p σ) v y := by
  induction q with
  | refl => exact (hx hy).elim
  | @tail w z a e ih =>
    by_cases hw : under E v w
    · exact ⟨(ih hw).1,.tail (ih hw).2 e⟩
    · have he := (entrance E r p root u v h cut (switched_sub E r p root h σ e) hw hy).2
      subst z
      exact ⟨.tail a e,.refl⟩

theorem lower_root (σ : R → Bool) (hy : under E v y) :
    ReflTransGen (switched E r p σ) v y := by
  have hr : ¬ under E v root := by
    intro q
    rcases q.cases_tail with he | ⟨z,_,e⟩
    · exact h.2.2.2.2.1 u (he.symm ▸ cut.1)
    · exact h.2.2.2.2.1 z e
  exact (through E r p root u v h cut σ (switched_root E r p root h σ y) hr hy).2

omit cut in
theorem top_lift (σ : R → Bool) (q : ReflTransGen (switched E r p σ) x y) (hy : above E v y) :
    ReflTransGen (induced (switched E r p σ) (above E v)) x y := by
  induction q with
  | refl => exact .refl
  | @tail w z _ e ih =>
    have hx : ¬ under E v w := by
      intro a
      have es := switched_sub E r p root h σ e
      rcases hy with rfl | hn
      · exact no_reverse E r p root h es a
      · exact hn (.tail a es)
    exact .tail (ih (.inr hx)) ⟨e,.inr hx,hy⟩

omit cut in
theorem bottom_lift (σ : R → Bool) (q : ReflTransGen (switched E r p σ) x y) (hx : under E v x) :
    ReflTransGen (induced (switched E r p σ) (under E v)) x y := by
  induction q with
  | refl => exact .refl
  | tail a e ih =>
    have hw := ReflTransGen.trans hx (path_sub E r p root h σ a)
    exact .tail ih ⟨e,hw,.tail hw (switched_sub E r p root h σ e)⟩

omit h cut in
theorem lift_forget {D : V → V → Prop} {A : V → Prop} (q : ReflTransGen (induced D A) x y) :
    ReflTransGen D x y := by
  induction q with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih e.1

end TreeChildCount.Structural
