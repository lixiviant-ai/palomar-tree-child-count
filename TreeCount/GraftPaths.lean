module
public import TreeCount.Graft

/-! Disjoint switched graphs joined by cut arcs. -/

@[expose] public section
namespace TreeChildCount.Blocks

open Relation

/-- All descendant label sets in a graph whose labelled tips are specified. -/
def paths {A V : Type*} (D : V → V → Prop) (t : A → V) : Set (Set A) :=
  {C | ∃ x, C = {a | ReflTransGen D x (t a)}}

variable {A V : Type*} {B W : A → Type*}
  (U : V → V → Prop) (t : A → V)
  (D : ∀ a, W a → W a → Prop) (o : ∀ a, W a) (l : ∀ a, B a → W a)

/-- Keep the upper arcs, add one arc per attachment, and keep the lower
arcs inside their separate summands. Upper tips become unary subdivisions. -/
def graftArc (x y : V ⊕ Sigma W) : Prop :=
  (∃ u v, x = .inl u ∧ y = .inl v ∧ U u v) ∨
  (∃ a, x = .inl (t a) ∧ y = .inr ⟨a,o a⟩) ∨
  ∃ a, ∃ u v : W a, x = .inr ⟨a,u⟩ ∧ y = .inr ⟨a,v⟩ ∧ D a u v

private theorem lift_lower (a : A) {u v : W a} (h : ReflTransGen (D a) u v) :
    ReflTransGen (graftArc U t D o) (.inr ⟨a,u⟩) (.inr ⟨a,v⟩) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih (.inr (.inr ⟨a,_,_,rfl,rfl,e⟩))

private theorem from_lower (a : A) (u : W a) (z : V ⊕ Sigma W)
    (h : ReflTransGen (graftArc U t D o) (.inr ⟨a,u⟩) z) :
    ∃ v : W a, z = .inr ⟨a,v⟩ ∧ ReflTransGen (D a) u v := by
  induction h with
  | refl => exact ⟨u,rfl,.refl⟩
  | tail _ e ih =>
    obtain ⟨v,rfl,p⟩ := ih
    rcases e with ⟨_,_,he,_⟩ | ⟨_,he,_⟩ | ⟨i,x,y,he,rfl,q⟩
    · cases he
    · cases he
    · cases he
      exact ⟨_,rfl,.tail p q⟩

private theorem from_upper (x : V) (z : V ⊕ Sigma W)
    (h : ReflTransGen (graftArc U t D o) (.inl x) z) :
    Sum.elim (fun y => ReflTransGen U x y)
      (fun a : Sigma W => ReflTransGen U x (t a.1)) z := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ e ih =>
    rcases e with ⟨u,v,rfl,rfl,q⟩ | ⟨a,rfl,rfl⟩ | ⟨i,u,v,rfl,rfl,q⟩
    · exact ReflTransGen.tail ih q
    · exact ih
    · exact ih

/-- The clusters from actual paths in the joined graph are exactly the
upper pullbacks and lower injections. Each lower root reaches its labels. -/
theorem paths_graft (hr : ∀ a b, ReflTransGen (D a) (o a) (l a b)) :
    paths (graftArc U t D o) (fun z : Sigma B => .inr ⟨z.1, l z.1 z.2⟩) =
      graft (paths U t) (fun a => paths (D a) (l a)) := by
  let f (z : Sigma B) : V ⊕ Sigma W := .inr ⟨z.1,l z.1 z.2⟩
  have upper_eq (x : V) : {z | ReflTransGen (graftArc U t D o) (.inl x) (f z)} =
      Sigma.fst ⁻¹' {a | ReflTransGen U x (t a)} := by
    ext z
    constructor
    · exact fun q => from_upper U t D o x (f z) q
    · intro q
      have lift (y : V) (p : ReflTransGen U x y) :
          ReflTransGen (graftArc U t D o) (.inl x) (.inl y) := by
        induction p with
        | refl => exact .refl
        | tail _ e ih => exact .tail ih (.inl ⟨_,_,rfl,rfl,e⟩)
      exact ((lift (t z.1) q).tail (.inr (.inl ⟨z.1,rfl,rfl⟩))).trans
        (lift_lower U t D o _ (hr _ z.2))
  have lower_eq (a : A) (x : W a) : {z | ReflTransGen (graftArc U t D o) (.inr ⟨a,x⟩) (f z)} =
      Sigma.mk a '' {b | ReflTransGen (D a) x (l a b)} := by
    ext z
    constructor
    · intro q
      obtain ⟨v,he,hv⟩ := from_lower U t D o a x (f z) q
      rcases z with ⟨i,b⟩
      change Sum.inr (⟨i,l i b⟩ : Sigma W) = (Sum.inr ⟨a,v⟩ : V ⊕ Sigma W) at he
      cases he
      exact ⟨b,hv,rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact lift_lower U t D o a hb
  ext C
  constructor
  · rintro ⟨(x | ⟨a,y⟩),rfl⟩
    · exact .inl ⟨_,⟨x,rfl⟩,upper_eq x⟩
    · exact .inr ⟨a,_,⟨y,rfl⟩,lower_eq a y⟩
  · rintro (⟨_,⟨x,rfl⟩,rfl⟩ | ⟨a,_,⟨y,rfl⟩,rfl⟩)
    · exact ⟨_,(upper_eq x).symm⟩
    · exact ⟨_,(lower_eq a y).symm⟩

end TreeChildCount.Blocks
