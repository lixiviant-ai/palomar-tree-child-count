module
public import TreeCount.Decompose
public import TreeCount.StructuralNormal

/-! A reticulation triangle never changes the displayed family. -/

@[expose] public section
namespace TreeChildCount.Structural
open Relation

variable {V R : Type*} (E : V → V → Prop) (r : R → V) (p : R → Bool → V)
    (root : V) (h : BinaryTC E r p root)

/-- Reticulations whose two parents are not joined by an arc in either direction. -/
abbrev Visible := {i : R // ¬ E (p i false) (p i true) ∧ ¬ E (p i true) (p i false)}

include h

theorem parent_clean (i : R) (b : Bool) : p i b ∉ Set.range r := by
  rintro ⟨j,hj⟩
  have hi := input E r p root h i b
  rw [← hj] at hi
  obtain ⟨y,hy⟩ := h.2.2.2.2.2.2.2.2.2 (r j) (fun hl => hl _ hi)
  exact hy.2 ⟨i,(h.2.2.2.2.2.2.1 j).unique hi hy.1⟩

private theorem drop_unary (i : R) (d : Bool) (σ : R → Bool)
    (hn : d ≠ σ i) (y : V) (e : ordinary E r (p i d) y) :
    {l | leaf E l ∧ ReflTransGen (switched E r p σ) (p i d) l} =
      {l | leaf E l ∧ ReflTransGen (switched E r p σ) y l} := by
  have er := input E r p root h i d
  have ne : y ≠ r i := fun he => e.2 ⟨i,he.symm⟩
  have miss : ¬ switched E r p σ (p i d) (r i) := by
    intro es
    have eq := switched_unique E r p root h σ es
      (show switched E r p σ (p i (σ i)) (r i) from .inr ⟨i,rfl,rfl⟩)
    have hd := (h.2.2.2.1 i).1
    revert hn eq
    cases d <;> cases σ i
    · exact fun ha _ => ha rfl
    · exact fun _ => hd
    · exact fun _ => Ne.symm hd
    · exact fun ha _ => ha rfl
  obtain ⟨a,b,_,hc⟩ := h.2.2.2.2.2.2.2.2.1 _ (parent_clean E r p root h i d)
    (fun hl => hl _ er)
  have unique (z : V) (hz : switched E r p σ (p i d) z) : z = y := by
    have nz : z ≠ r i := fun he => miss (he ▸ hz)
    have h1 := (hc y).mp e.1
    have h2 := (hc (r i)).mp er
    have h3 := (hc z).mp (switched_sub E r p root h σ hz)
    grind
  ext l
  constructor
  · rintro ⟨hl,q⟩
    rcases q.cases_head with he | ⟨z,g,qz⟩
    · exact (hl _ (he ▸ er)).elim
    · rw [unique z g] at qz
      exact ⟨hl,qz⟩
  · exact fun hl => ⟨hl.1,.head (.inl e) hl.2⟩

variable (i : R) (d b : Bool) (edge : E (p i d) (p i b))
include edge

private theorem transfer (σ τ : R → Bool) (agree : ∀ j, j ≠ i → σ j = τ j)
    (x : V) (nx : x ≠ p i b) (y : V) (q : ReflTransGen (switched E r p σ) x y) :
    ReflTransGen (switched E r p τ) x y := by
  have db : d ≠ b := by
    rintro rfl
    exact no_reverse E r p root h edge .refl
  have two (a : Bool) : a = d ∨ a = b := by
    cases d <;> cases b <;> cases a <;> first | exact .inl rfl | exact .inr rfl | exact (db rfl).elim
  have step : switched E r p τ (p i d) (p i b) :=
    .inl ⟨edge,parent_clean E r p root h i b⟩
  induction q with
  | refl => exact .refl
  | tail _ e ih =>
    rcases e with e | ⟨j,rfl,rfl⟩
    · exact .tail ih (.inl e)
    by_cases he : j = i
    · subst j
      have qa : ReflTransGen (switched E r p τ) x (p i d) := by
        rcases two (σ i) with hs | hs
        · rw [hs] at ih
          exact ih
        · rw [hs] at ih
          rcases ih.cases_tail with he | ⟨w,qw,ew⟩
          · exact (nx he.symm).elim
          · rw [switched_unique E r p root h τ ew step] at qw
            exact qw
      apply ReflTransGen.tail (b := p i (τ i)) _ (.inr ⟨i,rfl,rfl⟩)
      rcases two (τ i) with ht | ht
      · rw [ht]
        exact qa
      · rw [ht]
        exact .tail qa step
    · exact .tail ih (.inr ⟨j,by rw [agree j he],rfl⟩)

private theorem skip_lower (σ : R → Bool) (C : Set V) (hc : C ∈ family E r p σ) :
    ∃ x, x ≠ p i b ∧ C = {l | leaf E l ∧ ReflTransGen (switched E r p σ) x l} := by
  obtain ⟨x,rfl⟩ := hc
  by_cases he : x = p i b
  · subst x
    by_cases hs : d = σ i
    · obtain ⟨y,hy⟩ := h.2.2.2.2.2.2.2.2.2 (p i b)
        (fun hl => hl _ (input E r p root h i b))
      refine ⟨y,?_,drop_unary E r p root h i b σ ?_ y hy⟩
      · intro eq
        exact no_reverse E r p root h hy.1 (eq ▸ ReflTransGen.refl)
      · intro hb
        rw [hs,hb] at edge
        exact no_reverse E r p root h edge .refl
    · exact ⟨p i d,fun eq => no_reverse E r p root h edge (eq ▸ ReflTransGen.refl),
        (drop_unary E r p root h i d σ hs _ ⟨edge,parent_clean E r p root h i b⟩).symm⟩
  · exact ⟨x,he,rfl⟩

/-- Flipping only a triangle bit leaves the whole cluster family unchanged. -/
theorem triangle_invariant (σ τ : R → Bool) (agree : ∀ j, j ≠ i → σ j = τ j) :
    family E r p σ = family E r p τ := by
  have sub (a c : R → Bool) (ag : ∀ j, j ≠ i → a j = c j) :
      family E r p a ⊆ family E r p c := by
    intro C hc
    obtain ⟨x,hx,rfl⟩ := skip_lower E r p root h i d b edge a C hc
    refine ⟨x,?_⟩
    ext y
    exact and_congr_right' ⟨transfer E r p root h i d b edge a c ag x hx y,
      transfer E r p root h i d b edge c a (fun j hj => (ag j hj).symm) x hx y⟩
  exact Set.Subset.antisymm (sub σ τ agree) (sub τ σ (fun j hj => (agree j hj).symm))

end TreeChildCount.Structural
