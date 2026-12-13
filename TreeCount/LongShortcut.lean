module
public import TreeCount.TriangleBit

/-! A shortcut of length greater than two separates the two switchings
in a one-reticulation network. -/

@[expose] public section
namespace TreeChildCount.Structural
open Relation

variable {V R : Type*} (E : V → V → Prop) (r : R → V) (p : R → Bool → V)
  (root : V) (h : BinaryTC E r p root)
include h

private theorem sibling_avoid {m a z : V} (ea : ordinary E r m a)
    (ez : ordinary E r m z) (ne : a ≠ z) :
    ¬ ReflTransGen E a z := by
  intro q
  rcases q.cases_tail with he | ⟨w,qw,ew⟩
  · exact ne he.symm
  · rw [← ordinary_unique E r p root h ez ew] at qw
    exact no_reverse E r p root h ea.1 qw

private theorem sibling_mark (σ : R → Bool) {m a z l : V} (ea : ordinary E r m a)
    (ez : ordinary E r m z) (ne : a ≠ z)
    (q : ReflTransGen (ordinary E r) z l) : ¬ ReflTransGen (switched E r p σ) a l := by
  intro hq
  rcases anchor_path E r p root h σ hq q with g | g
  · exact sibling_avoid E r p root h ea ez ne (path_sub E r p root h σ g)
  · exact sibling_avoid E r p root h ez ea ne.symm (path_sub E r p root h σ (forced E r p σ g))

private theorem must_reach (σ : R → Bool) (i : R) (b : Bool) {x l j : V}
    (hl : ReflTransGen (ordinary E r) (p i b) l)
    (hj : ReflTransGen (ordinary E r) (r i) j)
    (ql : ReflTransGen (switched E r p σ) x l)
    (qj : ReflTransGen (switched E r p σ) x j) :
    ReflTransGen (switched E r p σ) x (p i (σ i)) := by
  have no : ¬ ReflTransGen (switched E r p σ) (r i) x := by
    intro q
    rcases anchor_path E r p root h σ (q.trans ql) hl with a | a
    · exact no_reverse E r p root h (input E r p root h i b) (path_sub E r p root h σ a)
    · rcases a.cases_tail with he | ⟨_,_,e⟩
      · exact parent_clean E r p root h i b ⟨i,he⟩
      · exact e.2 ⟨i,rfl⟩
  rcases anchor_path E r p root h σ qj hj with a | a
  · rcases a.cases_tail with he | ⟨w,qw,ew⟩
    · exact no (he ▸ ReflTransGen.refl) |>.elim
    · rw [switched_unique E r p root h σ ew
        (show switched E r p σ (p i (σ i)) (r i) from .inr ⟨i,rfl,rfl⟩)] at qw
      exact qw
  · exact (no (forced E r p σ a)).elim

variable [Subsingleton R]

private theorem path_to_parent (i : R) (b : Bool) {x y : V}
    (q : ReflTransGen E x y) (g : ReflTransGen E y (p i b)) :
    ReflTransGen (ordinary E r) x y := by
  induction q with
  | refl => exact .refl
  | tail _ e ih =>
    refine .tail (ih (.head e g)) ⟨e,?_⟩
    rintro ⟨j,rfl⟩
    obtain rfl := Subsingleton.elim j i
    exact no_reverse E r p root h (input E r p root h _ _) g

/-- For a lone reticulation with comparable but nonadjacent parents, a
sibling branch just above the lower parent distinguishes its two choices. -/
theorem long_shortcut (i : R) (d b : Bool) (ne : d ≠ b) (na : ¬ E (p i d) (p i b))
    (q : ReflTransGen E (p i d) (p i b)) :
    family E r p (fun _ => b) ≠ family E r p (fun _ => d) := by
  rcases q.cases_tail with he | ⟨m,qm,em⟩
  · have hd := (h.2.2.2.1 i).1
    cases d <;> cases b
    · exact (ne rfl).elim
    · exact (hd he.symm).elim
    · exact (hd he).elim
    · exact (ne rfl).elim
  have nm : m ∉ Set.range r := by
    rintro ⟨j,rfl⟩
    have hj := Subsingleton.elim j i
    rw [hj] at em
    exact no_reverse E r p root h (input E r p root h i b) (.single em)
  obtain ⟨s,t,ns,he⟩ := h.2.2.2.2.2.2.2.2.1 m nm (fun hl => hl _ em)
  have branch : ∃ z, E m z ∧ p i b ≠ z := by
    rcases (he _).mp em with hs | ht
    · exact ⟨t,(he _).mpr (.inr rfl),hs.symm ▸ ns⟩
    · exact ⟨s,(he _).mpr (.inl rfl),ht.symm ▸ ns.symm⟩
  obtain ⟨z,ez,nz⟩ := branch
  have oz : ordinary E r m z := by
    refine ⟨ez,?_⟩
    rintro ⟨j,rfl⟩
    rw [Subsingleton.elim j i] at ez
    have both (a : Bool) : a = d ∨ a = b := by
      cases d <;> cases b <;> cases a <;>
        first | exact .inl rfl | exact .inr rfl | exact (ne rfl).elim
    have hm : ∃ a, m = p i a := by
      rcases ((h.2.2.2.1 i).2 _).mp ez with he' | he'
      · exact ⟨false,he'⟩
      · exact ⟨true,he'⟩
    obtain ⟨a,rfl⟩ := hm
    rcases both a with rfl | rfl
    · exact na em
    · exact no_reverse E r p root h em .refl
  let σ : R → Bool := fun _ => b
  let τ : R → Bool := fun _ => d
  obtain ⟨l,hl,al⟩ := anchor E r p root h (p i b)
  obtain ⟨j,hj,aj⟩ := anchor E r p root h (r i)
  obtain ⟨w,hw,aw⟩ := anchor E r p root h z
  let C := {x | leaf E x ∧ ReflTransGen (switched E r p σ) (p i b) x}
  intro eq
  have hc : C ∈ family E r p τ := eq ▸ (show C ∈ family E r p σ from ⟨_,rfl⟩)
  obtain ⟨x,hx⟩ := hc
  have ml : l ∈ C := ⟨hl,forced E r p σ al⟩
  have mj : j ∈ C := ⟨hj,.head (.inr ⟨i,rfl,rfl⟩) (forced E r p σ aj)⟩
  rw [hx] at ml mj
  have qx := must_reach E r p root h τ i b al aj ml.2 mj.2
  have qz := (path_to_parent E r p root h i b qm (.single em)).tail oz
  have mw : w ∈ C := by
    rw [hx]
    exact ⟨hw,qx.trans (forced E r p τ (qz.trans aw))⟩
  exact sibling_mark E r p root h σ ⟨em,parent_clean E r p root h i b⟩ oz nz aw mw.2

end TreeChildCount.Structural
