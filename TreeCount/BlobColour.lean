module

public import TreeCount.BinaryValid

@[expose] public section
namespace TreeChildCount

/-- Underlying undirected adjacency after deleting a vertex. -/
def withoutVertex {X : Type*} (E : X → X → Prop) (z x y : X) : Prop :=
  x ≠ z ∧ y ≠ z ∧ (E x y ∨ E y x)

namespace Blob

open Relation

variable {X : Type*} {E : X → X → Prop} {P : X → Prop} {u v : X}

/-- Only the specified arc can have endpoints with different colours. -/
def OneCross (E : X → X → Prop) (P : X → Prop) (u v : X) : Prop :=
  ∀ x y, E x y → P x ≠ P y → x = u ∧ y = v

theorem transition (h : OneCross E P u v) {x y : X} (p : ReflTransGen E x y)
    (hn : P x ≠ P y) : P x = P u ∧ P y = P v := by
  induction p with
  | refl => exact (hn rfl).elim
  | @tail a b _ e ih =>
    by_cases he : P a = P b
    · obtain ⟨hl,hr⟩ := ih (fun g => hn (g.trans he))
      exact ⟨hl,he.symm.trans hr⟩
    · obtain ⟨rfl,rfl⟩ := h _ _ e he
      by_cases ha : P x = P a
      · exact ⟨ha,rfl⟩
      · exact (he (ih ha).2).elim

theorem between (h : OneCross E P u v) {x y w : X}
    (a : ReflTransGen E x w) (b : ReflTransGen E w y) (he : P x = P y) :
    P w = P x := by
  by_contra hn
  have f := transition h a (Ne.symm hn)
  have g := transition h b (fun e => hn (e.trans he.symm))
  exact hn (g.1.trans f.1.symm)

private theorem majority (P : X → Prop) (a b c : X) :
    ∃ (t : Prop) (k : X), ∀ x, x = a ∨ x = b ∨ x = c → P x ≠ t → x = k := by
  by_cases hab : P a = P b
  · refine ⟨P a,c,?_⟩
    rintro x (rfl|rfl|rfl) hn
    · exact (hn rfl).elim
    · exact (hn hab.symm).elim
    · rfl
  by_cases hac : P a = P c
  · refine ⟨P a,b,?_⟩
    rintro x (rfl|rfl|rfl) hn
    · exact (hn rfl).elim
    · rfl
    · exact (hn hac.symm).elim
  have hbc : P b = P c := by
    apply propext
    have hb := mt propext hab
    have hc := mt propext hac
    tauto
  refine ⟨P b,a,?_⟩
  rintro x (rfl|rfl|rfl) hn
  · rfl
  · exact (hn rfl).elim
  · exact (hn hbc.symm).elim

/-- In a graph of degree at most three, a two-colouring constant on
edges away from a deleted vertex extends across it with at most one
edge between the colours. -/
theorem extend (z : X) (has : ∃ a b c, ∀ x, E z x ∨ E x z → x = a ∨ x = b ∨ x = c)
    (orient : ∀ x, E z x → ¬ E x z)
    (ok : ∀ x y, withoutVertex E z x y → P x = P y) :
    ∃ (Q : X → Prop) (u v : X), (∀ x, x ≠ z → Q x = P x) ∧ OneCross E Q u v := by
  classical
  obtain ⟨a,b,c,f⟩ := has
  obtain ⟨t,k,hk⟩ := majority P a b c
  let Q := fun x => if x = z then t else P x
  have eq (x : X) (hx : x ≠ z) : Q x = P x := ite_eq_right hx
  have step (x y : X) (e : E x y) (h : Q x ≠ Q y) :
      (x = z ∧ y = k) ∨ (x = k ∧ y = z) := by
    by_cases hx : x = z
    · subst x
      have hy : y ≠ z := fun he => h (congrArg Q he.symm)
      exact .inl ⟨rfl,hk y (f y (.inl e)) (by simpa [Q,hy] using Ne.symm h)⟩
    by_cases hy : y = z
    · subst y
      exact .inr ⟨hk x (f x (.inr e)) (by simpa [Q,hx] using h),rfl⟩
    exact (h ((eq x hx).trans ((ok x y ⟨hx,hy,.inl e⟩).trans (eq y hy).symm))).elim
  by_cases he : E z k
  · refine ⟨Q,z,k,eq,fun x y e h => ?_⟩
    rcases step x y e h with f | ⟨rfl,rfl⟩
    · exact f
    · exact (orient _ he e).elim
  · refine ⟨Q,k,z,eq,fun x y e h => ?_⟩
    rcases step x y e h with ⟨rfl,rfl⟩ | f
    · exact (he e).elim
    · exact f

theorem vertex_path (z x y : X) (hx : x ≠ z) (hy : y ≠ z)
    (has : ∃ a b c, ∀ t, E z t ∨ E t z → t = a ∨ t = b ∨ t = c)
    (orient : ∀ t, E z t → ¬ E t z)
    (same : ∀ Q u v, OneCross E Q u v → Q x = Q y) :
    ReflTransGen (withoutVertex E z) x y := by
  let P := ReflTransGen (withoutVertex E z) x
  have ok (u v : X) (h : withoutVertex E z u v) : P u = P v :=
    propext ⟨fun p => p.tail h, fun p => p.tail ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  obtain ⟨Q,u,v,f,g⟩ := extend z has orient ok
  have h : P x = P y := (f x hx).symm.trans ((same Q u v g).trans (f y hy))
  exact Eq.mp h .refl

end Blob
end TreeChildCount
