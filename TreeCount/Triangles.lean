module
public import TreeCount.BinaryCore

/-! Diagonal slots prevent triangles even after unary compression. -/

@[expose] public section
namespace TreeChildCount
open Relation

variable {V ι : Type*} [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)

private theorem spine_predecessor (v : V) (x w : Extended V ι) (e : fullArc opt x w)
    (n : ℕ) (hn : n ≤ Fintype.card ι)
    (q : ReflTransGen (fun u y => ¬ binaryKept opt u ∧ fullArc opt u y)
      w (.inl (cutNode v n))) :
    (x = .inl (blockRoot (.inl v)) ∧
      ∀ k < n, ¬ binaryKept opt (.inl (cutNode v k))) ∨
    ∃ k < n, x = .inl (cutNode v k) := by
  induction n with
  | zero =>
    have h : fullArc opt (.inl (blockRoot (.inl v))) (.inl (cutNode v 0)) :=
      .inr (.inr (.inl ⟨v,rfl,rfl⟩))
    rcases q.cases_tail with he | ⟨u,_,hu,eu⟩
    · subst w
      exact .inl ⟨single_input opt _ _ _ e h, by simp⟩
    · have he := single_input opt _ _ _ eu h
      subst u
      exact (hu (binary_parent opt (.inl v) false)).elim
  | succ n ih =>
    have h : fullArc opt (.inl (cutNode v n)) (.inl (cutNode v (n+1))) :=
      .inr (.inr (.inr (.inl ⟨v,n,hn,rfl,rfl⟩)))
    rcases q.cases_tail with he | ⟨u,qu,hu,eu⟩
    · subst w
      exact .inr ⟨n,Nat.lt_succ_self _,single_input opt _ _ _ e h⟩
    · have he := single_input opt _ _ _ eu h
      subst u
      rcases ih (Nat.le_of_succ_le hn) qu with ⟨hx,hs⟩ | ⟨k,hk,hx⟩
      · refine .inl ⟨hx,fun k hk => ?_⟩
        rcases (Nat.le_of_lt_succ hk).lt_or_eq with hl | rfl
        · exact hs k hl
        · exact hu
      · exact .inr ⟨k,Nat.lt_succ_of_lt hk,hx⟩

variable [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem no_local_jump (v : V) :
    ¬ binaryArc (route G) (.inl (blockRoot (.inl v)))
      (.inl (cutNode v (Fintype.card (Item G)))) := by
  rintro ⟨_,_,w,e,q⟩
  obtain ⟨j,hj,_⟩ := spine_slot G v
  have hk := binary_parent (route G) (.inr j) false
  rw [hj] at hk
  rcases spine_predecessor _ _ _ _ e _ le_rfl q with ⟨_,hs⟩ | ⟨k,_,he⟩
  · exact hs _ (indexOf (Item G) j).isLt hk
  · cases he

private theorem no_marker_jump (j : Item G) (b c : Bool) :
    ¬ binaryArc (route G) (.inl (parentNode (route G) (.inr j) b))
      (.inl (parentNode (route G) (.inr j) c)) := by
  intro h
  have hlt := (binary_order _ _ _ h).2.2
  cases hb : route G j b <;> cases hc : route G j c <;>
    simp [parentNode, hb, hc, layer, blockRoot, cutNode] at hlt <;> try omega
  simp only [parentNode, hb, hc, Option.elim] at h
  obtain ⟨_,_,w,e,q⟩ := h
  rcases spine_predecessor _ _ _ _ e _ (indexOf (Item G) j).isLt.le q with
    ⟨he,_⟩ | ⟨k,_,he⟩ <;> cases he

private theorem no_parent_jump (k : V ⊕ Item G) (b c : Bool) :
    ¬ binaryArc (route G) (.inl (parentNode (route G) k b))
      (.inl (parentNode (route G) k c)) := by
  rcases k with v | j
  · intro h
    have hlt := (binary_order _ _ _ h).2.2
    cases b <;> cases c <;> simp [parentNode, layer, blockRoot, cutNode] at hlt <;> try omega
    exact no_local_jump G v h
  · exact no_marker_jump G j b c

private theorem no_transitive_triple {x y z : Extended V (Item G)}
    (a : binaryArc (route G) x y) (b : binaryArc (route G) y z)
    (c : binaryArc (route G) x z) : False := by
  rcases z with u | k
  · have he := binary_single_input _ u x y c b
    subst y
    exact (lt_irrefl _) (binary_order _ _ _ a).2.2
  · have hi := (reticulation_profile G k).2.1
    rcases (hi x).mp ((binary_input _ _ _).mp c) with rfl | rfl <;>
      rcases (hi y).mp ((binary_input _ _ _).mp b) with rfl | rfl
    · exact no_parent_jump G k false false a
    · exact no_parent_jump G k false true a
    · exact no_parent_jump G k true false a
    · exact no_parent_jump G k true true a

private theorem no_cycle_triple {x y z : Extended V (Item G)}
    (a : binaryArc (route G) x y) (b : binaryArc (route G) y z)
    (c : binaryArc (route G) z x) : False :=
  ((binary_order _ _ _ c).2.2).not_ge
    (((binary_order _ _ _ a).2.2).trans (binary_order _ _ _ b).2.2).le

/-- No three vertices form a triangle in the underlying undirected binary network. -/
theorem binary_triangle_free (x y z : Extended V (Item G)) :
    ¬ ((binaryArc (route G) x y ∨ binaryArc (route G) y x) ∧
       (binaryArc (route G) y z ∨ binaryArc (route G) z y) ∧
       (binaryArc (route G) z x ∨ binaryArc (route G) x z)) := by
  rintro ⟨(a|a),(b|b),(c|c)⟩
  · exact no_cycle_triple G a b c
  · exact no_transitive_triple G a b c
  · exact no_transitive_triple G c a b
  · exact no_transitive_triple G c b a
  · exact no_transitive_triple G b c a
  · exact no_transitive_triple G a c b
  · exact no_transitive_triple G b a c
  · exact no_cycle_triple G a c b

end TreeChildCount
