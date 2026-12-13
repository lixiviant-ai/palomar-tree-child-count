module
public import TreeCount.Paths
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section
open Finset
namespace TreeChildCount.Width

variable {V : Type*} [DecidableEq V]

/-- A nice decomposition of width at most k. The indices are the current
bag and the vertices already forgotten below it. At an introduction, no
edge can go to a forgotten vertex. At a join the two interiors are
disjoint and have no cross-edge. The complete input has indices ∅, univ. -/
inductive Nice (G : SimpleGraph V) (k : ℕ) : Finset V → Finset V → Type _ where
  | leaf : Nice G k ∅ ∅
  | introduce {B F} (v : V) (t : Nice G k B F) (hb : v ∉ B) (hf : v ∉ F)
      (sep : ∀ u ∈ F, ¬G.Adj v u) (size : (insert v B : Finset V).card ≤ k+1) :
      Nice G k (insert v B) F
  | forget {B F} (v : V) (t : Nice G k (insert v B) F) (hb : v ∉ B) (hf : v ∉ F) :
      Nice G k B (insert v F)
  | join {B F H} (a : Nice G k B F) (b : Nice G k B H) (dis : Disjoint F H)
      (sep : ∀ x ∈ F, ∀ y ∈ H, ¬G.Adj x y) : Nice G k B (F ∪ H)

variable {G : SimpleGraph V} {k : ℕ} {B F H : Finset V}

/-- Build a finite table with a row for each subset of B. -/
def store (B : Finset V) (f : Finset V → ℚ) : Finset (Finset V × ℚ) :=
  B.powerset.map ⟨fun S => (S, f S), fun _ _ h => congrArg Prod.fst h⟩

/-- Linear table lookup, summing the matching rows. -/
def fetch (T : Finset (Finset V × ℚ)) (S : Finset V) : ℚ :=
  ∑ p ∈ T, if p.1 = S then p.2 else 0

theorem fetch_store (S : Finset V) (h : S ⊆ B) (f : Finset V → ℚ) :
    fetch (store B f) S = f S := by
  rw [fetch, store, sum_map]
  change (∑ I ∈ B.powerset, if I = S then f I else 0) = f S
  simp [h]

variable [DecidableRel G.Adj]

/-- Evaluate both child tables once at a join. Forbidden states have value
zero. A selected vertex contributes its weight only at the forget node. -/
def table (w : V → ℚ) : {B F : Finset V} → Nice G k B F → Finset (Finset V × ℚ)
  | _, _, .leaf => store ∅ fun _ => 1
  | _, _, .introduce (B := B) v t _ _ _ _ =>
    let T := table w t
    store (insert v B) fun S => if G.IsIndepSet (S : Set V) then fetch T (S.erase v) else 0
  | B, _, .forget v t _ _ =>
    let T := table w t
    store B fun S => fetch T S + w v * fetch T (insert v S)
  | B, _, .join a b _ _ =>
    let U := table w a
    let W := table w b
    store B fun S => fetch U S * fetch W S

/-- Specification of a row. Sum over compatible subsets of the forgotten
interior. No bag vertex carries its weight yet. -/
def row (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℚ) (F S : Finset V) : ℚ :=
  ∑ I ∈ F.powerset, if G.IsIndepSet (↑(S ∪ I) : Set V) then ∏ v ∈ I, w v else 0

omit [DecidableRel G.Adj] in
private lemma compatible (S A D : Finset V) (h : ∀ x ∈ A, ∀ y ∈ D, ¬ G.Adj x y) :
    G.IsIndepSet (↑(S ∪ (A ∪ D)) : Set V) ↔
      G.IsIndepSet (↑(S ∪ A) : Set V) ∧ G.IsIndepSet (↑(S ∪ D) : Set V) := by
  simp only [coe_union, SimpleGraph.isIndepSet_iff]
  constructor
  · intro hi
    exact ⟨hi.mono (Set.union_subset_union_right _ Set.subset_union_left),
      hi.mono (Set.union_subset_union_right _ Set.subset_union_right)⟩
  · rintro ⟨ha,hd⟩ x (hx|hx|hx) y (hy|hy|hy) e
    · exact ha (.inl hx) (.inl hy) e
    · exact ha (.inl hx) (.inr hy) e
    · exact hd (.inl hx) (.inr hy) e
    · exact ha (.inr hx) (.inl hy) e
    · exact ha (.inr hx) (.inr hy) e
    · exact h x hx y hy
    · exact hd (.inr hx) (.inl hy) e
    · exact fun g => h y hy x hx g.symm
    · exact hd (.inr hx) (.inr hy) e

lemma introduce_row (w : V → ℚ) (S : Finset V) (v : V)
    (h : ∀ u ∈ F, ¬G.Adj v u) :
    row G w F S = if G.IsIndepSet (S : Set V) then row G w F (S.erase v) else 0 := by
  unfold row
  rw [ite_sum_zero]
  refine sum_congr rfl fun I hi => ?_
  have he : S.erase v ∪ (S ∩ {v}) = S := by
    ext x
    simp
    tauto
  have hs := compatible (G := G) (S.erase v) (S ∩ {v}) I (by
    intro x hx y hy
    obtain rfl : x = v := mem_singleton.mp (mem_inter.mp hx).2
    exact h y (mem_powerset.mp hi hy))
  rw [← union_assoc, he] at hs
  simp only [hs, ite_and]

lemma forget_row (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℚ) (S : Finset V)
    (v : V) (h : v ∉ F) :
    row G w (insert v F) S = row G w F S + w v * row G w F (insert v S) := by
  unfold row
  rw [sum_powerset_insert h, mul_sum]
  congr 1
  refine sum_congr rfl fun I hi => ?_
  have hv : v ∉ I := fun hv => h (mem_powerset.mp hi hv)
  rw [prod_insert hv, union_insert, insert_union, mul_ite_zero]

lemma join_row (w : V → ℚ) (S : Finset V) (hd : Disjoint F H)
    (h : ∀ x ∈ F, ∀ y ∈ H, ¬G.Adj x y) :
    row G w (F ∪ H) S = row G w F S * row G w H S := by
  unfold row
  symm
  rw [sum_mul_sum, ← sum_product']
  have side (p : Finset V × Finset V) (hp : p ∈ F.powerset ×ˢ H.powerset) :
      p.1 ⊆ F ∧ p.2 ⊆ H := by simpa only [mem_product,mem_powerset] using hp
  have inv (p : Finset V × Finset V) (hp : p ∈ F.powerset ×ˢ H.powerset) :
      ((p.1 ∪ p.2) ∩ F, (p.1 ∪ p.2) ∩ H) = p := by
    obtain ⟨ha,hb⟩ := side p hp
    have hn := disjoint_left.mp hd
    apply Prod.ext <;> ext x <;> simp only [mem_inter,mem_union] <;>
      specialize hn (a := x) <;> grind
  refine sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨ha,hb⟩ := side p hp
    exact mem_powerset.mpr (union_subset_union ha hb)
  · intro p hp q hq he
    exact (inv p hp).symm.trans ((congrArg (fun t => (t ∩ F,t ∩ H)) he).trans (inv q hq))
  · intro t ht
    refine ⟨(t ∩ F,t ∩ H),mem_product.mpr
      ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩,?_⟩
    exact (inter_union_distrib_left t F H).symm.trans (inter_eq_left.mpr (mem_powerset.mp ht))
  · intro p hp
    obtain ⟨ha,hb⟩ := side p hp
    have hs := compatible S p.1 p.2 (G := G) (fun x hx y hy => h x (ha hx) y (hb hy))
    rw [prod_union (hd.mono ha hb)]
    simp only [hs, ite_and, ite_mul, mul_ite, zero_mul, mul_zero]
    split_ifs <;> rfl

/-- Every table entry is the signed partition sum of its compatible completions. -/
theorem table_correct (w : V → ℚ) (t : Nice G k B F) (S : Finset V) (hs : S ⊆ B) :
    fetch (table w t) S = row G w F S := by
  induction t generalizing S with
  | leaf =>
    obtain rfl := subset_empty.mp hs
    rw [table, fetch_store ∅ (by simp)]
    simp [row,SimpleGraph.isIndepSet_iff]
  | @introduce B F v t _ _ sep _ ih =>
    rw [table,fetch_store S hs, introduce_row w S v sep, ih]
    intro x hx
    exact (mem_insert.mp (hs (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
  | @forget B F v t _ hf ih =>
    rw [table,fetch_store S hs, forget_row G w S v hf, ih, ih]
    · exact insert_subset_insert v hs
    · exact hs.trans (subset_insert _ _)
  | join a b hd sep ha hb =>
    rw [table,fetch_store S hs,join_row w S hd sep,ha S hs,hb S hs]

end TreeChildCount.Width
