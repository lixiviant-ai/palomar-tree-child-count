module

public import TreeCount.Paths
public import Mathlib.Order.Sum.Order
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

open Finset
namespace TreeChildCount

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Keep only the increasing edge pairs from the full marker set. -/
abbrev EdgeMarker := {j : Item G // G.Adj j.val.1 j.val.2}

/-- One shared marker for each edge and `s` private markers at each vertex. -/
abbrev RegularItem (s : ℕ) := EdgeMarker G ⊕ (V × Fin s)

/-- Shared markers are ordered by their item positions, followed by private
markers ordered by owner and padding index. -/
@[instance_reducible] def regularOrder (s : ℕ) : LinearOrder (RegularItem G s) :=
  letI : LinearOrder (EdgeMarker G) := LinearOrder.lift'
    (fun e : EdgeMarker G => indexOf (Item G) e.val)
    (fun _ _ he => Subtype.ext ((indexOf (Item G)).injective he))
  letI : LinearOrder (V × Fin s) := LinearOrder.lift' (@toLex (V × Fin s)) (fun _ _ h => h)
  LinearOrder.lift' (@toLex (RegularItem G s)) (fun _ _ h => h)

/-- Marker ranks in regular graph samples. -/
instance regularIndex (s : ℕ) : Indexed (RegularItem G s) :=
  letI := regularOrder G s
  indexList (Build.vertexList _) Build.vertexList_nodup Build.vertexList_all

/-- Component ranks in regular graph samples. -/
instance regularComponentIndex (s : ℕ) : Indexed (V ⊕ RegularItem G s) :=
  letI := regularOrder G s
  letI : LinearOrder (V ⊕ RegularItem G s) :=
    LinearOrder.lift' (@toLex (V ⊕ RegularItem G s)) (fun _ _ h => h)
  indexList (Build.vertexList _) Build.vertexList_nodup Build.vertexList_all
/-- Each shared marker chooses one endpoint. Private markers can go to
their owner or to their own private component. -/
def regularRoute (s : ℕ) (j : RegularItem G s) (b : Bool) : Option V :=
  Sum.elim (fun e => route G e.val b) (fun p => if b then none else some p.1) j

omit [Fintype V] in
lemma regular_distinct (s : ℕ) (j : RegularItem G s) :
    regularRoute G s j false ≠ regularRoute G s j true := by
  cases j with
  | inl e => exact route_distinct G e.val
  | inr p => simp [regularRoute]

omit [Fintype V] in
lemma regular_indep (s : ℕ) (I : Finset V) :
    Indep (regularRoute G s) I ↔ G.IsIndepSet (I : Set V) := by
  rw [← route_indep]
  constructor
  · intro h j
    by_cases hj : G.Adj j.val.1 j.val.2
    · exact h (.inl ⟨j,hj⟩)
    · exact (route_mult G I j).mpr fun ha => (hj ha).elim
  · intro h j
    cases j with
    | inl e => exact h e.val
    | inr p =>
      apply card_le_one.mpr
      intro a ha b hb
      cases a <;> cases b <;> simp_all [regularRoute]

omit [Fintype V] in
private lemma port_adj (v w : V) :
    G.Adj (port G v w).1.val.1 (port G v w).1.val.2 ↔ G.Adj v w := by
  unfold port
  split
  · rfl
  · exact G.adj_comm w v

private lemma edge_degree (v : V) :
    deg (fun j : EdgeMarker G => route G j.val) v = G.degree v := by
  let p := fun j : Item G => G.Adj j.val.1 j.val.2
  let f := fun j : Item G => #{b : Bool | route G j b = some v}
  have slots : ({z : Item G × Bool | p z.1 ∧ route G z.1 z.2 = some v} : Finset _) =
      (G.neighborFinset v).image (port G v) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hz,ht⟩
      obtain ⟨w,rfl⟩ := port_onto G v z ht
      exact ⟨w,(port_adj G v w).mp hz,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨(port_adj G v w).mpr hw,route_port G v w⟩
  calc
    _ = ∑ j ∈ univ.filter p, f j :=
      (sum_subtype _ (by simp [p]) f).symm
    _ = #{z : Item G × Bool | p z.1 ∧ route G z.1 z.2 = some v} := by
      rw [sum_filter]
      simp only [f, card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : G.Adj j.val.1 j.val.2 <;> simp [p,h]
    _ = _ := by rw [slots, card_image_of_injective _ (port_injective G v)]; rfl

lemma regular_degree (s : ℕ) (v : V) :
    deg (regularRoute G s) v = G.degree v + s := by
  rw [← edge_degree G v]
  unfold deg
  rw [Fintype.sum_sum_type]
  congr 1
  rw [Fintype.sum_prod_type]
  have h (w : V) (j : Fin s) :
      #{b : Bool | regularRoute G s (.inr (w,j)) b = some v} = if w = v then 1 else 0 := by
    rw [card_filter, Fintype.sum_bool]
    simp [regularRoute]
  simp_rw [h]
  simp

private lemma edge_count (d : ℕ) (hd : ∀ v, G.degree v = d) :
    2 * Fintype.card (EdgeMarker G) = Fintype.card V * d := by
  let a := fun j : EdgeMarker G => route G j.val
  have hm (j : EdgeMarker G) : mult a univ j = 2 := by
    rw [mult, card_filter, Fintype.sum_bool]
    simp [a, route, j.property]
  have h := sum_mult_eq_sum_deg a univ
  simp only [hm, a, edge_degree, hd, sum_const, card_univ, smul_eq_mul] at h
  exact (mul_comm _ _).trans h

/-- For a regular graph of positive degree every independent set has at most
half the vertices. This bounds the degree of its independence polynomial. -/
theorem regular_half (d : ℕ) (hd : ∀ v, G.degree v = d) (hp : 0 < d)
    (I : Finset V) (hi : G.IsIndepSet (I : Set V)) :
    I.card ≤ Fintype.card V / 2 := by
  let a := fun j : EdgeMarker G => route G j.val
  have h : I.card * d ≤ Fintype.card (EdgeMarker G) := by
    calc
      _ = ∑ v ∈ I, deg a v := by simp [a,edge_degree,hd]
      _ = ∑ j, mult a I j := (sum_mult_eq_sum_deg a I).symm
      _ ≤ ∑ _j : EdgeMarker G, 1 := sum_le_sum fun j _ => (route_indep G I).mpr hi j.val
      _ = _ := by simp
  have hh : I.card * 2 ≤ Fintype.card V := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [← edge_count G d hd, mul_comm I.card, mul_assoc]
    exact Nat.mul_le_mul_left _ h
  omega

/-- Exact reticulation count after uniform padding, doubled to avoid division. -/
theorem regular_budget (d : ℕ) (hd : ∀ v, G.degree v = d) (s : ℕ) :
    2 * (Fintype.card V + Fintype.card (RegularItem G s)) =
      Fintype.card V * (2 + d + 2*s) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    mul_add, mul_add, edge_count G d hd]
  ring

end TreeChildCount
