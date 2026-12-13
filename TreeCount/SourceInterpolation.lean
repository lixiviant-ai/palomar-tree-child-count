module

public import TreeCount.SourceRegular
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

open Finset Polynomial
namespace TreeChildCount

/-- The evaluation point for a graph of degree `d` after adding `s`
private markers to every vertex. -/
def samplePoint (d s : ℕ) : ℚ := -(1 / 2 : ℚ) ^ (d + s + 1)

private lemma distinct_nodes (d k : ℕ) :
    Function.Injective (fun s : Fin (k+1) => samplePoint d s) := by
  intro s t hst
  simp only [samplePoint, neg_inj] at hst
  have h := pow_right_injective₀ (by norm_num : (0 : ℚ) < 1 / 2) (by norm_num) hst
  apply Fin.ext
  omega

private lemma interpolate_at_one {k : ℕ} (p : ℚ[X]) (hp : p.degree < ((k+1 : ℕ) : WithBot ℕ))
    (x : Fin (k+1) → ℚ) (hx : Function.Injective x) :
    p.eval 1 = ∑ s, p.eval (x s) * ∏ j ∈ univ.erase s, (1 - x j) / (x s - x j) := by
  have hinj : Set.InjOn x (univ : Finset (Fin (k+1))) := hx.injOn
  have hdeg : p.degree < #(univ : Finset (Fin (k+1))) := by simpa using hp
  have h := Lagrange.eq_interpolate hinj hdeg
  conv_lhs => rw [h]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_congr rfl (fun s _ => ?_)
  rw [eval_mul, eval_C, Lagrange.basis, eval_prod]
  congr 1
  refine prod_congr rfl (fun j _ => ?_)
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
  rw [div_eq_mul_inv, mul_comm]

variable {V : Type*} [Fintype V]

/-- Given a common family of independent sets of size at most `k` and
`k+1` attachment models of uniform degrees `d,d+1,…,d+k`, recover the
cardinality of that family from their normalised path-cluster counts. -/
theorem interpolate_family [DecidableEq V] (d k : ℕ)
    {ι : Fin (k+1) → Type*} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
    [∀ s, Indexed (ι s)] [∀ s, Indexed (V ⊕ ι s)]
    (a : ∀ s, ι s → Bool → Option V) (S : Finset (Finset V))
    (hs : ∀ I ∈ S, I.card ≤ k)
    (hd : ∀ s v, deg (a s) v = d + s.val)
    (hf : ∀ s, univ.filter (Indep (a s)) = S)
    (ht : ∀ s j, a s j false ≠ a s j true) :
    (S.card : ℚ) = ∑ s : Fin (k+1),
      ((pathCount (a s) : ℚ) / 2 ^ (Fintype.card V + Fintype.card (ι s))) *
      ∏ j ∈ univ.erase s, (1 - samplePoint d j) / (samplePoint d s - samplePoint d j) := by
  let p : ℚ[X] := ∑ I ∈ S, X ^ I.card
  have hp : p.degree < ((k+1 : ℕ) : WithBot ℕ) := by
    unfold p
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro I hi
    rw [degree_X_pow]
    exact_mod_cast Nat.lt_succ_of_le (hs I hi)
  have he : p.eval 1 = S.card := by simp [p,eval_finsetSum]
  rw [← he,interpolate_at_one p hp _ (distinct_nodes d k)]
  refine sum_congr rfl (fun s _ => ?_)
  have hh : pathCount (a s) = displayed (a s) := by
    unfold pathCount displayed
    simp only [reach_clusters]
  rw [hh, displayed_eq _ (ht s)]
  push_cast
  rw [count_eq_weighted_indep, mul_div_cancel_left₀ _ (by positivity), hf s]
  simp only [p, eval_finsetSum, eval_pow, eval_X, samplePoint, hd, prod_const]

/-- On every positive-degree regular graph, including every cubic graph,
the independent set count is a rational combination of the counts obtained
with zero through half the number of vertices (rounded down) private markers
per vertex. -/
theorem regular_interpolation [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hd : ∀ v, G.degree v = d) (hp : 0 < d) :
    (independentCount G : ℚ) = ∑ s : Fin (Fintype.card V / 2 + 1),
      ((pathCount (regularRoute G s) : ℚ) /
        2 ^ (Fintype.card V + Fintype.card (RegularItem G s))) *
      ∏ j ∈ univ.erase s, (1 - samplePoint d j) / (samplePoint d s - samplePoint d j) := by
  classical
  let S := univ.filter (Indep (route G))
  have he : independentCount G = S.card := by
    unfold independentCount
    congr 1
    ext I
    simp only [S, mem_filter, mem_univ, true_and, route_indep]
  rw [he]
  refine interpolate_family (ι := fun s => RegularItem G s) d (Fintype.card V / 2)
    (fun s => regularRoute G s) S ?_ ?_ ?_ (fun s => regular_distinct G s)
  · intro I hi
    exact regular_half G d hd hp I ((route_indep G I).mp (mem_filter.mp hi).2)
  · intro s v
    rw [regular_degree, hd]
  · intro s
    ext I
    simp only [S, mem_filter, mem_univ, true_and, route_indep, regular_indep]

end TreeChildCount
