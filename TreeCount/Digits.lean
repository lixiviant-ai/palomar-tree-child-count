module

public import TreeCount.Shift

@[expose] public section

open Finset

namespace TreeChildCount

/-- Read the size-`k` coefficient from one answer `D` on the query for an
`m`-vertex, `e`-edge graph. Starting with the signed shift, remove `m-k`
digits by negating the Euclidean quotient at each step. The final remainder
lies between zero and `2^(m+1)-1`. -/
def sizeDigit (m e D k : ℕ) : ℕ :=
  let B := (2 : ℤ) ^ (m+1)
  let z := (-1 : ℤ) ^ m * 2 ^ e * D
  (((fun x : ℤ => -(x / B))^[m-k] z) % B).toNat

/-- Number of independent subsets of exactly `k` vertices. -/
noncomputable def independentSize {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  exact #{I : Finset V | G.IsIndepSet (I : Set V) ∧ I.card = k}

variable {V : Type*}

private def tailValue (S : Finset (Finset V)) (B : ℤ) (n : ℕ) : ℤ :=
  ∑ I ∈ S, if I.card ≤ n then (-B) ^ (n - I.card) else 0

private lemma tail_step (S : Finset (Finset V)) (B : ℤ) (n : ℕ) :
    tailValue S B (n+1) =
      (#{I ∈ S | I.card = n+1} : ℤ) + B * (-tailValue S B n) := by
  unfold tailValue
  rw [natCast_card_filter, ← sum_neg_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun I _ => ?_
  by_cases h : I.card ≤ n
  · rw [ite_eq_left (Nat.le_succ_of_le h), ite_eq_right (by omega), ite_eq_left h,
      show n+1-I.card = n-I.card+1 by omega, pow_succ']
    ring
  · by_cases he : I.card = n+1
    · simp [he]
    · rw [ite_eq_right (by omega), ite_eq_right he, ite_eq_right h]
      ring

private lemma coeff_lt (S : Finset (Finset V)) (B : ℤ) (h : (S.card : ℤ) < B) (k : ℕ) :
    (#{I ∈ S | I.card = k} : ℤ) < B := by
  exact lt_of_le_of_lt (Int.ofNat_le.mpr (card_filter_le _ _)) h

private lemma tail_digit (S : Finset (Finset V)) (B : ℤ) (h : (S.card : ℤ) < B)
    (k j : ℕ) :
    ((fun x : ℤ => -(x / B))^[j] (tailValue S B (k+j))) % B =
      (#{I ∈ S | I.card = k} : ℤ) := by
  induction j with
  | zero =>
    simp only [Nat.add_zero, Function.iterate_zero_apply]
    have hl := coeff_lt S B h k
    cases k with
    | zero =>
      have h0 : tailValue S B 0 = (#{I ∈ S | I.card = 0} : ℤ) := by
        simp only [tailValue, natCast_card_filter, Nat.zero_sub, pow_zero, Nat.le_zero]
      rw [h0, Int.emod_eq_of_lt (by omega) hl]
    | succ n =>
      rw [tail_step, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hl]
  | succ j ih =>
    have hl := coeff_lt S B h (k+j+1)
    rw [Function.iterate_succ_apply, ← Nat.add_assoc, tail_step]
    rw [Int.add_mul_ediv_left _ _ (by omega : B ≠ 0),
      Int.ediv_eq_zero_of_lt (by omega) hl, zero_add, neg_neg]
    exact ih

private lemma shifted_eq [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (-1 : ℤ) ^ Fintype.card V * 2 ^ G.edgeFinset.card * pathCount (route G) =
      tailValue (univ.filter (Indep (route G))) (2 ^ (Fintype.card V + 1)) (Fintype.card V) := by
  let m := Fintype.card V
  let e := G.edgeFinset.card
  let c := Fintype.card (Item G)
  have he : e + (m+c) = (m+1)*m := by
    have hh : c + e = m ^ 2 := item_card_eq G
    rw [add_mul, one_mul, ← pow_two, ← hh]
    omega
  have hD : pathCount (route G) =
      ∑ η : Item G → Bool, 2 ^ #(occupied (route G) η) := by
    unfold pathCount
    simp only [reach_clusters]
    exact displayed_eq _ (route_distinct G)
  rw [hD]
  apply Int.cast_injective (α := ℚ)
  unfold tailValue
  push_cast
  rw [count_eq_weighted_indep, ← mul_assoc, mul_assoc ((-1 : ℚ) ^ m),
    ← pow_add, he, pow_mul, ← mul_pow, neg_one_mul, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hI : I.card ≤ m := card_le_univ I
  rw [ite_eq_left hI]
  simp only [route_deg, prod_const, one_div, ← inv_neg, inv_pow]
  have hn : -(2 : ℚ) ^ (m+1) ≠ 0 := neg_ne_zero.mpr (by positivity)
  rw [pow_sub₀ _ hn hI]

/-- **All sizes from one query.** For each `k` from zero to the vertex count,
the digit at position `m-k` in base `-2^(m+1)` of the signed shift of the
distinct path-cluster count equals the number of independent sets of size `k`. -/
theorem all_sizes {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : k ≤ Fintype.card V) :
    sizeDigit (Fintype.card V) G.edgeFinset.card (pathCount (route G)) k =
      independentSize G k := by
  classical
  let m := Fintype.card V
  let S := univ.filter (Indep (route G))
  have h : (S.card : ℤ) < 2 ^ (m+1) := by
    have hb := card_le_univ S
    rw [Fintype.card_finset] at hb
    exact_mod_cast lt_of_le_of_lt hb (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (Nat.lt_succ_self m))
  have hd := tail_digit S _ h k (m-k)
  rw [Nat.add_sub_of_le hk, ← shifted_eq G] at hd
  unfold sizeDigit independentSize
  dsimp only
  rw [hd, Int.toNat_natCast]
  congr 1
  ext I
  simp [S, route_indep]

end TreeChildCount
