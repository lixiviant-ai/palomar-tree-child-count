module
public import TreeCount.Width
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
open Finset
namespace TreeChildCount.Width

variable {V ι : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {k : ℕ} {B F : Finset V}

private lemma dyadic_row (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : V → ℕ) (F S : Finset V) :
    ∃ z : ℤ, |z| ≤ 2 ^ (F.card + ∑ v ∈ F, A v) ∧
      row G (fun v => -(1/2 : ℚ) ^ A v) F S = (z : ℚ) / 2 ^ (∑ v ∈ F, A v) := by
  let e := ∑ v ∈ F, A v
  let term := fun I : Finset V => if G.IsIndepSet (↑(S ∪ I) : Set V)
    then (-1 : ℤ) ^ I.card * 2 ^ (e - ∑ v ∈ I, A v) else 0
  refine ⟨∑ I ∈ F.powerset, term I,?_,?_⟩
  · calc
      _ ≤ ∑ I ∈ F.powerset, |term I| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _I ∈ F.powerset, (2 : ℤ) ^ e := by
        refine sum_le_sum fun I _ => ?_
        unfold term
        split
        · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
          exact pow_le_pow_right₀ (by decide) (Nat.sub_le _ _)
        · rw [abs_zero]; positivity
      _ = _ := by rw [sum_const, card_powerset, nsmul_eq_mul, pow_add]; push_cast; rfl
  · rw [row, Int.cast_sum, div_eq_mul_inv (∑ _x ∈ _, _), sum_mul]
    refine sum_congr rfl fun I hi => ?_
    have hle : (∑ v ∈ I, A v) ≤ e :=
      sum_le_sum_of_subset_of_nonneg (mem_powerset.mp hi) (fun _ _ _ => Nat.zero_le _)
    unfold term
    split
    · push_cast
      rw [prod_neg,prod_pow_eq_pow_sum,one_div_pow,pow_sub₀ (2 : ℚ) (by decide) hle]
      unfold e
      field_simp
    · simp

/-- With the attachment weights, every computed row admits a signed
integer numerator of magnitude at most `2^(2|V|+2|ι|)` and a denominator
`2^e` with `e ≤ |V|+2|ι|`. This bound is uniform in the bag width. -/
theorem row_bits [Fintype V] [Fintype ι] (opt : ι → Bool → Option V)
    (t : Nice G k B F) (S : Finset V) (hs : S ⊆ B) :
    ∃ (e : ℕ) (z : ℤ), e ≤ Fintype.card V + 2 * Fintype.card ι ∧
      |z| ≤ 2 ^ (2 * Fintype.card V + 2 * Fintype.card ι) ∧
      fetch (table (fun v => -(1/2 : ℚ) ^ (deg opt v + 1)) t) S =
        (z : ℚ) / 2 ^ e := by
  let A := fun v => deg opt v + 1
  have h : (∑ v ∈ F, A v) ≤ Fintype.card V + 2 * Fintype.card ι := by
    have hm : (∑ j, mult opt F j) ≤ ∑ _j : ι, 2 := by
      exact sum_le_sum fun j _ => (Nat.le_add_left _ _).trans (avoid_add_mult opt F j).le
    rw [sum_const,card_univ,smul_eq_mul,mul_comm] at hm
    unfold A
    rw [sum_add_distrib, ← sum_mult_eq_sum_deg, sum_const, smul_eq_mul, mul_one, add_comm]
    exact Nat.add_le_add (card_le_univ F) hm
  obtain ⟨z,hz,he⟩ := dyadic_row G A F S
  refine ⟨_,z,h,hz.trans (pow_le_pow_right₀ (by decide) ?_),?_⟩
  · have := card_le_univ F
    omega
  · rw [table_correct _ _ _ hs]
    exact he

end TreeChildCount.Width
