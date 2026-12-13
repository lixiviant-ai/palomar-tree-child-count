module

public import TreeCount.Basic

/-!
# From attachment counts to a single residue

Expanding the product over empty vertex components gives one term per subset.
Dependent subsets contribute zero. If each vertex has as many incident items
as there are vertices, the relation `2^(|V|+1) = -1` makes the remaining terms
identical. The proof uses no division, so the modulus may be composite.
-/

@[expose] public section

open Finset

namespace TreeChildCount

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

lemma two_pow_card_occupied (opt : ι → Bool → Option V) (η : ι → Bool) :
    (2 : ℤ) ^ #(occupied opt η) =
      ∏ v, ((-(if v ∈ occupied opt η then 0 else 1 : ℤ)) + 2) := by
  have h : ∀ v, ((-(if v ∈ occupied opt η then 0 else 1 : ℤ)) + 2) =
      (if v ∈ occupied opt η then 2 else 1) := by
    intro v; split_ifs <;> norm_num
  simp_rw [h]
  rw [Fintype.prod_ite_mem, prod_const]

lemma not_mem_occupied (opt : ι → Bool → Option V) (η : ι → Bool) (v : V) :
    v ∉ occupied opt η ↔ ∀ j, opt j (η j) ≠ some v := by
  simp [occupied]

/-- Expand the count by inclusion–exclusion over empty components. -/
theorem signed_expansion [DecidableEq ι] (opt : ι → Bool → Option V) :
    ∑ η : ι → Bool, (2 : ℤ) ^ #(occupied opt η) =
      ∑ I : Finset V, (-1) ^ #I * 2 ^ (Fintype.card V - #I) * ∏ j, (avoid opt I j : ℤ) := by
  have h1 : ∀ η : ι → Bool, (2 : ℤ) ^ #(occupied opt η) =
      ∑ I : Finset V, (-1) ^ #I * 2 ^ (Fintype.card V - #I) *
        ∏ j, (if ∀ v ∈ I, opt j (η j) ≠ some v then (1 : ℤ) else 0) := by
    intro η
    rw [two_pow_card_occupied, prod_add, powerset_univ]
    refine sum_congr rfl (fun I _ => ?_)
    rw [prod_neg, prod_const, card_univ_sdiff, Fintype.prod_boole]
    have h2 : ∀ v, (if v ∈ occupied opt η then (0 : ℤ) else 1) =
        if v ∉ occupied opt η then 1 else 0 := by
      intro v; split_ifs <;> simp_all
    simp_rw [h2]
    rw [prod_boole]
    have h3 : (∀ v ∈ I, v ∉ occupied opt η) ↔ ∀ j, ∀ v ∈ I, opt j (η j) ≠ some v := by
      simp only [not_mem_occupied]
      exact ⟨fun h j v hv => h v hv j, fun h v hv j => h j v hv⟩
    simp only [h3]
    ring
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl (fun I _ => ?_)
  rw [← mul_sum]
  congr 1
  have h4 := sum_prod_piFinset (univ : Finset Bool)
    (fun j b => if ∀ v ∈ I, opt j b ≠ some v then (1 : ℤ) else 0)
  rw [Fintype.piFinset_univ] at h4
  rw [show (∑ η : ι → Bool, ∏ j, (if ∀ v ∈ I, opt j (η j) ≠ some v then (1 : ℤ) else 0)) =
      ∏ j, ∑ b : Bool, (if ∀ v ∈ I, opt j b ≠ some v then (1 : ℤ) else 0) from h4]
  refine prod_congr rfl (fun j _ => ?_)
  simp [avoid, sum_boole]

omit [Fintype ι] in
lemma avoid_add_mult (opt : ι → Bool → Option V) (I : Finset V) (j : ι) :
    avoid opt I j + mult opt I j = 2 := by
  unfold avoid mult
  have := card_filter_add_card_filter_not
    (s := (univ : Finset Bool)) (fun b => ∀ v ∈ I, opt j b ≠ some v)
  simp only [card_univ, Fintype.card_bool] at this
  have hf : (univ.filter fun b : Bool => ∃ v ∈ I, opt j b = some v) =
      univ.filter (fun b : Bool => ¬ ∀ v ∈ I, opt j b ≠ some v) :=
    filter_congr (fun b _ => by simp)
  rw [hf]
  exact this

omit [Fintype V] in
/-- Double counting: total multiplicity into `I` equals the sum of degrees over `I`. -/
lemma sum_mult_eq_sum_deg (opt : ι → Bool → Option V) (I : Finset V) :
    ∑ j, mult opt I j = ∑ v ∈ I, deg opt v := by
  unfold mult deg
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun b _ => ?_)
  rcases opt j b with _ | w
  · simp
  · simp [sum_ite_eq]

/-- Graph specialisation, independent case: `∏ avoid * 2^{∑_{v∈I} deg v} = 2^{|ι|}`. -/
theorem prod_avoid_indep (opt : ι → Bool → Option V) (I : Finset V) (hI : Indep opt I) :
    (∏ j, avoid opt I j) * 2 ^ (∑ v ∈ I, deg opt v) = 2 ^ Fintype.card ι := by
  rw [← sum_mult_eq_sum_deg, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← card_univ,
    ← prod_const]
  refine prod_congr rfl (fun j _ => ?_)
  have h1 := avoid_add_mult opt I j
  have h2 := hI j
  interval_cases hm : mult opt I j <;> omega

/-- Graph specialisation, dependent case: some reticulation is forced nowhere. -/
theorem prod_avoid_not_indep (opt : ι → Bool → Option V) (I : Finset V) (hI : ¬ Indep opt I) :
    ∏ j, avoid opt I j = 0 := by
  simp only [Indep, not_forall, not_le] at hI
  obtain ⟨j, hj⟩ := hI
  apply prod_eq_zero (mem_univ j)
  have h1 := avoid_add_mult opt I j
  omega

/-- The sum of local multiplicities over all attachments equals
`2^R` times a weighted independence polynomial with activities `-(1/2)^{deg v + 1}`,
where `R = |V| + |ι|` is the reticulation number. -/
theorem count_eq_weighted_indep [DecidableEq ι] (opt : ι → Bool → Option V) :
    ∑ η : ι → Bool, (2 : ℚ) ^ #(occupied opt η) =
      2 ^ (Fintype.card V + Fintype.card ι) *
        ∑ I ∈ (univ.filter (Indep opt)), ∏ v ∈ I, (-(1 / 2 : ℚ) ^ (deg opt v + 1)) := by
  have hZ := signed_expansion opt
  have hQ : ∑ η : ι → Bool, (2 : ℚ) ^ #(occupied opt η) =
      ∑ I : Finset V, (-1) ^ #I * 2 ^ (Fintype.card V - #I) * ∏ j, (avoid opt I j : ℚ) := by
    have := congrArg (fun z : ℤ => (z : ℚ)) hZ
    push_cast at this
    exact this
  rw [hQ, sum_filter, mul_sum]
  refine sum_congr rfl (fun I _ => ?_)
  split_ifs with hI
  · have hp := prod_avoid_indep opt I hI
    have hpq : (∏ j, (avoid opt I j : ℚ)) * 2 ^ (∑ v ∈ I, deg opt v) = 2 ^ Fintype.card ι := by
      exact_mod_cast hp
    have hA : (∏ j, (avoid opt I j : ℚ)) = 2 ^ Fintype.card ι / 2 ^ (∑ v ∈ I, deg opt v) :=
      eq_div_of_mul_eq (by positivity) hpq
    have hcard : #I ≤ Fintype.card V := card_le_univ I
    have hprod : ∏ v ∈ I, (-(1 / 2 : ℚ) ^ (deg opt v + 1)) =
        (-1) ^ #I * ((1 / 2) ^ #I * (1 / 2) ^ (∑ v ∈ I, deg opt v)) := by
      rw [prod_neg, prod_pow_eq_pow_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
        pow_add]
      ring
    rw [hprod, hA, pow_sub₀ (2 : ℚ) two_ne_zero hcard, one_div_pow, one_div_pow]
    field_simp
    ring
  · have h0 : (∏ j, (avoid opt I j : ℚ)) = 0 := by exact_mod_cast prod_avoid_not_indep opt I hI
    rw [h0]; simp

/-- **Single-query congruence.** Suppose each vertex occurs in exactly
`|V|` item-choice pairs. Modulo `2^(|V|+1)+1`, the sum of two to the number
of occupied vertices over all marker assignments equals `2^(|V|+|ι|)`
times the number of independent subsets. -/
theorem modular_count [DecidableEq ι] (opt : ι → Bool → Option V)
    (hdeg : ∀ v, deg opt v = Fintype.card V) :
    (∑ η : ι → Bool, (2 : ZMod (2 ^ (Fintype.card V + 1) + 1)) ^ #(occupied opt η)) =
      2 ^ (Fintype.card V + Fintype.card ι) *
        ((univ.filter (Indep opt)).card : ZMod (2 ^ (Fintype.card V + 1) + 1)) := by
  let M := 2 ^ (Fintype.card V + 1) + 1
  have hneg : (-1 : ZMod M) = 2 ^ (Fintype.card V + 1) := by
    apply Eq.symm
    apply eq_neg_of_add_eq_zero_left
    have h := ZMod.natCast_self M
    unfold M at *
    push_cast at h
    exact h
  have hs := congrArg (fun z : ℤ => (z : ZMod M)) (signed_expansion opt)
  push_cast at hs
  rw [hs, ← sum_boole (p := Indep opt), mul_sum]
  refine sum_congr rfl fun I _ => ?_
  split_ifs with hI
  · have hp := congrArg (fun n : ℕ => (n : ZMod M)) (prod_avoid_indep opt I hI)
    push_cast at hp
    simp only [hdeg, sum_const, smul_eq_mul] at hp
    have he : (Fintype.card V + 1) * #I + (Fintype.card V - #I) =
        Fintype.card V + #I * Fintype.card V := by
      have := card_le_univ I
      rw [add_mul, one_mul, Nat.mul_comm (Fintype.card V)]
      omega
    rw [hneg, ← pow_mul, ← pow_add, he, pow_add (2 : ZMod M), mul_assoc,
      mul_comm (2 ^ (#I * Fintype.card V) : ZMod M), hp,
      pow_add (2 : ZMod M), mul_one]
  · have h0 := congrArg (fun n : ℕ => (n : ZMod M)) (prod_avoid_not_indep opt I hI)
    push_cast at h0
    rw [h0, mul_zero, mul_zero]

end TreeChildCount
