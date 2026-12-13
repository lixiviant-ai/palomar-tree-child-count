module

public import TreeCount.Digits

@[expose] public section

namespace TreeChildCount

/-- Signed shift followed by `m` steps of negated Euclidean division.
The first entry yields the coefficient for size `m`, the last for size zero. -/
def digitTrace (m e D : ℕ) : List ℤ :=
  (List.range m).scanl (fun x _ => -(x / (2 : ℤ) ^ (m+1))) ((-1 : ℤ) ^ m * 2 ^ e * D)

private lemma fold_iterate (f : ℤ → ℤ) (l : List ℕ) (z : ℤ) :
    l.foldl (fun x _ => f x) z = f^[l.length] z := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, List.length_cons, Function.iterate_succ_apply, ih]

private lemma trace_entry (m e D j : ℕ) (h : j < (digitTrace m e D).length) :
    (digitTrace m e D)[j] =
      (fun x : ℤ => -(x / (2 : ℤ) ^ (m+1)))^[j] ((-1 : ℤ) ^ m * 2 ^ e * D) := by
  have hj : j ≤ m := by simpa [digitTrace] using h
  unfold digitTrace at h ⊢
  rw [List.getElem_scanl, fold_iterate (fun x : ℤ => -(x / (2 : ℤ) ^ (m+1))),
    List.length_take, List.length_range, min_eq_left hj]

/-- One scan gives all `m+1` digit values. The remainder of entry
`m-k` computes exactly the decoder for size `k`. -/
theorem digit_scan (m e D : ℕ) :
    (digitTrace m e D).length = m+1 ∧
    ∀ k ≤ m, ∀ h : m-k < (digitTrace m e D).length,
      ((digitTrace m e D)[m-k] % (2 : ℤ) ^ (m+1)).toNat = sizeDigit m e D k := by
  refine ⟨by simp [digitTrace],?_⟩
  intro k _ h
  rw [trace_entry m e D (m-k) h]
  rfl

private lemma iter_abs (z B : ℤ) (j : ℕ) :
    ((fun x : ℤ => -(x / B))^[j] z).natAbs ≤ z.natAbs := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Int.natAbs_neg]
    exact (Int.natAbs_ediv_le_natAbs _ _).trans ih

/-- For a query built from an `m`-vertex graph, the signed shift and
every intermediate quotient have magnitude at most `2^(m(m+1))`. -/
theorem digit_magnitude {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ z ∈ digitTrace (Fintype.card V) G.edgeFinset.card (pathCount (route G)),
      z.natAbs ≤ 2 ^ (Fintype.card V * (Fintype.card V + 1)) := by
  intro z hz
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
  rw [trace_entry _ _ _ j hj]
  refine le_trans (iter_abs _ _ _) ?_
  let m := Fintype.card V
  let F := fun p : (Item G → Bool) × (V → Bool) => pathClusters (route G) p.1 p.2
  have hc := Nat.card_le_card_of_surjective (Set.rangeFactorization F)
    (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩)
  rw [Nat.card_eq_fintype_card (α := (Item G → Bool) × (V → Bool)),
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    mul_comm, ← pow_add] at hc
  have he : G.edgeFinset.card + (m + Fintype.card (Item G)) = m * (m+1) := by
    have hh : Fintype.card (Item G) + G.edgeFinset.card = m ^ 2 := item_card_eq G
    rw [mul_add, mul_one, ← pow_two, ← hh]
    omega
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
    Int.natAbs_natCast]
  calc
    _ ≤ 2 ^ G.edgeFinset.card * 2 ^ (m + Fintype.card (Item G)) :=
      Nat.mul_le_mul_left _ hc
    _ = _ := by rw [← pow_add, he]

end TreeChildCount
