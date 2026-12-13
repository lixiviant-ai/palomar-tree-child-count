module
public import TreeCount.Paths

@[expose] public section
namespace TreeChildCount

/-- The oracle answer fits in at most m + m² + 1 binary digits. -/
theorem answer_bound {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    pathCount (route G) ≤ 2 ^ (Fintype.card V + Fintype.card V ^ 2) := by
  let F := fun p : (Item G → Bool) × (V → Bool) => pathClusters (route G) p.1 p.2
  have hc := Nat.card_le_card_of_surjective (Set.rangeFactorization F)
    (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩)
  rw [Nat.card_eq_fintype_card (α := (Item G → Bool) × (V → Bool)),
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    mul_comm, ← pow_add] at hc
  exact hc.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.add_le_add_left (item_card_le G) _))

/-- The signed shift of equation (3), reduced to its least nonnegative residue. -/
def shift (m e D : ℕ) : ℕ :=
  (((-1 : ZMod (2 ^ (m+1) + 1)) ^ m * 2 ^ e) * D).val

/-- The shift decoder uses the edge count and a single distinct-tree count. -/
theorem shift_recovery {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    shift (Fintype.card V) G.edgeFinset.card (pathCount (route G)) =
      independentCount G := by
  let m := Fintype.card V
  let e := G.edgeFinset.card
  let c := Fintype.card (Item G)
  let M := 2 ^ (m + 1) + 1
  have hn : (2 : ZMod M) ^ (m+1) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have h := ZMod.natCast_self M
    unfold M at *
    push_cast at h
    exact h
  have hi : (2 : ZMod M) * (-(2 : ZMod M) ^ m) = 1 := by
    rw [mul_neg, ← pow_succ', hn, neg_neg]
  have he : e + (m+c) = (m+1)*m := by
    have hh : c + e = m ^ 2 := item_card_eq G
    rw [add_mul, one_mul, ← pow_two, ← hh]
    omega
  have hu : ((-1 : ZMod M)^m * 2^e) * 2^(m+c) = 1 := by
    rw [mul_assoc, ← pow_add, he, pow_mul, hn, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hd : (-1 : ZMod M)^m * 2^e = (-(2 : ZMod M)^m)^(m+c) := by
    calc
      _ = ((-1 : ZMod M)^m * 2^e) * (2 * (-(2 : ZMod M)^m))^(m+c) := by rw [hi, one_pow, mul_one]
      _ = _ := by rw [mul_pow, ← mul_assoc, hu, one_mul]
  rw [← path_recovery G]
  unfold shift decode
  rw [hd]

end TreeChildCount
