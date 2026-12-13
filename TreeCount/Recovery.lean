module
public import TreeCount.Algebra
public import TreeCount.Graph
public import TreeCount.Count

@[expose] public section
open Finset
namespace TreeChildCount

/-- Unscale a single oracle answer with m vertices and c items, taking the least residue. -/
def decode (m c D : ℕ) : ℕ :=
  (((- (2 : ZMod (2 ^ (m+1) + 1)) ^ m) ^ (m+c)) * D).val

/-- All independent subsets, including the empty set. -/
noncomputable def independentCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact #{I : Finset V | G.IsIndepSet (I : Set V)}

/-- One observation of the padded cluster family recovers the exact independent set count. -/
theorem one_query {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    decode (Fintype.card V) (Fintype.card (Item G)) (displayed (route G)) =
      independentCount G := by
  classical
  let m := Fintype.card V
  let M := 2 ^ (m + 1) + 1
  have hinv : (-(2 : ZMod M) ^ m) * 2 = 1 := by
    rw [neg_mul, ← pow_succ, neg_eq_iff_eq_neg, ← add_eq_zero_iff_eq_neg]
    have hm := ZMod.natCast_self M
    unfold M at *
    push_cast at hm
    exact hm
  have hi : (univ.filter (Indep (route G))).card = independentCount G := by
    unfold independentCount
    congr 1
    ext I
    simp only [mem_filter, mem_univ, true_and, route_indep]
  have hsmall : independentCount G < M := by
    rw [← hi]
    have hb := card_le_univ (univ.filter (Indep (route G)))
    rw [Fintype.card_finset] at hb
    exact lt_of_le_of_lt hb (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_succ m)) (Nat.lt_succ_self _))
  unfold decode
  rw [displayed_eq _ (route_distinct G), Nat.cast_sum]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [modular_count _ (route_deg G), hi, ← mul_assoc, ← mul_pow, hinv, one_pow, one_mul,
    ZMod.val_natCast, Nat.mod_eq_of_lt hsmall]

end TreeChildCount
