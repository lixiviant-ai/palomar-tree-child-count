module
public import TreeCount.Program

@[expose] public section
namespace TreeChildCount.Machine

variable {V R : Type} [Fintype V] [Fintype R]

/-- Work in table accesses, name comparisons and Boolean operations. Both
branches are charged even when only one is used. A scan charges two operations
per entry and an initial value. A walk charges all ordered pairs for building
the edge predicate, three initialization operations per entry, six operations
per Warshall update and one result lookup. -/
def work : {d : ℕ} → Plan V R d → ℕ
  | _, Plan.different _ _ => 1
  | _, Plan.distinctBits _ _ => 1
  | _, Plan.less _ _ => 1
  | _, Plan.truth _ => 1
  | _, Plan.arc _ _ => 1
  | _, Plan.regular _ _ => 1
  | _, Plan.port _ _ _ _ => 5
  | _, Plan.read _ f => work (f true) + work (f false) + 2
  | _, Plan.neg a => work a + 1
  | _, Plan.both a b => work a + work b + 1
  | _, Plan.either a b => work a + work b + 1
  | _, Plan.imp a b => work a + work b + 1
  | _, Plan.allV f => (∑ x, work (f x)) + 2 * Fintype.card V + 1
  | _, Plan.anyV f => (∑ x, work (f x)) + 2 * Fintype.card V + 1
  | _, Plan.allR f => (∑ i, work (f i)) + 2 * Fintype.card R + 1
  | _, Plan.anyR f => (∑ i, work (f i)) + 2 * Fintype.card R + 1
  | _, Plan.allO f => (∑ i, work (f i)) + 2 * Fintype.card (Option R) + 1
  | _, Plan.walkV f _ _ => (∑ i, ∑ j, work (f i j)) +
      6 * Fintype.card V ^ 3 + 3 * Fintype.card V ^ 2 + 1
  | _, Plan.walkR f _ _ => (∑ i, ∑ j, work (f i j)) +
      6 * Fintype.card R ^ 3 + 3 * Fintype.card R ^ 2 + 1
  | _, Plan.branch t f => work t + work (f true) + work (f false) + 1

private def budget (B d : ℕ) := B ^ (3 * d + 1)

private theorem base_le {B : ℕ} (h : 8 ≤ B) (d : ℕ) : B ≤ budget B d := by
  unfold budget
  exact le_trans (pow_one B).symm.le (Nat.pow_le_pow_right (by omega) (by omega))

private theorem step_bound {B d : ℕ} (h : 8 ≤ B) :
    B ^ 2 * budget B d + 6 * B ^ 3 + 3 * B ^ 2 + 1 ≤ budget B (d+1) := by
  have hl := base_le h d
  have h₁ : 8 * B ^ 2 ≤ B ^ 3 := by
    rw [show B ^ 3 = B * B ^ 2 by ring]
    exact Nat.mul_le_mul_right _ h
  have h₂ : B ^ 3 ≤ B ^ 2 * budget B d := by
    rw [show B ^ 3 = B ^ 2 * B by ring]
    exact Nat.mul_le_mul_left _ hl
  have h₃ : 8 * (B ^ 2 * budget B d) ≤ budget B (d+1) := by
    calc
      _ ≤ B * (B ^ 2 * budget B d) := Nat.mul_le_mul_right _ h
      _ = budget B (d+1) := by
        unfold budget
        rw [show 3 * (d+1) + 1 = 3 + (3 * d + 1) by omega,pow_add]
        ring
  have h₄ := Nat.pow_le_pow_right (show 0 < B by omega) (show 1 ≤ 2 by omega)
  rw [pow_one] at h₄
  omega

private theorem small_bound {B : ℕ} (h : 8 ≤ B) (d : ℕ) :
    3 * budget B d + 2 ≤ budget B (d+1) := by
  have h₁ : B ≤ B ^ 2 := by simpa using Nat.pow_le_pow_right (show 0 < B by omega) (show 1 ≤ 2 by omega)
  have h₂ := Nat.mul_le_mul_right (budget B d) (show 3 ≤ B ^ 2 by omega)
  have h₃ := step_bound (d := d) h
  omega

private theorem pair_bound {B m n a b : ℕ} (h : 8 ≤ B)
    (ha : a ≤ budget B m) (hb : b ≤ budget B n) :
    a + b + 1 ≤ budget B (max m n + 1) := by
  have hc := small_bound h (max m n)
  rcases le_total m n with hmn|hnm
  · rw [max_eq_right hmn] at hc ⊢
    have hu : budget B m ≤ budget B n := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · rw [max_eq_left hnm] at hc ⊢
    have hu : budget B n ≤ budget B m := Nat.pow_le_pow_right (by omega) (by omega)
    omega

private theorem sum_bound {A : Type} [Fintype A] (f : A → ℕ) {u : ℕ}
    (h : ∀ i, f i ≤ u) : (∑ i, f i) ≤ Fintype.card A * u := by
  simpa using (Finset.sum_le_sum (s := Finset.univ) (f := f) (g := fun _ => u)
    (fun i _ => h i))

private theorem scan_bound {A : Type} [Fintype A] {B d : ℕ}
    (h : 8 ≤ B) (hn : Fintype.card A ≤ B) (f : A → ℕ) (hf : ∀ i, f i ≤ budget B d) :
    (∑ i, f i) + 2 * Fintype.card A + 1 ≤ budget B (d+1) := by
  have h₁ : B ≤ B ^ 2 := by simpa using Nat.pow_le_pow_right (show 0 < B by omega) (show 1 ≤ 2 by omega)
  have h₂ := (sum_bound f hf).trans (Nat.mul_le_mul_right _ (hn.trans h₁))
  have h₃ := step_bound (d := d) h
  omega

private theorem matrix_bound {A : Type} [Fintype A] {B d : ℕ}
    (h : 8 ≤ B) (hn : Fintype.card A ≤ B) (f : A → A → ℕ)
    (hf : ∀ i j, f i j ≤ budget B d) :
    (∑ i, ∑ j, f i j) + 6 * Fintype.card A ^ 3 + 3 * Fintype.card A ^ 2 + 1 ≤
      budget B (d+1) := by
  have h₁ := sum_bound _ (fun i => sum_bound (f i) (hf i))
  rw [← Nat.mul_assoc,← pow_two] at h₁
  have h₂ := Nat.pow_le_pow_left hn 2
  have h₃ := Nat.pow_le_pow_left hn 3
  have h₄ := h₁.trans (Nat.mul_le_mul_right _ h₂)
  have h₅ := step_bound (d := d) h
  omega

/-- Work for any plan of fixed depth is polynomial in the total number of
vertex and reticulation names, with exponent three times the depth plus one. -/
theorem work_bound {d : ℕ} (q : Plan V R d) :
    work q ≤ (Fintype.card V + Fintype.card R + 8) ^ (3*d + 1) := by
  let B := Fintype.card V + Fintype.card R + 8
  have h : 8 ≤ B := by unfold B; omega
  have hv : Fintype.card V ≤ B := by unfold B; omega
  have hr : Fintype.card R ≤ B := by unfold B; omega
  have ho : Fintype.card (Option R) ≤ B := by rw [Fintype.card_option]; unfold B; omega
  change work q ≤ budget B d
  induction q with
  | different | distinctBits | less | truth | arc | regular | port =>
    simp only [work,budget,Nat.mul_zero,Nat.zero_add,pow_one]
    omega
  | @read n _ f ih =>
    rw [work]
    have ha := ih true
    have hb := ih false
    have hc := small_bound h n
    omega
  | @neg n _ ih =>
    rw [work]
    have hc := small_bound h n
    omega
  | both _ _ ha hb | either _ _ ha hb | imp _ _ ha hb =>
    rw [work]
    exact pair_bound h ha hb
  | allV f ih | anyV f ih =>
    rw [work]
    exact scan_bound h hv (fun i => work (f i)) ih
  | allR f ih | anyR f ih =>
    rw [work]
    exact scan_bound h hr (fun i => work (f i)) ih
  | allO f ih =>
    rw [work]
    exact scan_bound h ho (fun i => work (f i)) ih
  | walkV f _ _ ih =>
    rw [work]
    exact matrix_bound h hv (fun i j => work (f i j)) ih
  | walkR f _ _ ih =>
    rw [work]
    exact matrix_bound h hr (fun i j => work (f i j)) ih
  | @branch m n _ _ ht ih =>
    rw [work]
    have ha := ih true
    have hb := ih false
    have hc := small_bound h (max m n)
    have hd : budget B m ≤ budget B (max m n) := Nat.pow_le_pow_right (by omega) (by omega)
    have he : budget B n ≤ budget B (max m n) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

end TreeChildCount.Machine
