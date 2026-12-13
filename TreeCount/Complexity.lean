module
public import TreeCount.Verifier
public import TreeCount.Evaluation
@[expose] public section
namespace TreeChildCount.Machine
open Structural Relation
variable {V R : Type} [LinearOrder R] [Fintype V] [Fintype R]

/-- A predicate of the arc relation, port arrays and guessed string. -/
abbrev Query (V R : Type) := (V → V → Prop) → (R → V) → (R → Bool → V) → (R → Bool) → Prop

/-- Least collection closed under charged table operations. A scan pays for
every entry and a reachability query pays for the entire Warshall schedule. -/
def TableCost (cost : ℕ) (q : Query V R) : Prop :=
  let Q := Query V R
  ∀ P : ℕ → Q → Prop,
    (∀ (x y : V), P 1 (fun _ _ _ _ => x ≠ y)) →
    (∀ (i j : R), P 1 (fun _ _ _ _ => i ≠ j)) →
    (∀ (i j : R), P 1 (fun _ _ _ _ => i < j)) →
    (∀ (b : Bool), P 1 (fun _ _ _ _ => b = true)) →
    (∀ x y, P 1 (fun E _ _ _ => E x y)) →
    (∀ x y, P 1 (fun E r _ _ => ordinary E r x y)) →
    (∀ i b x y, P 5 (fun _ r p _ => x = p i b ∧ y = r i)) →
    (∀ i (w : Bool → ℕ) (f : Bool → Q), (∀ b, P (w b) (f b)) → P (w true + w false + 2) (fun E r p s => f (s i) E r p s)) →
    (∀ w a, P w a → P (w+1) (fun E r p s => ¬ a E r p s)) →
    (∀ w z a b, P w a → P z b → P (w+z+1) (fun E r p s => a E r p s ∧ b E r p s)) →
    (∀ w z a b, P w a → P z b → P (w+z+1) (fun E r p s => a E r p s ∨ b E r p s)) →
    (∀ w z a b, P w a → P z b → P (w+z+1) (fun E r p s => a E r p s → b E r p s)) →
    (∀ (w : V → ℕ) (f : V → Q), (∀ i, P (w i) (f i)) →
      P ((∑ i, w i) + 2 * Fintype.card V + 1)
        (fun E r p s => ∀ i, f i E r p s)) →
    (∀ (w : V → ℕ) (f : V → Q), (∀ i, P (w i) (f i)) →
      P ((∑ i, w i) + 2 * Fintype.card V + 1)
        (fun E r p s => ∃ i, f i E r p s)) →
    (∀ (w : R → ℕ) (f : R → Q), (∀ i, P (w i) (f i)) →
      P ((∑ i, w i) + 2 * Fintype.card R + 1)
        (fun E r p s => ∀ i, f i E r p s)) →
    (∀ (w : R → ℕ) (f : R → Q), (∀ i, P (w i) (f i)) →
      P ((∑ i, w i) + 2 * Fintype.card R + 1)
        (fun E r p s => ∃ i, f i E r p s)) →
    (∀ (w : (Option R) → ℕ) (f : (Option R) → Q), (∀ i, P (w i) (f i)) →
      P ((∑ i, w i) + 2 * Fintype.card (Option R) + 1)
        (fun E r p s => ∀ i, f i E r p s)) →
    (∀ (w : V → V → ℕ) (f : V → V → Q) x y, (∀ i j, P (w i j) (f i j)) →
      P ((∑ i, ∑ j, w i j) + 6 * Fintype.card V ^ 3 + 3 * Fintype.card V ^ 2 + 1)
        (fun E r p s => ReflTransGen (fun i j => f i j E r p s) x y)) →
    (∀ (w : R → R → ℕ) (f : R → R → Q) x y, (∀ i j, P (w i j) (f i j)) →
      P ((∑ i, ∑ j, w i j) + 6 * Fintype.card R ^ 3 + 3 * Fintype.card R ^ 2 + 1)
        (fun E r p s => ReflTransGen (fun i j => f i j E r p s) x y)) →
    (∀ z a (w : Bool → ℕ) (f : Bool → Q), P z a → (∀ b, P (w b) (f b)) →
      P (z + w true + w false + 1) (fun E r p s => f (by classical exact decide (a E r p s)) E r p s)) →
    P cost q

theorem plan_cost {d} (q : Plan V R d) :
    TableCost (work q) (fun E r p s => run E r p s q) := by
  intro P hdifferent hdistinctBits hless htruth harc hregular hport hread hneg hboth heither himp hallV hanyV hallR hanyR hallO hwalkV hwalkR hbranch
  induction q with
  | different x y => exact hdifferent x y
  | distinctBits i j => exact hdistinctBits i j
  | less i j => exact hless i j
  | truth b => exact htruth b
  | arc x y => exact harc x y
  | regular x y => exact hregular x y
  | port i b x y => exact hport i b x y
  | read i f ih => exact hread i _ _ ih
  | neg a ih => exact hneg _ _ ih
  | both a b ha hb => exact hboth _ _ _ _ ha hb
  | either a b ha hb => exact heither _ _ _ _ ha hb
  | imp a b ha hb => exact himp _ _ _ _ ha hb
  | allV f ih => exact hallV _ _ ih
  | anyV f ih => exact hanyV _ _ ih
  | allR f ih => exact hallR _ _ ih
  | anyR f ih => exact hanyR _ _ ih
  | allO f ih => exact hallO _ _ ih
  | walkV f x y ih => exact hwalkV _ _ x y ih
  | walkR f x y ih => exact hwalkR _ _ x y ih
  | branch t f ht hf => exact hbranch _ _ _ _ ht hf

/-- One polynomially bounded verification predicate works for every binary
tree-child network on these tables. Each accepting string represents one tree. -/
theorem table_membership (V R : Type) [LinearOrder R] [Fintype V] [Fintype R] :
    ∃ (q : Query V R) (cost : ℕ), TableCost cost q ∧
      cost ≤ (Fintype.card V + Fintype.card R + 8) ^ 97 ∧
      ∀ E r p root, BinaryTC E r p root →
        count E r p = Nat.card {t : R → Bool // q E r p t} := by
  exact ⟨_,_,plan_cost (verifier V R),work_bound (verifier V R),
    fun E r p root h => (membership E r p root h).1⟩

end TreeChildCount.Machine
