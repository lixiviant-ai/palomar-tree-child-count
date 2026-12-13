module
public import TreeCount.ProgramCost
public import TreeCount.Warshall
@[expose] public section
namespace TreeChildCount.Machine
open Plan

variable {V R : Type} [LinearOrder R] [DecidableEq V]
variable (L : List V) (K : List R) (A O : V → V → Bool) (r : R → V) (p : R → Bool → V)
    (s : R → Bool)

/-- Boolean interpreter. The two arc arrays store the original and ordinary arcs. -/
def evaluate : {d : ℕ} → Plan V R d → Bool
  | _, different x y => decide (x ≠ y)
  | _, distinctBits i j => decide (i ≠ j)
  | _, less i j => decide (i < j)
  | _, truth b => b
  | _, arc x y => A x y
  | _, regular x y => O x y
  | _, port i b x y => decide (x = p i b ∧ y = r i)
  | _, Plan.read i f => evaluate (f (s i))
  | _, neg a => !(evaluate a)
  | _, both a b => evaluate a && evaluate b
  | _, either a b => evaluate a || evaluate b
  | _, imp a b => !(evaluate a) || evaluate b
  | _, allV f => L.all fun x => evaluate (f x)
  | _, anyV f => L.any fun x => evaluate (f x)
  | _, allR f => K.all fun i => evaluate (f i)
  | _, anyR f => K.any fun i => evaluate (f i)
  | _, allO f => (none :: K.map some).all fun i => evaluate (f i)
  | _, walkV f x y => warshall (fun i j => evaluate (f i j) = true) L x y
  | _, walkR f x y => warshall (fun i j => evaluate (f i j) = true) K x y
  | _, branch t f => evaluate (f (evaluate t))

/-- The table evaluator computes the semantics, including every reachability gate. -/
theorem evaluate_spec (E : V → V → Prop) (hl : ∀ x, x ∈ L) (hk : ∀ i, i ∈ K)
    (ha : ∀ x y, A x y = true ↔ E x y) (ho : ∀ x y, O x y = true ↔ Structural.ordinary E r x y)
    {d} (q : Plan V R d) :
    evaluate L K A O r p s q = true ↔ run E r p s q := by
  classical
  induction q with
  | walkV f x y ih =>
    rw [evaluate,warshall_iff _ L hl,run]
    simp_rw [ih]
  | walkR f x y ih =>
    rw [evaluate,warshall_iff _ K hk,run]
    simp_rw [ih]
  | read i f ih =>
    rw [evaluate,run]
    exact ih (s i)
  | allO f ih =>
    have he : ∀ i, i ∈ (none :: K.map some) := by
      rintro (_|i) <;> simp [hk]
    simp only [evaluate,run,List.all_eq_true,he,forall_true_left,ih]
  | branch t f ht hf =>
    rw [evaluate,run]
    apply (hf _).trans
    have eq : evaluate L K A O r p s t = decide (run E r p s t) := by
      exact Bool.eq_iff_iff.mpr (ht.trans decide_eq_true_iff.symm)
    rw [eq]
  | _ => simp_all [evaluate,run,Bool.eq_false_iff,imp_iff_not_or]

end TreeChildCount.Machine
