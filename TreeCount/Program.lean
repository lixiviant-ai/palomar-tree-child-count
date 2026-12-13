module
public import TreeCount.Fibre

@[expose] public section
namespace TreeChildCount.Machine
open Relation Structural

/-- Bounded scans and reachability gates. The index is the nesting depth.
Vertex and reticulation names index tables. No callback reads the instance. -/
inductive Plan (V R : Type) : ℕ → Type where
  | different (x y : V) : Plan V R 0
  | distinctBits (i j : R) : Plan V R 0
  | less (i j : R) : Plan V R 0
  | truth (b : Bool) : Plan V R 0
  | arc (x y : V) : Plan V R 0
  | regular (x y : V) : Plan V R 0
  | port (i : R) (b : Bool) (x y : V) : Plan V R 0
  | read {n} (i : R) (f : Bool → Plan V R n) : Plan V R (n+1)
  | neg {n} (a : Plan V R n) : Plan V R (n+1)
  | both {m n} (a : Plan V R m) (b : Plan V R n) : Plan V R (max m n + 1)
  | either {m n} (a : Plan V R m) (b : Plan V R n) : Plan V R (max m n + 1)
  | imp {m n} (a : Plan V R m) (b : Plan V R n) : Plan V R (max m n + 1)
  | allV {n} (f : V → Plan V R n) : Plan V R (n+1)
  | anyV {n} (f : V → Plan V R n) : Plan V R (n+1)
  | allR {n} (f : R → Plan V R n) : Plan V R (n+1)
  | anyR {n} (f : R → Plan V R n) : Plan V R (n+1)
  | allO {n} (f : Option R → Plan V R n) : Plan V R (n+1)
  | walkV {n} (f : V → V → Plan V R n) (x y : V) : Plan V R (n+1)
  | walkR {n} (f : R → R → Plan V R n) (i j : R) : Plan V R (n+1)
  | branch {m n} (test : Plan V R m) (f : Bool → Plan V R n) : Plan V R (max m n + 1)

variable {V R : Type} [LinearOrder R]
variable (E : V → V → Prop) (r : R → V) (p : R → Bool → V) (σ : R → Bool)

open Plan in
/-- Semantics on adjacency, ordinary-arc and ordered parent tables, with one guessed bit per
reticulation. A port query compares the supplied endpoints to the two table entries. -/
def run : {n : ℕ} → Plan V R n → Prop
  | _, different x y => x ≠ y
  | _, distinctBits i j => i ≠ j
  | _, less i j => i < j
  | _, truth b => b = true
  | _, arc x y => E x y
  | _, regular x y => ordinary E r x y
  | _, port i b x y => x = p i b ∧ y = r i
  | _, Plan.read i f => run (f (σ i))
  | _, neg a => ¬ run a
  | _, both a b => run a ∧ run b
  | _, either a b => run a ∨ run b
  | _, imp a b => run a → run b
  | _, allV f => ∀ x, run (f x)
  | _, anyV f => ∃ x, run (f x)
  | _, allR f => ∀ i, run (f i)
  | _, anyR f => ∃ i, run (f i)
  | _, allO f => ∀ i, run (f i)
  | _, walkV f x y => ReflTransGen (fun i j => run (f i j)) x y
  | _, walkR f x y => ReflTransGen (fun i j => run (f i j)) x y
  | _, branch t f => by classical exact run (f (decide (run t)))

end TreeChildCount.Machine
