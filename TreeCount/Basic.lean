module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
@[expose] public section

open Finset

namespace TreeChildCount

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

/-- Vertex components receiving at least one marker under `η`. -/
def occupied (opt : ι → Bool → Option V) (η : ι → Bool) : Finset V :=
  {v | ∃ j, opt j (η j) = some v}

/-- Number of choices of reticulation `j` whose destination avoids `I`. -/
def avoid (opt : ι → Bool → Option V) (I : Finset V) (j : ι) : ℕ :=
  #{b : Bool | ∀ v ∈ I, opt j b ≠ some v}

/-- Number of choices of reticulation `j` whose destination lies in `I`. -/
def mult (opt : ι → Bool → Option V) (I : Finset V) (j : ι) : ℕ :=
  #{b : Bool | ∃ v ∈ I, opt j b = some v}

/-- Number of (reticulation, choice) pairs sending a marker to `v`
(graph degree plus padding in the construction). -/
def deg (opt : ι → Bool → Option V) (v : V) : ℕ :=
  ∑ j, #{b : Bool | opt j b = some v}

/-- `I` is independent: no reticulation has both destinations in `I`. -/
def Indep (opt : ι → Bool → Option V) (I : Finset V) : Prop :=
  ∀ j, mult opt I j ≤ 1

instance (opt : ι → Bool → Option V) : DecidablePred (Indep opt) := fun I => by
  unfold Indep; infer_instance
end TreeChildCount
