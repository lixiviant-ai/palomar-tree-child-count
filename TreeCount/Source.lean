module

public import TreeCount.Digits
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

open Finset
namespace TreeChildCount

/-- A topologically numbered Boolean circuit with distinguished output.
Each wire stores an input flag, two predecessor indices and a binary truth table.
An input ignores the indices and table. Every other wire reads earlier wires. -/
abbrev Circuit (n : ℕ) :=
  {p : (Fin n → Bool × Fin n × Fin n × (Bool → Bool → Bool)) × Fin n //
    ∀ i, (p.1 i).1 ≠ true → (p.1 i).2.1 < i ∧ (p.1 i).2.2.1 < i}

variable {n : ℕ}

/-- The input flag of a wire. -/
abbrev Circuit.input (C : Circuit n) (i : Fin n) := (C.val.1 i).1

/-- First predecessor of a gate. -/
abbrev Circuit.left (C : Circuit n) (i : Fin n) := (C.val.1 i).2.1

/-- Second predecessor of a gate. -/
abbrev Circuit.right (C : Circuit n) (i : Fin n) := (C.val.1 i).2.2.1

/-- Binary truth table of a gate. -/
abbrev Circuit.gate (C : Circuit n) (i : Fin n) := (C.val.1 i).2.2.2

/-- Distinguished output wire. -/
abbrev Circuit.output (C : Circuit n) := C.val.2

/-- An assignment to the input wires only. -/
abbrev InputBits (C : Circuit n) := {i // C.input i = true} → Bool

/-- An accepting evaluation extends the given input, obeys every gate
equation and has true output. -/
def evaluates (C : Circuit n) (x : InputBits C) (y : Fin n → Bool) : Prop :=
  y C.output = true ∧ ∀ i, if h : C.input i = true then y i = x ⟨i,h⟩
    else y i = C.gate i (y (C.left i)) (y (C.right i))

/-- The number of input strings admitting an accepting evaluation.
The count ranges over input bits, including those on unused input wires. -/
noncomputable def acceptingCount (C : Circuit n) : ℕ := by
  classical
  exact #{x : InputBits C | ∃ y, evaluates C x y}

/-- A wire index, its proposed value and two proposed predecessor values. -/
abbrev SourceVertex (n : ℕ) := Fin n × Bool × Bool × Bool

/-- Lexicographic order on the vertices of the source graph. -/
abbrev sourceOrder (n : ℕ) : LinearOrder (SourceVertex n) :=
  LinearOrder.lift' (fun p => toLex (p.1, toLex (p.2.1, toLex p.2.2)))
    (fun _ _ h => h)

/-- The first record is locally valid and agrees with the second wherever
it reads that wire. An input record has two canonical false padding bits. -/
def obeys (C : Circuit n) (a b : SourceVertex n) : Prop :=
  (a.1 = C.output → a.2.1 = true) ∧
  if C.input a.1 = true then a.2.2 = (false, false)
  else a.2.1 = C.gate a.1 a.2.2.1 a.2.2.2 ∧
    (C.left a.1 = b.1 → a.2.2.1 = b.2.1) ∧
    (C.right a.1 = b.1 → a.2.2.2 = b.2.1)

/-- Distinct records conflict if they describe the same wire, violate a
local rule or disagree on a predecessor. -/
def conflict (C : Circuit n) : SimpleGraph (SourceVertex n) :=
  SimpleGraph.fromRel fun a b => a.1 = b.1 ∨ ¬ obeys C a b

/-- Conflict is decidable by inspecting the two records and their gates. -/
instance conflictDecidable (C : Circuit n) : DecidableRel (conflict C).Adj := by
  intro a b
  change Decidable (a ≠ b ∧ ((a.1 = b.1 ∨ ¬ obeys C a b) ∨ (b.1 = a.1 ∨ ¬ obeys C b a)))
  unfold obeys
  infer_instance

end TreeChildCount
