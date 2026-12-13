module

public import TreeCount.Basic

@[expose] public section

namespace TreeChildCount

variable {R : Type*}

/-- The constant coordinate has value false. Other coordinates read the assignment. -/
def bitAt (σ : R → Bool) (i : Option R) := i.elim false σ

/-- Every ordered pair of coordinates satisfies its prescribed binary relation. -/
def meets (B : Option R → Bool → Option R → Bool → Prop) (σ : R → Bool) : Prop :=
  ∀ i j, B i (bitAt σ i) j (bitAt σ j)

end TreeChildCount
