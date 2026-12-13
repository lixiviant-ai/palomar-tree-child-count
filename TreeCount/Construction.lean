module
public import TreeCount.BinaryCore
public import TreeCount.BinarySize
public import TreeCount.Warshall

@[expose] public section
namespace TreeChildCount.Build
set_option synthInstance.maxSize 512
open Label
variable {V ι : Type*}

/-- Finite addresses including unused components and all temporary unary nodes. -/
abbrev Slot (V ι : Type*) [Fintype ι] :=
  Label V ι ⊕ (V ⊕ ι) ⊕ (V × Fin (Fintype.card ι + 1)) ⊕ (V ⊕ ι) ⊕ (V ⊕ ι)

variable [Fintype ι]

/-- Decode an address to the common vertex type. -/
def decode : Slot V ι → Extended V ι
  | .inl l => .inl (tip l)
  | .inr (.inl u) => .inl (blockRoot u)
  | .inr (.inr (.inl (v,k))) => .inl (cutNode v k.val)
  | .inr (.inr (.inr (.inl u))) => .inl (forkNode u)
  | .inr (.inr (.inr (.inr r))) => .inr r

/-- Enumerate labels, component roots, spine positions, scaffold nodes
and reticulations, using explicit vertex and item lists. -/
def rows (L : List V) (J : List ι) : List (Slot V ι) :=
  let U := L.map Sum.inl ++ J.map Sum.inr
  let A := U.map Sum.inl ++ U.map Sum.inr
  let P := L.product (List.finRange (Fintype.card ι + 1))
  A.map Sum.inl ++ U.map (fun u => .inr (.inl u)) ++ P.map (fun p => .inr (.inr (.inl p))) ++
    U.map (fun u => .inr (.inr (.inr (.inl u)))) ++ U.map (fun u => .inr (.inr (.inr (.inr u))))

variable [DecidableEq V] [DecidableEq ι] (opt : ι → Bool → Option V)

/-- Determine whether a component exists, checking both inputs of a private item. -/
def active : V ⊕ ι → Bool
  | .inl _ => true
  | .inr j => decide (∃ t, opt j t = none)

/-- Mark all existing rows before unary suppression. -/
def preLive : Slot V ι → Bool
  | .inl (.inl u) => active opt u
  | .inl (.inr _) => true
  | .inr (.inl u) => active opt u
  | .inr (.inr (.inl _)) => true
  | .inr (.inr (.inr (.inl u))) => active opt u
  | .inr (.inr (.inr (.inr _))) => true

/-- Read a parent address from the pair of destinations and the item rank table. -/
def parentAt (I : ι → ℕ) (k : V ⊕ ι) (t : Bool) : Node V ι :=
  match k with
  | .inl v => if t then cutNode v (Fintype.card ι) else blockRoot (.inl v)
  | .inr j => (opt j t).elim (blockRoot (.inr j)) (fun v => cutNode v (I j))

variable [Fintype V]

/-- Backbone table test. Scaffold successors are found by checking possible
successors and intervening positions in the component rank table. -/
def fixedBit (U : V ⊕ ι → ℕ) (x y : Node V ι) : Bool :=
  match x with
  | .inl _ => false
  | .inr (.inl (.inl v)) => decide (y = cutNode v 0)
  | .inr (.inl (.inr j)) => active opt (.inr j) && decide (y = tip (anchor (.inr j)))
  | .inr (.inr (.inl (v,k))) =>
    decide (k < Fintype.card ι ∧ y = cutNode v (k+1) ∨
      k = Fintype.card ι ∧ y = tip (anchor (.inl v)))
  | .inr (.inr (.inr u)) =>
    active opt u && decide (y = blockRoot u ∨
      ∃ w, active opt w = true ∧ U u < U w ∧ y = forkNode w ∧
        ¬ ∃ t, active opt t = true ∧ U u < U t ∧ U t < U w)

/-- Full adjacency bit, using the two rank tables as input. -/
def preArc (I : ι → ℕ) (U : V ⊕ ι → ℕ) (a b : Slot V ι) : Bool :=
  match decode a, decode b with
  | .inl x, .inl y => fixedBit opt U x y
  | .inl x, .inr k => decide (∃ t, x = parentAt opt I k t)
  | .inr k, .inl y => decide (y = tip (.inr k))
  | .inr _, .inr _ => false

/-- Retain existing leaves and reticulations, and detect branches by a pair scan. -/
def mark (L : List (Slot V ι)) (A : Slot V ι → Slot V ι → Bool) (x : Slot V ι) : Bool :=
  preLive opt x && match decode x with
  | .inl (.inl _) => true
  | .inr _ => true
  | _ => L.any fun y => L.any fun z => A x y && A x z && decide (y ≠ z)

/-- Materialize the ordinary adjacency and surviving rows, close the arcs
leaving discarded rows by Warshall, and join each surviving row to the
next surviving rows. The two outputs are the vertex mask and adjacency table. -/
def tables (I : ι → ℕ) (U : V ⊕ ι → ℕ) (L : List (Slot V ι)) :
    (Slot V ι → Bool) × (Slot V ι → Slot V ι → Bool) :=
  let A := preArc opt I U
  let K := mark opt L A
  let P := warshall (fun x y => K x = false ∧ A x y = true) L
  (K, fun x y => K x && K y && L.any fun z => A x z && P z y)

end TreeChildCount.Build
