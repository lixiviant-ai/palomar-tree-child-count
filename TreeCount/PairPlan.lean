module
public import TreeCount.ProgramCost
@[expose] public section
namespace TreeChildCount.Machine
open Plan Structural Relation
variable {V R : Type}

def qSw (R : Type) (x y : V) : Plan V R 3 :=
  either (regular x y) (anyR fun i => Plan.read i fun b => port i b x y)

def qOne (i : Option R) (b : Bool) (x y : V) : Plan V R 1 :=
  either (regular x y) (match i with | none => truth false | some k => port k b x y)

def qBelow {n} (D : V → V → Plan V R n) (x l : V) :=
  both (allV fun y => neg (arc l y)) (walkV D x l)

def qSide (i : Option R) (c : Bool) (u a : V) :=
  allV fun l => imp (qBelow (qOne i c) u l) (qBelow (qSw R) a l)

def qApart (R : Type) (a b : V) :=
  allV fun l => imp (qBelow (qSw R) a l) (neg (qBelow (qSw R) b l))

/-- Table program testing two literals against the switched hierarchy. -/
def qPair (V : Type) (i : Option R) (b : Bool) (j : Option R) (c : Bool) :=
  allV fun x : V => allV fun u => allV fun v =>
    imp (qOne i b x u) (imp (qOne i b x v) (imp (different u v)
      (anyV fun a => anyV fun d =>
        both (qApart R a d) (both (qSide j c u a) (qSide j c v d)))))

variable [LinearOrder R] (E : V → V → Prop) (r : R → V) (p : R → Bool → V) (s : R → Bool)

theorem runOne (i : Option R) (b : Bool) (x y : V) :
    run E r p s (qOne i b x y) ↔ oneArc E r p i b x y := by
  cases i <;> simp [qOne, run, oneArc]

theorem runSw (x y : V) : run E r p s (qSw R x y) ↔ switched E r p s x y := by
  simp only [qSw,run,switched]

theorem runBelow {n} (D : V → V → Plan V R n) (A : V → V → Prop)
    (h : ∀ x y, run E r p s (D x y) ↔ A x y) (x l : V) :
    run E r p s (qBelow D x l) ↔ l ∈ below E A x := by
  have eq : (fun i j => run E r p s (D i j)) = A := by
    funext i j
    exact propext (h i j)
  simp only [qBelow,run,eq,below,Set.mem_ofPred_eq,leaf]

theorem runPair (i : Option R) (b : Bool) (j : Option R) (c : Bool) :
    run E r p s (qPair V i b j c) ↔ testPair E r p (family E r p s) i b j c := by
  simp only [qPair,qSide,qApart,run,runOne,runBelow E r p s _ _ (runSw E r p s),
    runBelow E r p s _ _ (runOne E r p s j c),testPair]
  refine forall_congr' fun x => forall_congr' fun u => forall_congr' fun v =>
    imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨a,d,h,f,g⟩
    exact ⟨_,⟨a,rfl⟩,_,⟨d,rfl⟩,Set.disjoint_left.mpr (fun {_} => h _),
      fun {_} => f _,fun {_} => g _⟩
  · rintro ⟨_,⟨a,rfl⟩,_,⟨d,rfl⟩,h,f,g⟩
    exact ⟨a,d,fun _ hl => Set.disjoint_left.mp h hl,fun _ => @f _,fun _ => @g _⟩

end TreeChildCount.Machine
