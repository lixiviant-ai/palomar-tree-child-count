module
public import TreeCount.PairPlan
@[expose] public section
namespace TreeChildCount.Machine
open Plan Structural Relation
variable {V R : Type}

def qForce (V : Type) (i j : R) :=
  both (distinctBits i j) (Plan.read i fun a => Plan.read j fun b =>
    either (neg (qPair V (some i) (!a) (some j) b)) (neg (qPair V (some j) b (some i) (!a))))

def withFlip {n} (i : R) (j : Option R) (f : Bool → Plan V R n) :=
  branch (walkR (qForce V) i (j.getD i)) fun d =>
    Plan.read (j.getD i) fun b => f (if j.isSome then if d then !b else b else false)

def qMeet (V : Type) (i : R) :=
  allO fun j => allO fun k =>
    withFlip i j fun b => withFlip i k fun c => qPair V j b k c

/-- A single uniform verifier for any vertex and switch domains. -/
def verifier (V R : Type) : Plan V R 32 :=
  allR fun i => imp (Plan.read i fun b => truth b)
    (imp (allR fun j => imp (less j i) (neg (walkR (qForce V) i j))) (neg (qMeet V i)))

variable [LinearOrder R] (E : V → V → Prop) (r : R → V) (p : R → Bool → V) (s : R → Bool)
local notation "B" => testPair E r p (family E r p s)

theorem runWalk (i j : R) :
    run E r p s (walkR (qForce V) i j) ↔ ReflTransGen (forcesFlip B s) i j := by
  have eq : (fun x y => run E r p s (qForce V x y)) = forcesFlip B s := by
    funext x y
    apply propext
    simp only [qForce,run,runPair,forcesFlip]
  rw [run,eq]

theorem runFlip {n} (i : R) (j : Option R) (f : Bool → Plan V R n) :
    run E r p s (withFlip i j f) ↔ run E r p s (f (bitAt (flipClosure B s i) j)) := by
  classical
  cases j with
  | none => simp [withFlip,run,bitAt]
  | some j =>
    by_cases h : ReflTransGen (forcesFlip B s) i j
    · have ht := (runWalk E r p s i j).mpr h
      unfold withFlip
      rw [run]
      simp only [Option.getD_some,ht]
      simp [run,bitAt,flipClosure,h]
    · have ht := mt (runWalk E r p s i j).mp h
      unfold withFlip
      rw [run]
      simp only [Option.getD_some,ht]
      simp [run,bitAt,flipClosure,h]

theorem verifier_spec :
    run E r p s (verifier V R) ↔ canonical B s := by
  unfold verifier
  rw [run]
  refine forall_congr' fun i => ?_
  have eq : (fun x y => run E r p s (qForce V x y)) = forcesFlip B s := by
    funext x y
    apply propext
    simp only [qForce,run,runPair,forcesFlip]
  have hm : run E r p s (qMeet V i) ↔ meets B (flipClosure B s i) := by
    simp only [qMeet,run,runFlip,runPair,meets]
  simp only [run,eq,hm]

/-- Count accepting bit vectors of a fixed-depth program with a polynomial work bound. -/
theorem membership [Fintype V] [Fintype R] (root : V) (h : BinaryTC E r p root) :
    count E r p = Nat.card {t : R → Bool // run E r p t (verifier V R)} ∧
    work (verifier V R) ≤ (Fintype.card V + Fintype.card R + 8) ^ 97 := by
  refine ⟨?_,work_bound (verifier V R)⟩
  simp_rw [verifier_spec]
  exact canonical_switchings E r p root h

end TreeChildCount.Machine
