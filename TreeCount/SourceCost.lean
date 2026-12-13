module

public import TreeCount.SourceProof
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace TreeChildCount

/-- Eight three-bit choices at each wire, listed without testing validity. -/
def sourceRecords (n : ℕ) : List (SourceVertex n) :=
  let bits := [false,true]
  List.finRange n ×ˢ (bits ×ˢ (bits ×ˢ bits))

variable {n : ℕ}

/-- Check a single record against one other record from the circuit output
index and the first record's wire row alone. -/
def testRow (out : Fin n) (a b : SourceVertex n)
    (row : Bool × Fin n × Fin n × (Bool → Bool → Bool)) : Bool :=
  decide ((a.1 = out → a.2.1 = true) ∧
    if row.1 = true then a.2.2 = (false,false)
    else a.2.1 = row.2.2.2 a.2.2.1 a.2.2.2 ∧
      (row.2.1 = b.1 → a.2.2.1 = b.2.1) ∧
      (row.2.2.1 = b.1 → a.2.2.2 = b.2.1))

/-- Each cell uses two wire-row lookups. The output index is common to the table. -/
def sourceCell (C : Circuit n) (a b : SourceVertex n) : Bool :=
  let u := C.val.1 a.1
  let v := C.val.1 b.1
  decide (a ≠ b) && (decide (a.1 = b.1) || !(testRow C.output a b u) || !(testRow C.output b a v))

/-- Complete Boolean adjacency table in record-pair order. -/
def sourceTable (C : Circuit n) : List ((SourceVertex n × SourceVertex n) × Bool) :=
  (sourceRecords n ×ˢ sourceRecords n).map fun p => (p,sourceCell C p.1 p.2)

/-- Lexicographic sorting key for wire records. -/
def sourceKey (a : SourceVertex n) : Fin n ×ₗ Bool ×ₗ Bool ×ₗ Bool :=
  toLex (a.1, toLex (a.2.1, toLex a.2.2))

/-- Scan the strict upper triangle of the adjacency table for the edge count. -/
def sourceEdges (C : Circuit n) : ℕ :=
  ((sourceTable C).filter fun entry => entry.2 && decide (sourceKey entry.1.1 < sourceKey entry.1.2)).length

private lemma all_records (a : SourceVertex n) : a ∈ sourceRecords n := by
  rcases a with ⟨i,a,b,c⟩
  cases a <;> cases b <;> cases c <;> simp [sourceRecords]

private lemma records_once (n : ℕ) : (sourceRecords n).Nodup := by
  have hb : [false,true].Nodup := by decide
  exact (List.nodup_finRange n).product (hb.product (hb.product hb))

private lemma cell_iff (C : Circuit n) (a b : SourceVertex n) :
    sourceCell C a b = true ↔ (conflict C).Adj a b := by
  simp only [sourceCell, testRow, conflict, SimpleGraph.fromRel_adj, obeys, Circuit.input,
    Circuit.left, Circuit.right, Circuit.gate, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  tauto

/-- Exactly `(8n)²` two-row tests construct the adjacency table. Its
entries are indexed without repetition and agree with the conflict graph. -/
theorem source_table (C : Circuit n) :
    (sourceTable C).length = (n*8)^2 ∧
    ((sourceTable C).map Prod.fst).Nodup ∧
    (∀ a b, ((a,b),true) ∈ sourceTable C ↔ (conflict C).Adj a b) := by
  refine ⟨?_,?_,?_⟩
  · simp only [sourceTable, List.length_map, sourceRecords, List.length_product,
      List.length_finRange, List.length_cons, List.length_nil, pow_two]
  · simpa [sourceTable, Function.comp_def] using (records_once n).product (records_once n)
  · intro a b
    simp only [sourceTable, List.mem_map]
    constructor
    · rintro ⟨⟨x,y⟩,_,h⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (congrArg Prod.fst h)
      exact (cell_iff C x y).mp (congrArg Prod.snd h)
    · intro h
      exact ⟨(a,b),List.mem_product.mpr ⟨all_records _,all_records _⟩,
        Prod.ext rfl ((cell_iff C a b).mpr h)⟩

/-- Counting true entries above the diagonal computes the edge count
needed to decode the single oracle answer. -/
theorem source_edges (C : Circuit n) :
    sourceEdges C = (conflict C).edgeFinset.card := by
  let _ : DecidableEq (SourceVertex n) := inferInstance
  let l := (sourceTable C).filter fun e => e.2 && decide (sourceKey e.1.1 < sourceKey e.1.2)
  have hn : l.Nodup := ((source_table C).2.1.of_map _).filter _
  have hm (a b : SourceVertex n) (z : Bool) :
      ((a,b),z) ∈ l.toFinset ↔ (conflict C).Adj a b ∧ sourceKey a < sourceKey b ∧ z = true := by
    cases z <;> simp [l, (source_table C).2.2]
  change l.length = _
  rw [← List.toFinset_card_of_nodup hn]
  refine Finset.card_bij (fun t _ => s(t.1.1,t.1.2)) ?_ ?_ ?_
  · rintro ⟨⟨x,y⟩,b⟩ ht
    exact SimpleGraph.mem_edgeFinset.mpr ((hm x y b).mp ht).1
  · rintro ⟨⟨x,y⟩,b⟩ ht ⟨⟨u,v⟩,c⟩ hu he
    obtain ⟨_,hx,rfl⟩ := (hm x y b).mp ht
    obtain ⟨_,hy,rfl⟩ := (hm u v c).mp hu
    rcases Sym2.eq_iff.mp he with ⟨h,g⟩ | ⟨h,g⟩
    · exact Prod.ext (Prod.ext h g) rfl
    · change x = v at h
      change y = u at g
      subst x y
      exact (lt_asymm hx hy).elim
  · intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have h : (conflict C).Adj x y := SimpleGraph.mem_edgeFinset.mp he
      have hne : sourceKey x ≠ sourceKey y := fun e => h.ne e
      rcases lt_or_gt_of_ne hne with ha | ha
      · exact ⟨((x,y),true),(hm _ _ _).mpr ⟨h,ha,rfl⟩,rfl⟩
      · exact ⟨((y,x),true),(hm _ _ _).mpr ⟨h.symm,ha,rfl⟩,Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩)⟩

end TreeChildCount
