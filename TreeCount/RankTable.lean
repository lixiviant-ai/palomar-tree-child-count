module
public import TreeCount.ReductionCost
public import Mathlib.Data.List.FinRange

@[expose] public section
namespace TreeChildCount.Build

set_option synthInstance.maxSize 2048
variable {α : Type*}

/-- Read the rank of a name by a left-to-right search of the enumeration. -/
def listRank [DecidableEq α] (L : List α) (a : α) : ℕ := L.idxOf a

/-- The full comparison schedule for building one rank table.
A successful lookup can stop as soon as a name is found. -/
def rankSweep (L : List α) : List (α × α) := L ×ˢ L

/-- Every duplicate-free complete listing supplies a bijective numbering by
scanning for names. Building the table takes at most one pair scan. -/
theorem rank_scan [DecidableEq α] (L : List α) (h : L.Nodup) (hc : ∀ a, a ∈ L) :
    (∃ e : α ≃ Fin L.length, ∀ x, listRank L x = (e x).val) ∧
    (rankSweep L).length = L.length^2 := by
  exact ⟨⟨(h.getEquivOfForallMemList _ hc).symm,fun _ => rfl⟩,
    by rw [rankSweep,List.length_product,pow_two]⟩

/-- Write a finite ordering as a list, from rank zero to the last rank. -/
def rankList [Fintype α] (e : α ≃ Fin (Fintype.card α)) : List α :=
  (List.finRange (Fintype.card α)).map e.symm

/-- A scan of the list corresponding to any given finite ordering computes
precisely that ordering, including the cases of zero or one element. -/
theorem rank_list_spec [Fintype α] [DecidableEq α] (e : α ≃ Fin (Fintype.card α)) :
    (rankList e).Nodup ∧ (∀ a, a ∈ rankList e) ∧
    (∀ a, listRank (rankList e) a = (e a).val) ∧
    (rankSweep (rankList e)).length = (Fintype.card α)^2 := by
  have hn : (rankList e).Nodup := (List.nodup_finRange _).map e.symm.injective
  have hc (a : α) : a ∈ rankList e := List.mem_map.mpr
    ⟨e a,List.mem_finRange _,e.symm_apply_apply a⟩
  refine ⟨hn,hc,?_,?_⟩
  · intro a
    have hi : (e a).val < (rankList e).length := by simp [rankList]
    have he : (rankList e)[(e a).val] = a := by simp [rankList]
    unfold listRank
    exact (congrArg (fun b => (rankList e).idxOf b) he.symm).trans (hn.idxOf_getElem _ hi)
  · rw [(rank_scan _ hn hc).2]
    simp [rankList]

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Both rank tables come from the graph vertex listing and the ordered-pair
filter. The same table construction uses the resulting ranks and the two
full comparison sweeps together have at most twice (m+m²)² entries. -/
theorem rank_tables (L : List (Slot V (Item G))) :
    let J := itemList G (vertexList V)
    let U := compList G
    let m := Fintype.card V
    tables (route G) (listRank J) (listRank U) L =
      tables (route G) (fun j => (indexOf (Item G) j).val)
        (fun u => (indexOf (V ⊕ Item G) u).val) L ∧
    (rankSweep J).length + (rankSweep U).length ≤ 2*(m+m^2)^2 := by
  constructor
  · rfl
  · have lj : (itemList G (vertexList V)).length = Fintype.card (Item G) := by
      have hu : (itemList G (vertexList V)).toFinset = Finset.univ :=
        Finset.ext fun x => by simp [itemList_complete G _ vertexList_all]
      rw [← List.toFinset_card_of_nodup (itemList_nodup G vertexList_nodup),hu,
        Finset.card_univ]
    have hv : (vertexList V).length = Fintype.card V := Finset.length_sort _
    rw [rankSweep,rankSweep,List.length_product,List.length_product,compList,
      List.length_append,List.length_map,List.length_map,lj,hv,← pow_two,← pow_two,two_mul]
    exact Nat.add_le_add (Nat.pow_le_pow_left ((item_card_le G).trans (Nat.le_add_left _ _)) 2)
      (Nat.pow_le_pow_left (Nat.add_le_add_left (item_card_le G) _) 2)

private theorem ordered_listing {β : Type*} [Fintype β] [LinearOrder β]
    (L : List β) (h : L.Pairwise (· < ·)) (ha : ∀ b, b ∈ L) : vertexList β = L :=
  Finset.univ.sortedLT_sort.eq_of_mem_iff h.sortedLT (by simp [ha])

private theorem records_sorted (n : ℕ) :
    letI := sourceOrder n
    vertexList (SourceVertex n) = sourceRecords n := by
  let _ := sourceOrder n
  let B := [false,true] ×ˢ ([false,true] ×ˢ [false,true])
  have hs (i : Fin n) : (B.map fun b => (i,b)).Pairwise
      (fun a b : SourceVertex n => sourceKey a < sourceKey b) := by
    change List.Pairwise (fun a b : SourceVertex n => sourceKey a < sourceKey b)
      [(i,false,false,false),(i,false,false,true),(i,false,true,false),(i,false,true,true),
       (i,true,false,false),(i,true,false,true),(i,true,true,false),(i,true,true,true)]
    simp [sourceKey,Prod.Lex.toLex_lt_toLex]
  have hp (L : List (Fin n)) (hl : L.Pairwise (· < ·)) :
      (L ×ˢ B).Pairwise (fun a b : SourceVertex n => sourceKey a < sourceKey b) := by
    induction L with
    | nil => exact .nil
    | cons i L ih =>
      obtain ⟨h,ho⟩ := List.pairwise_cons.mp hl
      rw [List.product_cons]
      refine List.pairwise_append.mpr ⟨hs i,ih ho,?_⟩
      intro a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      exact Prod.Lex.toLex_lt_toLex.mpr (.inl (h _ (List.mem_product.mp hb).1))
  refine @ordered_listing (SourceVertex n) _ (sourceOrder n) _
    (hp _ (List.sortedLT_finRange n).pairwise) ?_
  rintro ⟨i,a,b,c⟩
  cases a <;> cases b <;> cases c <;> simp [sourceRecords]

/-- For a circuit, the order used to construct the query is the literal
wire-by-wire record order. No externally supplied ranking is needed. -/
theorem circuit_ranks {n : ℕ} (C : Circuit n) :
    letI := sourceOrder n
    let H := conflict C
    let J := itemList H (sourceRecords n)
    let U := (sourceRecords n).map Sum.inl ++ J.map Sum.inr
    let A := rows (sourceRecords n) J
    tables (route H) (listRank J) (listRank U) A =
      tables (route H) (fun j => (indexOf (Item H) j).val)
        (fun u => (indexOf (SourceVertex n ⊕ Item H) u).val) A ∧
    (rankSweep J).length + (rankSweep U).length ≤ 2*((n*8)+(n*8)^2)^2 := by
  let _ := sourceOrder n
  let H := conflict C
  have h := rank_tables H (rows (sourceRecords n) (itemList H (sourceRecords n)))
  unfold compList at h
  rw [records_sorted n,source_card] at h
  exact h

end TreeChildCount.Build
