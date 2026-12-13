module
public import TreeCount.Graph
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Finset.Sort
@[expose] public section
namespace TreeChildCount

/-- The order of one finite list of vertex or marker names. -/
class Indexed (α : Type*) [Fintype α] where
  rank : α ≃ Fin (Fintype.card α)

/-- Read ranks from the indicated enumeration. -/
def indexOf (α : Type*) [Fintype α] [h : Indexed α] : α ≃ Fin (Fintype.card α) := h.rank

/-- The rank of each name is its first position in the complete listing. -/
@[instance_reducible] def indexList {α : Type*} [Fintype α] [DecidableEq α] (L : List α)
    (hn : L.Nodup) (hc : ∀ a, a ∈ L) : Indexed α :=
  let e := (hn.getEquivOfForallMemList _ hc).symm
  let h : L.length = Fintype.card α := (Fintype.card_fin _).symm.trans (Fintype.card_congr e).symm
  ⟨e.trans (finCongr h)⟩

namespace Build

variable {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One pass over ordered pairs keeps increasing edges and every nonedge. -/
def itemList (L : List V) : List (Item G) :=
  (L.product L).filterMap fun q =>
    if h : ¬ G.Adj q.1 q.2 ∨ q.1 < q.2 then some ⟨q,h⟩ else none

theorem itemList_complete (L : List V) (h : ∀ v, v ∈ L) (j : Item G) :
    j ∈ itemList G L := by
  apply List.mem_filterMap.mpr
  exact ⟨j.val,List.mem_product.mpr ⟨h _,h _⟩,by simp [j.property]⟩

theorem itemList_nodup {L : List V} (hn : L.Nodup) : (itemList G L).Nodup := by
  unfold itemList
  refine List.Nodup.filterMap ?_ (hn.product hn)
  intro a a' b h₁ h₂
  split at h₁ <;> split at h₂ <;> simp_all only [Option.mem_def,Option.some.injEq,
    reduceCtorEq]
  grind

variable [Fintype V]

/-- Vertex list in input order. -/
def vertexList (V : Type*) [Fintype V] [LinearOrder V] :=
  (Finset.univ : Finset V).sort (· ≤ ·)

theorem vertexList_all (v : V) : v ∈ vertexList V := by simp [vertexList]

theorem vertexList_nodup : (vertexList V).Nodup := Finset.sort_nodup _ _

/-- Items are ordered by the filtered ordered-pair scan. -/
instance itemIndex : Indexed (Item G) := indexList (itemList G (vertexList V))
  (itemList_nodup G vertexList_nodup) (itemList_complete G _ vertexList_all)

/-- Components are ordered by the vertex list followed by the item list. -/
def compList : List (V ⊕ Item G) :=
  (vertexList V).map Sum.inl ++ (itemList G (vertexList V)).map Sum.inr

theorem compList_nodup : (compList G).Nodup := by
  apply List.Nodup.append (vertexList_nodup.map Sum.inl_injective)
    ((itemList_nodup G vertexList_nodup).map Sum.inr_injective)
  intro z h j
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  simp at j

theorem compList_all (z : V ⊕ Item G) : z ∈ compList G := by
  cases z <;> simp [compList,vertexList_all,itemList_complete G _ vertexList_all]

/-- Component ranks read in the concatenated scan. -/
instance compIndex : Indexed (V ⊕ Item G) := indexList (compList G)
  (compList_nodup G) (compList_all G)

end Build
end TreeChildCount
