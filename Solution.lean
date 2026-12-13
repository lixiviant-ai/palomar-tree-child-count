module
public import TreeCount
/-!
# Recovering independent sets from a single displayed-tree count
For a finite ordered simple graph, paired edge slots carry one shared marker.
All other slots carry private markers. NetworkSpec records the unswitched
graph properties, allowing unary subdivisions. A switching deletes one
incoming arc at each reticulation. Trees are compared by descendant leaf sets.
We also compress the input before switching, reduce circuit counting in one query,
and count canonical strings with a polynomial table verifier.
What is not stated here includes tape-machine simulations, optimal running times,
alternative scaffolds and experiments. The library also verifies Boolean evaluation,
construction scan bounds and interaction-width tables.
-/
@[expose] public section
open Finset
namespace DisplayedTrees
open Relation
section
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
/-- Number of (reticulation, choice) pairs sending a marker to `v` (graph degree plus padding in the construction). -/
def deg (opt : ι → Bool → Option V) (v : V) : ℕ :=
  ∑ j, #{b : Bool | opt j b = some v}
/-- `I` is independent: no reticulation has both destinations in `I`. -/
def Indep (opt : ι → Bool → Option V) (I : Finset V) : Prop :=
  ∀ j, mult opt I j ≤ 1
/-- Decidability of the item test. -/
instance (opt : ι → Bool → Option V) : DecidablePred (Indep opt) := fun I => by
  unfold Indep; infer_instance
end
section
variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
/-- Increasing edges and ordered nonedges (including the diagonal). -/
abbrev Item := {p : V × V // ¬ G.Adj p.1 p.2 ∨ p.1 < p.2}
/-- An edge sends its marker to either endpoint. A nonedge sends it to the first vertex or to a private component belonging to the item. -/
def route (j : Item G) (b : Bool) : Option V :=
  if b then (if G.Adj j.val.1 j.val.2 then some j.val.2 else none)
  else some j.val.1
omit [Fintype V] in
/-- The two options of every marker have different destinations. -/
theorem route_distinct (j : Item G) : route G j false ≠ route G j true := by
  exact TreeChildCount.route_distinct G j
omit [Fintype V] in
/-- The diagonal slot at each vertex supplies a private marker. -/
theorem route_private (v : V) : ∃ j : Item G, route G j false = some v ∧ route G j true = none := by
  exact TreeChildCount.route_private G v
/-- Each edge merges two slots into one item, saving exactly one marker. -/
theorem item_card_eq : Fintype.card (Item G) + #G.edgeFinset = Fintype.card V ^ 2 := by
  exact TreeChildCount.item_card_eq G
/-- Every vertex has exactly one slot per vertex of the input graph. -/
theorem route_deg (v : V) : deg (route G) v = Fintype.card V := by
  exact TreeChildCount.route_deg G v
omit [Fintype V] in
/-- Avoiding both ends of every item is exactly graph independence. -/
theorem route_indep (I : Finset V) : Indep (route G) I ↔ G.IsIndepSet (I : Set V) := by
  exact TreeChildCount.route_indep G I
end
section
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
variable [Fintype V]
/-- The source vertices in increasing order. -/
def vertexList (V : Type*) [Fintype V] [LinearOrder V] := (Finset.univ : Finset V).sort (· ≤ ·)
/-- The ordered-pair scan enumerates the item subtype exactly once. -/
def enumeration : {L : List (Item G) // L.Nodup ∧ ∀ a, a ∈ L} := by
  refine ⟨itemList G (vertexList V),?_,?_⟩
  · have hn : (vertexList V).Nodup := Finset.sort_nodup _ _
    unfold itemList
    refine List.Nodup.filterMap ?_ (hn.product hn)
    intro a a' b h₁ h₂
    split at h₁ <;> split at h₂ <;> simp_all only [Option.mem_def,Option.some.injEq,reduceCtorEq]
    grind
  · intro j
    apply List.mem_filterMap.mpr
    exact ⟨j.val,List.mem_product.mpr (by simp [vertexList]),by simp [j.property]⟩
/-- Rank items by the ordered-pair scan. -/
instance itemIndex : Indexed (Item G) :=
  indexList (enumeration G).val (enumeration G).property.1 (enumeration G).property.2
/-- The component order puts all source vertices before the items. -/
instance compIndex : Indexed (V ⊕ Item G) := by
  have hn : (vertexList V).Nodup := Finset.sort_nodup _ _
  refine indexList ((vertexList V).map Sum.inl ++ (enumeration G).val.map Sum.inr) ?_ ?_
  · apply List.Nodup.append (hn.map Sum.inl_injective) ((enumeration G).property.1.map Sum.inr_injective)
    intro z h j
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    simp at j
  · intro z
    cases z <;> simp [vertexList,(enumeration G).property.2]
end Build
end
section
/-- Each component has a permanent anchor. The other leaves are the local
second leaves and the mobile item markers. Only private items have a right anchor. -/
abbrev Label (V ι : Type*) := (V ⊕ ι) ⊕ (V ⊕ ι)
variable {V ι : Type*}
/-- Permanent leaf of a component. -/
abbrev Label.anchor (u : V ⊕ ι) : Label V ι := .inl u
/-- Local leaf with a choice of two positions. -/
abbrev Label.second (v : V) : Label V ι := .inr (.inl v)
/-- Item leaf with a choice of two components. -/
abbrev Label.marker (j : ι) : Label V ι := .inr (.inr j)
open Label
/-- Left indices name vertex components. A right index names the private component of an item with an outside option. -/
def present (opt : ι → Bool → Option V) : V ⊕ ι → Prop
  | .inl _ => True
  | .inr j => ∃ t, opt j t = none
/-- Component containing a leaf after the marker switches have been fixed. -/
def owner (opt : ι → Bool → Option V) (η : ι → Bool) : Label V ι → V ⊕ ι
  | .inl u => u
  | .inr (.inl v) => .inl v
  | .inr (.inr j) => (opt j (η j)).elim (.inr j) Sum.inl
/-- The component roots and the tails of the ordered binary scaffold.
The fixed enumeration is restricted to the components actually present. -/
def scaffold [Fintype V] [Fintype ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)
    (S : Set (V ⊕ ι)) : Prop :=
  ∃ u, present opt u ∧ (S = {u} ∨
    S = {w | present opt w ∧ indexOf (V ⊕ ι) u ≤ indexOf (V ⊕ ι) w})
/-- Leaves below a cut in the spine of component v. A true local bit
attaches the second leaf at the bottom. Cut zero includes all its markers,
and cut card(ι) excludes them all. -/
def spine [Fintype ι] [Indexed ι] (opt : ι → Bool → Option V) (η : ι → Bool)
    (v : V) (down : Bool) (k : ℕ) : Set (Label V ι) :=
  {l | match l with
    | .inl u => u = .inl v
    | .inr (.inl w) => w = v ∧ down = true
    | .inr (.inr j) => opt j (η j) = some v ∧ k ≤ (indexOf ι j).val}
/-- Distinct descendant leaf sets. They come from single leaves, whole components
under the scaffold, and spine cuts, including cuts that duplicate another cluster. -/
def clusters [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)
    (η : ι → Bool) (b : V → Bool) : Set (Set (Label V ι)) :=
  {C | (∃ l, present opt (owner opt η l) ∧ C = {l}) ∨
    (∃ S, scaffold opt S ∧ C = owner opt η ⁻¹' S) ∨
    (∃ v k, C = spine opt η v (b v) k)}
variable [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)
/-- Two switchings display the same cluster set exactly when their item
choices coincide and their local bits agree at every occupied vertex. -/
theorem clusters_eq_iff [DecidableEq V] (h : ∀ j, opt j false ≠ opt j true)
    (η ξ : ι → Bool) (b c : V → Bool) :
    clusters opt η b = clusters opt ξ c ↔
      η = ξ ∧ ∀ v ∈ occupied opt η, b v = c v := by
  let _ : TreeChildCount.Indexed ι := ⟨indexOf ι⟩
  let _ : TreeChildCount.Indexed (V ⊕ ι) := ⟨indexOf (V ⊕ ι)⟩
  exact TreeChildCount.clusters_eq_iff opt h η ξ b c
end
section
/-- Node codes for the switched tree, allowing unary subdivisions.
In order, the summands encode leaves, component roots, spine vertices
and scaffold vertices. Only the codes satisfying live are used. -/
abbrev Node (V ι : Type*) := Label V ι ⊕ (V ⊕ ι) ⊕ (V × ℕ) ⊕ (V ⊕ ι)
variable {V ι : Type*}
/-- Leaf node. -/
abbrev tip (l : Label V ι) : Node V ι := .inl l
/-- Component root. -/
abbrev blockRoot (u : V ⊕ ι) : Node V ι := .inr (.inl u)
/-- The kth position on the spine, starting at zero. -/
abbrev cutNode (v : V) (k : ℕ) : Node V ι := .inr (.inr (.inl (v, k)))
/-- Scaffold node whose side child is component u. -/
abbrev forkNode (u : V ⊕ ι) : Node V ι := .inr (.inr (.inr u))
open Label
variable [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)
/-- Domain of the switched digraph. Every spine has one position per
item and a bottom. Right anchors and their roots exist only for private items. -/
def live (η : ι → Bool) : Node V ι → Prop
  | .inl l => present opt (owner opt η l)
  | .inr (.inl u) => present opt u
  | .inr (.inr (.inl (_, k))) => k ≤ Fintype.card ι
  | .inr (.inr (.inr u)) => present opt u
/-- Consecutive present indices in the order of the scaffold. -/
def adjacentBlock (u w : V ⊕ ι) : Prop :=
  let r := indexOf (V ⊕ ι)
  present opt u ∧ present opt w ∧ r u < r w ∧
    ¬ ∃ t, present opt t ∧ r u < r t ∧ r t < r w
/-- Arcs after choosing the incoming edges and contracting the reticulations.
The scaffold continues to the next component. Each spine runs through all
item positions, retaining unary subdivisions at unused positions. -/
def switchedArc (η : ι → Bool) (b : V → Bool) (x y : Node V ι) : Prop :=
  (∃ u w, adjacentBlock opt u w ∧ x = forkNode u ∧ y = forkNode w) ∨
  (∃ u, present opt u ∧ x = forkNode u ∧ y = blockRoot u) ∨
  (∃ v, x = blockRoot (.inl v) ∧ y = cutNode v 0) ∨
  (∃ v k, k < Fintype.card ι ∧ x = cutNode v k ∧ y = cutNode v (k+1)) ∨
  (∃ v, x = cutNode v (Fintype.card ι) ∧ y = tip (anchor (.inl v))) ∨
  (∃ j, present opt (.inr j) ∧ x = blockRoot (.inr j) ∧ y = tip (anchor (.inr j))) ∨
  (∃ v, x = (if b v then cutNode v (Fintype.card ι) else blockRoot (.inl v)) ∧
    y = tip (second v)) ∨
  (∃ j, x = (opt j (η j)).elim (blockRoot (.inr j))
    (fun v => cutNode v (indexOf ι j).val) ∧ y = tip (marker j))
/-- Distinct sets of leaves reachable from nodes of the switched digraph. -/
def pathClusters (η : ι → Bool) (b : V → Bool) : Set (Set (Label V ι)) :=
  {C | ∃ x, live opt η x ∧ C = {l | Relation.ReflTransGen (switchedArc opt η b) x (tip l)}}
/-- The cluster formula is exactly the family of reachable leaf sets in the switched graph with unary subdivisions. -/
theorem reach_clusters (η : ι → Bool) (b : V → Bool) :
    pathClusters opt η b = clusters opt η b := by
  let _ : TreeChildCount.Indexed ι := ⟨indexOf ι⟩
  let _ : TreeChildCount.Indexed (V ⊕ ι) := ⟨indexOf (V ⊕ ι)⟩
  exact TreeChildCount.reach_clusters opt η b
end
section
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)]
/-- Number of distinct cluster families as both parts of the switching vary. -/
noncomputable def displayed (opt : ι → Bool → Option V) : ℕ :=
  Nat.card (Set.range (fun p : (ι → Bool) × (V → Bool) => clusters opt p.1 p.2))
/-- Each attachment contributes one tree per bit vector on its occupied vertices. -/
theorem displayed_eq [DecidableEq ι] (opt : ι → Bool → Option V) (h : ∀ j, opt j false ≠ opt j true) :
    displayed opt = ∑ η : ι → Bool, 2 ^ #(occupied opt η) := by
  let _ : TreeChildCount.Indexed ι := ⟨indexOf ι⟩
  let _ : TreeChildCount.Indexed (V ⊕ ι) := ⟨indexOf (V ⊕ ι)⟩
  exact TreeChildCount.displayed_eq opt h
omit [Indexed ι] [Indexed (V ⊕ ι)]
/-- The sum of local multiplicities over all attachments equals
`2^R` times a weighted independence polynomial with activities `-(1/2)^{deg v + 1}`,
where `R = |V| + |ι|` is the reticulation number. -/
theorem count_eq_weighted_indep [DecidableEq ι] (opt : ι → Bool → Option V) :
    ∑ η : ι → Bool, (2 : ℚ) ^ #(occupied opt η) =
      2 ^ (Fintype.card V + Fintype.card ι) *
        ∑ I ∈ (univ.filter (Indep opt)), ∏ v ∈ I, (-(1 / 2 : ℚ) ^ (deg opt v + 1)) := by
  exact TreeChildCount.count_eq_weighted_indep opt
/-- **Single-query congruence.** Suppose each vertex occurs in exactly
`|V|` item-choice pairs. Modulo `2^(|V|+1)+1`, the sum of two to the number
of occupied vertices over all marker assignments equals `2^(|V|+|ι|)`
times the number of independent subsets. -/
theorem modular_count [DecidableEq ι] (opt : ι → Bool → Option V)
    (hdeg : ∀ v, deg opt v = Fintype.card V) :
    (∑ η : ι → Bool, (2 : ZMod (2 ^ (Fintype.card V + 1) + 1)) ^ #(occupied opt η)) =
      2 ^ (Fintype.card V + Fintype.card ι) *
        ((univ.filter (Indep opt)).card : ZMod (2 ^ (Fintype.card V + 1) + 1)) := by
  exact TreeChildCount.modular_count opt hdeg
end
/-- Unscale a single oracle answer with m vertices and c items, taking the least residue. -/
def decode (m c D : ℕ) : ℕ :=
  (((- (2 : ZMod (2 ^ (m+1) + 1)) ^ m) ^ (m+c)) * D).val
/-- All independent subsets, including the empty set. -/
noncomputable def independentCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact #{I : Finset V | G.IsIndepSet (I : Set V)}
/-- One observation of the padded cluster family recovers the exact independent set count. -/
theorem one_query {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    decode (Fintype.card V) (Fintype.card (Item G)) (displayed (route G)) =
      independentCount G := by
  exact TreeChildCount.one_query G
/-- Cardinality of the image of switchings under directed descendant sets. -/
noncomputable def pathCount {V ι : Type*} [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)]
    (opt : ι → Bool → Option V) : ℕ :=
  Nat.card (Set.range (fun p : (ι → Bool) × (V → Bool) => pathClusters opt p.1 p.2))
/-- Recovery from the distinct directed-path cluster families of the padded graph. -/
theorem path_recovery {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    decode (Fintype.card V) (Fintype.card (Item G)) (pathCount (route G)) =
      independentCount G := by
  exact TreeChildCount.path_recovery G
/-- The oracle answer fits in at most m + m² + 1 binary digits. -/
theorem answer_bound {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    pathCount (route G) ≤ 2 ^ (Fintype.card V + Fintype.card V ^ 2) := by
  exact TreeChildCount.answer_bound G
/-- The signed shift of equation (3), reduced to its least nonnegative residue. -/
def shift (m e D : ℕ) : ℕ :=
  (((-1 : ZMod (2 ^ (m+1) + 1)) ^ m * 2 ^ e) * D).val
/-- The shift decoder uses the edge count and a single distinct-tree count. -/
theorem shift_recovery {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    shift (Fintype.card V) G.edgeFinset.card (pathCount (route G)) =
      independentCount G := by
  exact TreeChildCount.shift_recovery G
section
/-- Read the size-`k` coefficient from one answer `D` on the query for an
`m`-vertex, `e`-edge graph. Starting with the signed shift, remove `m-k`
digits by negating the Euclidean quotient at each step. The final remainder
lies between zero and `2^(m+1)-1`. -/
def sizeDigit (m e D k : ℕ) : ℕ :=
  let B := (2 : ℤ) ^ (m+1)
  let z := (-1 : ℤ) ^ m * 2 ^ e * D
  (((fun x : ℤ => -(x / B))^[m-k] z) % B).toNat
/-- Number of independent subsets of exactly `k` vertices. -/
noncomputable def independentSize {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  exact #{I : Finset V | G.IsIndepSet (I : Set V) ∧ I.card = k}
/-- **All sizes from one query.** For each `k` from zero to the vertex count,
the digit at position `m-k` in base `-2^(m+1)` of the signed shift of the
distinct path-cluster count equals the number of independent sets of size `k`. -/
theorem all_sizes {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : k ≤ Fintype.card V) :
    sizeDigit (Fintype.card V) G.edgeFinset.card (pathCount (route G)) k =
      independentSize G k := by
  exact TreeChildCount.all_sizes G k hk
end
section
/-- Original nodes together with one reticulation for each second leaf and each item marker. The latter two kinds are indexed by V and ι. -/
abbrev Extended (V ι : Type*) := Node V ι ⊕ (V ⊕ ι)
variable {V ι : Type*}
open Label
/-- Parent of reticulation k at its input t. The local switch selects the
component root or the bottom of the spine. The item switch selects the
item position on the chosen spine or the private component root. -/
noncomputable def parentNode [Fintype ι] [Indexed ι] (opt : ι → Bool → Option V)
    (k : V ⊕ ι) (t : Bool) : Node V ι :=
  match k with
  | .inl v => if t then cutNode v (Fintype.card ι) else blockRoot (.inl v)
  | .inr j => (opt j t).elim (blockRoot (.inr j))
      (fun v => cutNode v (indexOf ι j).val)
variable [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)
/-- Static vertex set, including the reticulations and unary subdivisions. -/
def fullLive : Extended V ι → Prop
  | .inl (.inl (.inl u)) => present opt u
  | .inl (.inl (.inr _)) => True
  | .inl (.inr (.inl u)) => present opt u
  | .inl (.inr (.inr (.inl (_, k)))) => k ≤ Fintype.card ι
  | .inl (.inr (.inr (.inr u))) => present opt u
  | .inr _ => True
/-- Fixed arcs between ordinary nodes, before attaching the reticulations. -/
def backbone (x y : Node V ι) : Prop :=
  (∃ u w, adjacentBlock opt u w ∧ x = forkNode u ∧ y = forkNode w) ∨
  (∃ u, present opt u ∧ x = forkNode u ∧ y = blockRoot u) ∨
  (∃ v, x = blockRoot (.inl v) ∧ y = cutNode v 0) ∨
  (∃ v k, k < Fintype.card ι ∧ x = cutNode v k ∧ y = cutNode v (k+1)) ∨
  (∃ v, x = cutNode v (Fintype.card ι) ∧ y = tip (anchor (.inl v))) ∨
  (∃ j, present opt (.inr j) ∧ x = blockRoot (.inr j) ∧ y = tip (anchor (.inr j)))
/-- Network arcs with a predicate specifying which inputs to keep. A reticulation has a single outgoing arc to its own leaf. -/
def arcsWith (keep : V ⊕ ι → Bool → Prop) : Extended V ι → Extended V ι → Prop
  | .inl x, .inl y => backbone opt x y
  | .inl x, .inr k => ∃ t, keep k t ∧ x = parentNode opt k t
  | .inr k, .inl y => y = tip (.inr k)
  | .inr _, .inr _ => False
/-- The unswitched subdivided network includes both inputs at every reticulation. -/
def fullArc : Extended V ι → Extended V ι → Prop := arcsWith opt fun _ _ => True
/-- Retain just the selected input at each reticulation. -/
def retainedArc (η : ι → Bool) (b : V → Bool) : Extended V ι → Extended V ι → Prop :=
  arcsWith opt fun k t => t = Sum.elim b η k
/-- Distinct descendant leaf sets after deleting the unchosen inputs, with every reticulation still present. -/
def retainedClusters (η : ι → Bool) (b : V → Bool) : Set (Set (Label V ι)) :=
  {C | ∃ x, fullLive opt x ∧
    C = {l | Relation.ReflTransGen (retainedArc opt η b) x (.inl (tip l))}}
/-- Every retained arc belongs to the original subdivided network. -/
theorem retained_subgraph (η : ι → Bool) (b : V → Bool) {x y : Extended V ι} :
    retainedArc opt η b x y → fullArc opt x y := by
  let _ : TreeChildCount.Indexed ι := ⟨indexOf ι⟩
  let _ : TreeChildCount.Indexed (V ⊕ ι) := ⟨indexOf (V ⊕ ι)⟩
  exact TreeChildCount.retained_subgraph opt η b (x := x) (y := y)
/-- Deleting the unchosen inputs in the subdivided network gives exactly
the same descendant leaf sets as contracting the remaining reticulations. -/
theorem deletion_clusters (η : ι → Bool) (b : V → Bool) :
    retainedClusters opt η b = pathClusters opt η b := by
  let _ : TreeChildCount.Indexed ι := ⟨indexOf ι⟩
  let _ : TreeChildCount.Indexed (V ⊕ ι) := ⟨indexOf (V ⊕ ι)⟩
  exact TreeChildCount.deletion_clusters opt η b
end
section
variable {V ι : Type*} [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)]
/-- Scaffold first, then component roots and spine positions, reticulations and leaves. -/
noncomputable def layer : Extended V ι → ℕ
  | .inl (.inr (.inr (.inr u))) => (indexOf (V ⊕ ι) u).val
  | .inl (.inr (.inl _)) => Fintype.card (V ⊕ ι)
  | .inl (.inr (.inr (.inl (_,i)))) => Fintype.card (V ⊕ ι) + 1 + i
  | .inr _ => Fintype.card (V ⊕ ι) + Fintype.card ι + 2
  | .inl (.inl _) => Fintype.card (V ⊕ ι) + Fintype.card ι + 3
end
/-- Graph properties before removing unary subdivisions. A live non-tip has a
fixed ordinary child. Ordinary nodes have at most one parent, and every
reticulation has two distinct parents and one leaf child. -/
def NetworkSpec {V ι : Type*} [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V) : Prop :=
  Set.Finite {x | fullLive opt x} ∧
  (∀ x y, fullArc opt x y → fullLive opt x ∧ fullLive opt y ∧ layer x < layer y) ∧
  (∃ root, fullLive opt root ∧ (∀ x, ¬ fullArc opt x root) ∧
    ∀ y, fullLive opt y → Relation.ReflTransGen (fullArc opt) root y) ∧
  (∀ z x y, fullArc opt x (.inl z) → fullArc opt y (.inl z) → x = y) ∧
  (∀ x, ∃ a b, ∀ y, fullArc opt x y → y = a ∨ y = b) ∧
  (∀ l y, ¬ fullArc opt (.inl (tip l)) y) ∧
  (∀ x, fullLive opt x → (∀ l, x ≠ .inl (tip l)) →
    ∃ y, fullArc opt x (.inl y) ∧ ∀ η b, retainedArc opt η b x (.inl y)) ∧
  Function.Injective (fun p : (V ⊕ ι) × Bool => parentNode opt p.1 p.2) ∧
  (∀ k, parentNode opt k false ≠ parentNode opt k true) ∧
  (∀ k, (∀ t, fullLive opt (.inl (parentNode opt k t))) ∧
    (∀ x, fullArc opt x (.inr k) ↔
      x = .inl (parentNode opt k false) ∨ x = .inl (parentNode opt k true)) ∧
    (∀ y, fullArc opt (.inr k) y ↔ y = .inl (tip (.inr k))) ∧
    fullLive opt (.inl (tip (.inr k))) ∧ (∀ y, ¬ fullArc opt (.inl (tip (.inr k))) y)) ∧
  (∀ v, ∃ j, parentNode opt (.inr j) false = cutNode v (indexOf ι j).val ∧
    parentNode opt (.inr j) true = blockRoot (.inr j))
/-- Number of distinct families of descendant leaf sets after deleting unchosen inputs. -/
noncomputable def treeCount {V ι : Type*} [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)]
    (opt : ι → Bool → Option V) : ℕ :=
  Nat.card (Set.range (fun p : (ι → Bool) × (V → Bool) => retainedClusters opt p.1 p.2))
/-- Every nonempty graph gives a finite rooted acyclic tree-child construction
with unary subdivisions and a private marker on every vertex spine. -/
theorem network_valid {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : NetworkSpec (route G) := by
  exact TreeChildCount.network_valid G
/-- One count after literal arc deletion gives the total and every size coefficient.
The same answer is bounded by the number of switches in the quadratic construction. -/
theorem recover_from_deletions {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    let D := treeCount (route G)
    let m := Fintype.card V
    D ≤ 2 ^ (m + m ^ 2) ∧
    shift m G.edgeFinset.card D = independentCount G ∧
    ∀ k ≤ m, sizeDigit m G.edgeFinset.card D k = independentSize G k := by
  exact TreeChildCount.recover_from_deletions G
section
open Relation
/-- Keep all tips and all vertices with at least two surviving children. -/
def kept {V ι : Type*} (R : Extended V ι → Extended V ι → Prop) (x : Extended V ι) : Prop :=
  (∃ l, x = .inl (tip l)) ∨ ∃ y z, R x y ∧ R x z ∧ y ≠ z
/-- Join successive kept vertices by bypassing a chain of discarded nodes. -/
def compressed {α : Type*} (R : α → α → Prop) (K : α → Prop) (x y : α) : Prop :=
  K x ∧ K y ∧ ∃ w, R x w ∧ ReflTransGen (fun u v => ¬ K u ∧ R u v) w y
variable {V ι : Type*} [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)
/-- Descendant sets computed on the switched graph after unary suppression. -/
def reducedClusters (η : ι → Bool) (b : V → Bool) : Set (Set (Label V ι)) :=
  let R := retainedArc opt η b
  {C | ∃ x, fullLive opt x ∧ kept R x ∧
    C = {l | ReflTransGen (compressed R (kept R)) x (.inl (tip l))}}
/-- Distinct families of clusters of the suppressed switchings. -/
noncomputable def reducedCount : ℕ :=
  Nat.card (Set.range (fun p : (ι → Bool) × (V → Bool) => reducedClusters opt p.1 p.2))
/-- Removing every unary vertex of a switching preserves its cluster family. -/
theorem suppression (η : ι → Bool) (b : V → Bool) :
    reducedClusters opt η b = retainedClusters opt η b := by
  let _ : TreeChildCount.Indexed ι := ⟨indexOf ι⟩
  let _ : TreeChildCount.Indexed (V ⊕ ι) := ⟨indexOf (V ⊕ ι)⟩
  exact TreeChildCount.suppression opt η b
/-- The same single answer on suppressed switchings gives the total and all coefficients. -/
theorem reduced_recovery {W : Type*} [Fintype W] [LinearOrder W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    let D := reducedCount (route G)
    let m := Fintype.card W
    D ≤ 2 ^ (m + m ^ 2) ∧
    shift m G.edgeFinset.card D = independentCount G ∧
    ∀ k ≤ m, sizeDigit m G.edgeFinset.card D k = independentSize G k := by
  exact TreeChildCount.reduced_recovery G
end
section
open Relation
variable {V ι : Type*} [Fintype V] [Fintype ι] [Indexed ι] [Indexed (V ⊕ ι)] (opt : ι → Bool → Option V)
/-- Keep tips, branching nodes and all reticulations before switching. -/
def binaryKept (x : Extended V ι) : Prop :=
  kept (fullArc opt) x ∨ ∃ k, x = .inr k
/-- Vertices of the network after suppressing the unary subdivisions. -/
def binaryLive (x : Extended V ι) : Prop := fullLive opt x ∧ binaryKept opt x
/-- Arcs of the binary network, joining consecutive vertices that survive suppression before switching. -/
def binaryArc : Extended V ι → Extended V ι → Prop :=
  compressed (fullArc opt) (binaryKept opt)
/-- Switch the binary network by keeping the chosen input of each reticulation. Arcs into ordinary vertices are unchanged. -/
def binaryChoice (η : ι → Bool) (b : V → Bool) (x y : Extended V ι) : Prop :=
  binaryArc opt x y ∧ ∀ k, y = .inr k → x = .inl (parentNode opt k (Sum.elim b η k))
/-- Descendant leaf sets in a switching of the binary network. -/
def binaryClusters (η : ι → Bool) (b : V → Bool) : Set (Set (Label V ι)) :=
  {C | ∃ x, binaryLive opt x ∧
    C = {l | ReflTransGen (binaryChoice opt η b) x (.inl (tip l))}}
/-- Number of distinct cluster families displayed by the binary network. -/
noncomputable def binaryCount : ℕ :=
  Nat.card (Set.range (fun p : (ι → Bool) × (V → Bool) => binaryClusters opt p.1 p.2))
/-- Removing unary subdivisions before switching preserves the number of distinct displayed cluster families. -/
theorem binary_count : binaryCount opt = treeCount opt := by
  let _ : TreeChildCount.Indexed ι := ⟨indexOf ι⟩
  let _ : TreeChildCount.Indexed (V ⊕ ι) := ⟨indexOf (V ⊕ ι)⟩
  exact TreeChildCount.binary_count opt
end
section
variable {R : Type*}
/-- The constant coordinate has value false. Other coordinates read the assignment. -/
def bitAt (σ : R → Bool) (i : Option R) := i.elim false σ
/-- Every ordered pair of coordinates satisfies its prescribed binary relation. -/
def meets (B : Option R → Bool → Option R → Bool → Prop) (σ : R → Bool) : Prop :=
  ∀ i j, B i (bitAt σ i) j (bitAt σ j)
/-- Flipping the first bit while keeping the second fixed violates at
least one of their ordered constraints. Only distinct coordinates are used. -/
def forcesFlip (B : Option R → Bool → Option R → Bool → Prop) (σ : R → Bool) (i j : R) : Prop :=
  i ≠ j ∧ (¬ B (some i) (!(σ i)) (some j) (σ j) ∨
    ¬ B (some j) (σ j) (some i) (!(σ i)))
/-- Flip the pivot and every coordinate reachable from it by forced flips. -/
noncomputable def flipClosure (B : Option R → Bool → Option R → Bool → Prop)
    (σ : R → Bool) (i j : R) : Bool := by
  classical
  exact if Relation.ReflTransGen (forcesFlip B σ) i j then !(σ j) else σ j
/-- An assignment is earlier when its first differing bit is false. -/
def earlier [LinearOrder R] (τ σ : R → Bool) : Prop :=
  ∃ i, τ i = false ∧ σ i = true ∧ ∀ j < i, τ j = σ j
/-- No true pivot has a forced-flip closure that avoids all earlier positions and passes every binary constraint. -/
def canonical [LinearOrder R] (B : Option R → Bool → Option R → Bool → Prop)
    (σ : R → Bool) : Prop :=
  ∀ i, σ i = true →
    (∀ j < i, ¬ Relation.ReflTransGen (forcesFlip B σ) i j) →
      ¬ meets B (flipClosure B σ i)
end
namespace Structural
section
open Relation
variable {V R : Type*} (E : V → V → Prop) (r : R → V) (p : R → Bool → V) (root : V)
/-- A leaf, identified by its own vertex name. -/
def leaf (x : V) : Prop := ∀ y, ¬ E x y
/-- An ordinary arc enters a vertex other than a reticulation. -/
def ordinary (x y : V) : Prop := E x y ∧ y ∉ Set.range r
/-- A finite rooted binary tree-child network with distinct named reticulations
and ordered parent pairs. A decreasing height witnesses acyclicity. All leaves
carry distinct labels. The root branches, as does each other ordinary nonleaf. -/
def BinaryTC : Prop :=
  Set.Finite (Set.univ : Set V) ∧
  (∃ height : V → ℕ, ∀ x y, E x y → height y < height x) ∧
  Function.Injective r ∧
  (∀ i, p i false ≠ p i true ∧ ∀ x, E x (r i) ↔ x = p i false ∨ x = p i true) ∧
  (∀ x, ¬ E x root) ∧
  (∀ y, y ≠ root → y ∉ Set.range r → ∃! x, E x y) ∧
  (∀ i, ∃! y, E (r i) y) ∧
  ¬ leaf E root ∧
  (∀ x, x ∉ Set.range r → ¬ leaf E x →
    ∃ y z, y ≠ z ∧ ∀ w, E x w ↔ w = y ∨ w = z) ∧
  (∀ x, ¬ leaf E x → ∃ y, ordinary E r x y)
/-- A time assignment strictly increases along ordinary arcs and stays constant along arcs entering reticulations. -/
def Temporal {T : Type*} [LinearOrder T] (τ : V → T) : Prop :=
  ∀ x y, E x y → (y ∉ Set.range r → τ x < τ y) ∧ (y ∈ Set.range r → τ x = τ y)
/-- Neither parent of a reticulation can reach the other. -/
def Normal : Prop :=
  ∀ i b c, b ≠ c → ¬ ReflTransGen E (p i b) (p i c)
/-- Every ordinary arc and just the chosen input of each reticulation. -/
def switched (σ : R → Bool) (x y : V) : Prop :=
  ordinary E r x y ∨ ∃ i, x = p i (σ i) ∧ y = r i
/-- The set of distinct descendant leaf sets after switching. -/
def family (σ : R → Bool) : Set (Set V) :=
  {C | ∃ x, C = {l | leaf E l ∧ ReflTransGen (switched E r p σ) x l}}
/-- Number of distinct switched cluster families, ignoring multiplicities. -/
noncomputable def count : ℕ := Nat.card (Set.range (family E r p))
/-- A rooted subdivision with exactly the network leaves. Each selected arc
belongs to the network and lies on a path from u to a labelled leaf.
The root has no input, and every vertex has at most one input. The clusters
are computed only at vertices lying on these paths. Isolated unused vertices
are ignored. Unary vertices, including a possible stem, are allowed. -/
def displays (S : V → V → Prop) (u : V) (C : Set (Set V)) : Prop :=
  (∀ x y, S x y → E x y) ∧
  (∀ x y z, S x z → S y z → x = y) ∧
  (∀ x, ¬ S x u) ∧
  (∀ l, leaf E l → ReflTransGen S u l) ∧
  (∀ x y, S x y → ReflTransGen S u x ∧ ∃ l, leaf E l ∧ ReflTransGen S y l) ∧
  C = {D | ∃ x, ReflTransGen S u x ∧ (∃ l, leaf E l ∧ ReflTransGen S x l) ∧
    D = {l | leaf E l ∧ ReflTransGen S x l}}
/-- Ordinary arcs and at most one additional reticulation input. -/
def oneArc (i : Option R) (b : Bool) (x y : V) : Prop :=
  ordinary E r x y ∨ ∃ k, i = some k ∧ x = p k b ∧ y = r k
/-- Terminal descendants in a specified arc relation. -/
def below (D : V → V → Prop) (x : V) : Set V :=
  {l | leaf E l ∧ ReflTransGen D x l}
/-- An ordered pair of literal choices is compatible with a target hierarchy if
each split activated by the first separates the leaf sets visible using the second. -/
def testPair (H : Set (Set V)) (i : Option R) (b : Bool) (j : Option R) (c : Bool) : Prop :=
  ∀ x u v, oneArc E r p i b x u → oneArc E r p i b x v → u ≠ v →
    ∃ A ∈ H, ∃ B ∈ H, Disjoint A B ∧
      below E (oneArc E r p j c) u ⊆ A ∧ below E (oneArc E r p j c) v ⊆ B
end
section
open Relation
variable {V R : Type*} (E : V → V → Prop) (r : R → V) (p : R → Bool → V)
  (u v : V)
/-- The underlying undirected adjacency after removing the arc from u to v. -/
def bypass (x y : V) : Prop :=
  (E x y ∧ ¬ (x = u ∧ y = v)) ∨ (E y x ∧ ¬ (y = u ∧ x = v))
/-- The endpoints of a bridge disconnect on deletion of the arc. -/
def Bridge : Prop := E u v ∧ ¬ ReflTransGen (bypass E u v) u v
/-- The lower region includes its head. -/
abbrev under (x : V) : Prop := ReflTransGen E v x
/-- The upper region retains the head of the bridge as a new tip. -/
def above (x : V) : Prop := x = v ∨ ¬ under E v x
/-- Upper and lower subgraphs of the switched network are induced subgraphs. -/
def induced (D : V → V → Prop) (A : V → Prop) (x y : V) : Prop :=
  D x y ∧ A x ∧ A y
/-- Upper cluster family in the switched network truncated at v. -/
def topFamily (σ : R → Bool) : Set (Set V) :=
  {C | ∃ x, above E v x ∧ C = {l | (l = v ∨ (¬ under E v l ∧ leaf E l)) ∧
    ReflTransGen (induced (switched E r p σ) (above E v)) x l}}
/-- Lower cluster family in the switched subgraph rooted at v. -/
def bottomFamily (σ : R → Bool) : Set (Set V) :=
  {C | ∃ x, under E v x ∧ C = {l | under E v l ∧ leaf E l ∧
    ReflTransGen (induced (switched E r p σ) (under E v)) x l}}
end
end Structural
open Structural
section
variable {V R : Type*} (E : V → V → Prop) (r : R → V) (p : R → Bool → V)
    (root : V) (h : BinaryTC E r p root)
include h
/-- Display by a spanning leaf subdivision is equivalent to switching. -/
theorem display_iff (C : Set (Set V)) :
    (∃ S u, displays E S u C) ↔ ∃ σ, family E r p σ = C := by
  exact TreeChildCount.Structural.display_iff E r p root h C
/-- Pair tests characterize a whole switching fibre. -/
theorem fibre_test (σ τ : R → Bool) : meets (testPair E r p (family E r p τ)) σ ↔
    family E r p σ = family E r p τ := by
  exact TreeChildCount.Structural.fibre_test E r p root h σ τ
/-- Count one canonical string for each distinct tree. -/
theorem canonical_switchings [Fintype R] [LinearOrder R] :
    Structural.count E r p = Nat.card {s : R → Bool //
      canonical (testPair E r p (family E r p s)) s} := by
  exact TreeChildCount.Structural.canonical_switchings E r p root h
/-- Incomparable parents give distinct trees. -/
theorem normal_count [Fintype R] (hn : Normal E p) :
    Structural.count E r p = 2 ^ Fintype.card R := by
  exact TreeChildCount.Structural.normal_count E r p root h hn
/-- The same formula holds for a temporal network. -/
theorem temporal_count [Fintype R] {T : Type*} [LinearOrder T] (τ : V → T)
    (ht : Temporal E r τ) : Structural.count E r p = 2 ^ Fintype.card R := by
  exact TreeChildCount.Structural.temporal_count E r p root h τ ht
/-- Factor the count at any undirected bridge. -/
theorem bridge_count (u v : V) (cut : Bridge E u v) : Structural.count E r p =
    Nat.card (Set.range (topFamily E r p v)) * Nat.card (Set.range (bottomFamily E r p v)) := by
  exact TreeChildCount.Structural.bridge_count E r p root u v h cut
end
section
open Structural Relation
variable {V R : Type} [LinearOrder R] [Fintype V] [Fintype R]
/-- A predicate of the arc relation, port arrays and guessed string. -/
abbrev Query (V R : Type) := (V → V → Prop) → (R → V) → (R → Bool → V) → (R → Bool) → Prop
/-- Least collection closed under charged table operations. A scan pays for
every entry and a reachability query pays for the entire Warshall schedule. -/
def TableCost (cost : ℕ) (q : Query V R) : Prop :=
  let Q := Query V R
  ∀ P : ℕ → Q → Prop,
    (∀ (x y : V), P 1 (fun _ _ _ _ => x ≠ y)) →
    (∀ (i j : R), P 1 (fun _ _ _ _ => i ≠ j)) →
    (∀ (i j : R), P 1 (fun _ _ _ _ => i < j)) →
    (∀ (b : Bool), P 1 (fun _ _ _ _ => b = true)) →
    (∀ x y, P 1 (fun E _ _ _ => E x y)) →
    (∀ x y, P 1 (fun E r _ _ => ordinary E r x y)) →
    (∀ i b x y, P 5 (fun _ r p _ => x = p i b ∧ y = r i)) →
    (∀ i (w : Bool → ℕ) (f : Bool → Q), (∀ b, P (w b) (f b)) → P (w true + w false + 2) (fun E r p s => f (s i) E r p s)) →
    (∀ w a, P w a → P (w+1) (fun E r p s => ¬ a E r p s)) →
    (∀ w z a b, P w a → P z b → P (w+z+1) (fun E r p s => a E r p s ∧ b E r p s)) →
    (∀ w z a b, P w a → P z b → P (w+z+1) (fun E r p s => a E r p s ∨ b E r p s)) →
    (∀ w z a b, P w a → P z b → P (w+z+1) (fun E r p s => a E r p s → b E r p s)) →
    (∀ (w : V → ℕ) (f : V → Q), (∀ i, P (w i) (f i)) →
      P ((∑ i, w i) + 2 * Fintype.card V + 1)
        (fun E r p s => ∀ i, f i E r p s)) →
    (∀ (w : V → ℕ) (f : V → Q), (∀ i, P (w i) (f i)) →
      P ((∑ i, w i) + 2 * Fintype.card V + 1)
        (fun E r p s => ∃ i, f i E r p s)) →
    (∀ (w : R → ℕ) (f : R → Q), (∀ i, P (w i) (f i)) →
      P ((∑ i, w i) + 2 * Fintype.card R + 1)
        (fun E r p s => ∀ i, f i E r p s)) →
    (∀ (w : R → ℕ) (f : R → Q), (∀ i, P (w i) (f i)) →
      P ((∑ i, w i) + 2 * Fintype.card R + 1)
        (fun E r p s => ∃ i, f i E r p s)) →
    (∀ (w : (Option R) → ℕ) (f : (Option R) → Q), (∀ i, P (w i) (f i)) →
      P ((∑ i, w i) + 2 * Fintype.card (Option R) + 1)
        (fun E r p s => ∀ i, f i E r p s)) →
    (∀ (w : V → V → ℕ) (f : V → V → Q) x y, (∀ i j, P (w i j) (f i j)) →
      P ((∑ i, ∑ j, w i j) + 6 * Fintype.card V ^ 3 + 3 * Fintype.card V ^ 2 + 1)
        (fun E r p s => ReflTransGen (fun i j => f i j E r p s) x y)) →
    (∀ (w : R → R → ℕ) (f : R → R → Q) x y, (∀ i j, P (w i j) (f i j)) →
      P ((∑ i, ∑ j, w i j) + 6 * Fintype.card R ^ 3 + 3 * Fintype.card R ^ 2 + 1)
        (fun E r p s => ReflTransGen (fun i j => f i j E r p s) x y)) →
    (∀ z a (w : Bool → ℕ) (f : Bool → Q), P z a → (∀ b, P (w b) (f b)) →
      P (z + w true + w false + 1) (fun E r p s => f (by classical exact decide (a E r p s)) E r p s)) →
    P cost q
/-- One polynomially bounded verification predicate works for every binary
tree-child network on these tables. Each accepting string represents one tree. -/
theorem table_membership (V R : Type) [LinearOrder R] [Fintype V] [Fintype R] :
    ∃ (q : Query V R) (cost : ℕ), TableCost cost q ∧
      cost ≤ (Fintype.card V + Fintype.card R + 8) ^ 97 ∧
      ∀ E r p root, BinaryTC E r p root →
        Structural.count E r p = Nat.card {t : R → Bool // q E r p t} := by
  exact TreeChildCount.Machine.table_membership V R
end
section
variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
/-- The live vertices support the actual binary arc relation as a finite rooted
binary tree-child network. Its abstract display count is the query count,
all reticulations lead to leaves, and its underlying graph has no triangle. -/
theorem bridge [Nonempty V] :
    let W := {x // binaryLive (route G) x}
    ∃ (E : W → W → Prop) (r : V ⊕ Item G → W) (p : V ⊕ Item G → Bool → W) (root : W),
      Structural.BinaryTC E r p root ∧ Structural.count E r p = binaryCount (route G) ∧
      (∀ i y, E (r i) y → Structural.leaf E y) ∧
      (∀ x y z, ¬ ((E x y ∨ E y x) ∧ (E y z ∨ E z y) ∧ (E z x ∨ E x z))) ∧
      (∀ x y, E x y ↔ binaryArc (route G) x.val y.val) := by
  exact TreeChildCount.bridge G
/-- Compressed query size. -/
theorem query_size : Nat.card {x // binaryLive (route G) x} ≤
    7 * (Fintype.card V + Fintype.card V ^ 2) := by
  exact TreeChildCount.query_size G
end
section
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
/-- An accepting evaluation extends the given input, obeys every gate equation and has true output. -/
def evaluates (C : Circuit n) (x : InputBits C) (y : Fin n → Bool) : Prop :=
  y C.output = true ∧ ∀ i, if h : C.input i = true then y i = x ⟨i,h⟩
    else y i = C.gate i (y (C.left i)) (y (C.right i))
/-- The number of input strings admitting an accepting evaluation. The count ranges over input bits, including those on unused input wires. -/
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
/-- Distinct records conflict if they describe the same wire, violate a local rule or disagree on a predecessor. -/
def conflict (C : Circuit n) : SimpleGraph (SourceVertex n) :=
  SimpleGraph.fromRel fun a b => a.1 = b.1 ∨ ¬ obeys C a b
/-- Conflict is decidable by inspecting the two records and their gates. -/
instance conflictDecidable (C : Circuit n) : DecidableRel (conflict C).Adj := by
  intro a b
  change Decidable (a ≠ b ∧ ((a.1 = b.1 ∨ ¬ obeys C a b) ∨ (b.1 = a.1 ∨ ¬ obeys C b a)))
  unfold obeys
  infer_instance
/-- The number of independent sets of size `n` in the conflict graph equals
the number of accepting input assignments of the `n`-wire circuit. At least
two wires ensure that each selected record is checked against another one. -/
theorem source_reduction {n : ℕ} (C : Circuit n) (hn : 2 ≤ n) :
    independentSize (conflict C) n = acceptingCount C := by
  exact TreeChildCount.source_reduction C hn
/-- Signed shift followed by `m` steps of negated Euclidean division.
The first entry yields the coefficient for size `m`, the last for size zero. -/
def digitTrace (m e D : ℕ) : List ℤ :=
  (List.range m).scanl (fun x _ => -(x / (2 : ℤ) ^ (m+1))) ((-1 : ℤ) ^ m * 2 ^ e * D)
/-- **One query for circuit counting.** For each topologically numbered
Boolean circuit with `n ≥ 2` wires, take the conflict graph on `m = 8n`
records. Its explicit binary arc relation gives a rooted tree-child
network with leaf children at all reticulations and no undirected triangle.
The network has at most `7(m+m²)` vertices and `m+m²` reticulations.
The digit for size `n` from its single distinct-tree count is the exact
number of accepting inputs. The bounds include the answer and every
intermediate signed integer of the digit scan. -/
theorem circuit_hardness {n : ℕ} (C : Circuit n) (hn : 2 ≤ n) :
    letI := sourceOrder n
    let G := conflict C
    let m := n * 8
    let W := {x // binaryLive (route G) x}
    let R := SourceVertex n ⊕ Item G
    ∃ (E : W → W → Prop) (r : R → W) (p : R → Bool → W) (root : W),
      Structural.BinaryTC E r p root ∧
      (∀ x y, E x y ↔ binaryArc (route G) x.val y.val) ∧
      (∀ i y, E (r i) y → Structural.leaf E y) ∧
      (∀ x y z, ¬ ((E x y ∨ E y x) ∧ (E y z ∨ E z y) ∧ (E z x ∨ E x z))) ∧
      Nat.card W ≤ 7 * (m + m^2) ∧ Fintype.card R ≤ m + m^2 ∧
      Structural.count E r p ≤ 2 ^ (m + m^2) ∧
      (∀ z ∈ digitTrace m G.edgeFinset.card (Structural.count E r p),
        z.natAbs ≤ 2 ^ (m * (m+1))) ∧
      sizeDigit m G.edgeFinset.card (Structural.count E r p) n = acceptingCount C := by
  exact TreeChildCount.circuit_hardness C hn
end
section
variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
/-- Keep only the increasing edge pairs from the full marker set. -/
abbrev EdgeMarker := {j : Item G // G.Adj j.val.1 j.val.2}
/-- One shared marker for each edge and `s` private markers at each vertex. -/
abbrev RegularItem (s : ℕ) := EdgeMarker G ⊕ (V × Fin s)
/-- Shared markers are ordered by their item positions, followed by private markers ordered by owner and padding index. -/
@[instance_reducible] def regularOrder (s : ℕ) : LinearOrder (RegularItem G s) :=
  letI : LinearOrder (EdgeMarker G) := LinearOrder.lift'
    (fun e : EdgeMarker G => indexOf (Item G) e.val)
    (fun _ _ he => Subtype.ext ((indexOf (Item G)).injective he))
  letI : LinearOrder (V × Fin s) := LinearOrder.lift' (@toLex (V × Fin s)) (fun _ _ h => h)
  LinearOrder.lift' (@toLex (RegularItem G s)) (fun _ _ h => h)
/-- Marker ranks in regular graph samples. -/
instance regularIndex (s : ℕ) : Indexed (RegularItem G s) :=
  letI := regularOrder G s
  indexList (Build.vertexList _) (Finset.sort_nodup _ _) (by simp [Build.vertexList])
/-- Component ranks in regular graph samples. -/
instance regularComponentIndex (s : ℕ) : Indexed (V ⊕ RegularItem G s) :=
  letI := regularOrder G s
  letI : LinearOrder (V ⊕ RegularItem G s) :=
    LinearOrder.lift' (@toLex (V ⊕ RegularItem G s)) (fun _ _ h => h)
  indexList (Build.vertexList _) (Finset.sort_nodup _ _) (by simp [Build.vertexList])
/-- Each shared marker chooses one endpoint. Private markers can go to their owner or to their own private component. -/
def regularRoute (s : ℕ) (j : RegularItem G s) (b : Bool) : Option V :=
  Sum.elim (fun e => route G e.val b) (fun p => if b then none else some p.1) j
/-- For a regular graph of positive degree every independent set has at most
half the vertices. This bounds the degree of its independence polynomial. -/
theorem regular_half (d : ℕ) (hd : ∀ v, G.degree v = d) (hp : 0 < d)
    (I : Finset V) (hi : G.IsIndepSet (I : Set V)) :
    I.card ≤ Fintype.card V / 2 := by
  exact TreeChildCount.regular_half G d hd hp I hi
/-- Exact reticulation count after uniform padding, doubled to avoid division. -/
theorem regular_budget (d : ℕ) (hd : ∀ v, G.degree v = d) (s : ℕ) :
    2 * (Fintype.card V + Fintype.card (RegularItem G s)) =
      Fintype.card V * (2 + d + 2*s) := by
  exact TreeChildCount.regular_budget G d hd s
end
section
variable {V : Type*} [Fintype V]
/-- The evaluation point for a graph of degree `d` after adding `s` private markers to every vertex. -/
def samplePoint (d s : ℕ) : ℚ := -(1 / 2 : ℚ) ^ (d + s + 1)
/-- On every positive-degree regular graph, including every cubic graph,
the independent set count is a rational combination of the counts obtained
with zero through half the number of vertices (rounded down) private markers
per vertex. -/
theorem regular_interpolation [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hd : ∀ v, G.degree v = d) (hp : 0 < d) :
    (independentCount G : ℚ) = ∑ s : Fin (Fintype.card V / 2 + 1),
      ((pathCount (regularRoute G s) : ℚ) /
        2 ^ (Fintype.card V + Fintype.card (RegularItem G s))) *
      ∏ j ∈ univ.erase s, (1 - samplePoint d j) / (samplePoint d s - samplePoint d j) := by
  exact TreeChildCount.regular_interpolation G d hd hp
end
section
/-- Underlying undirected adjacency after deleting a vertex. -/
def withoutVertex {X : Type*} (E : X → X → Prop) (z x y : X) : Prop :=
  x ≠ z ∧ y ≠ z ∧ (E x y ∨ E y x)
/-- **One blob, connected source.** In the compressed binary query for
a connected graph, deleting any one vertex leaves every pair of surviving
reticulations joined by an undirected walk. The scaffold order is fixed
by the construction. -/
theorem single_blob {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : ∀ x y, ReflTransGen G.Adj x y) :
    ∀ (z : Extended V (Item G)) (i j : V ⊕ Item G), .inr i ≠ z → .inr j ≠ z →
      ReflTransGen (withoutVertex (binaryArc (route G)) z) (.inr i) (.inr j) := by
  exact TreeChildCount.single_blob G hc
/-- Every circuit query places all its reticulations in one blob in the
sense that no single vertex deletion separates two surviving reticulations. -/
theorem conflict_single_blob {n : ℕ} (C : Circuit n) :
    letI := sourceOrder n
    let G := conflict C
    ∀ (z : Extended (SourceVertex n) (Item G)) (i j : SourceVertex n ⊕ Item G),
      .inr i ≠ z → .inr j ≠ z →
      ReflTransGen (withoutVertex (binaryArc (route G)) z) (.inr i) (.inr j) := by
  exact TreeChildCount.conflict_single_blob C
end
section
/-- Eight three-bit choices at each wire, listed without testing validity. -/
def sourceRecords (n : ℕ) : List (SourceVertex n) :=
  let bits := [false,true]
  List.finRange n ×ˢ (bits ×ˢ (bits ×ˢ bits))
variable {n : ℕ}
/-- Check a single record against one other record from the circuit output index and the first record's wire row alone. -/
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
/-- Exactly `(8n)²` two-row tests construct the adjacency table. Its
entries are indexed without repetition and agree with the conflict graph. -/
theorem source_table (C : Circuit n) :
    (sourceTable C).length = (n*8)^2 ∧
    ((sourceTable C).map Prod.fst).Nodup ∧
    (∀ a b, ((a,b),true) ∈ sourceTable C ↔ (conflict C).Adj a b) := by
  exact TreeChildCount.source_table C
/-- Counting true entries above the diagonal computes the edge count needed to decode the single oracle answer. -/
theorem source_edges (C : Circuit n) :
    sourceEdges C = (conflict C).edgeFinset.card := by
  exact TreeChildCount.source_edges C
end
section
open Structural
/-- Only correct answers on the restricted problem are required. -/
def RestrictedOracle
    (D : ∀ V R : Type, (V → V → Prop) → (R → V) → (R → Bool → V) → ℕ) : Prop :=
  ∀ V R E r p root, BinaryTC E r p root →
    (∀ i y, E (r i) y → leaf E y) →
    (∀ x y z, ¬ ((E x y ∨ E y x) ∧ (E y z ∨ E z y) ∧ (E z x ∨ E x z))) →
    D V R E r p = Structural.count E r p
/-- Reduction for an arbitrary family of verifier circuits. The same query
works for every oracle correct on the promised inputs. The size parameter
is an upper bound on the generated wire count as a function of input length.
The construction works pointwise, even without a uniformity hypothesis. -/
theorem verifier_reduction {X : Type} (length : X → ℕ) (f wires : X → ℕ)
    (C : ∀ x, Circuit (wires x)) (a k : ℕ)
    (lower : ∀ x, 2 ≤ wires x) (upper : ∀ x, wires x ≤ a * (length x + 1)^k)
    (spec : ∀ x, acceptingCount (C x) = f x) (x : X) :
    let n := wires x
    letI := sourceOrder n
    let G := conflict (C x)
    let W := {z // binaryLive (route G) z}
    let R := SourceVertex n ⊕ Item G
    let b := a * (length x + 1)^k * 8
    ∃ (E : W → W → Prop) (r : R → W) (p : R → Bool → W) (root : W),
      BinaryTC E r p root ∧
      (∀ i j, E i j ↔ binaryArc (route G) i.val j.val) ∧
      (∀ i y, E (r i) y → leaf E y) ∧
      (∀ i j l, ¬ ((E i j ∨ E j i) ∧ (E j l ∨ E l j) ∧ (E l i ∨ E i l))) ∧
      Nat.card W ≤ 7 * (b+b^2) ∧ Fintype.card R ≤ b+b^2 ∧
      ∀ D, RestrictedOracle D →
        D W R E r p ≤ 2^(b+b^2) ∧
        sizeDigit (n*8) (sourceEdges (C x)) (D W R E r p) n = f x := by
  exact TreeChildCount.verifier_reduction length f wires C a k lower upper spec x
end
section
open Relation
variable {V R : Type*} (E : V → V → Prop) (r : R → V) (p : R → Bool → V)
/-- Any collection of reticulations whose members remain pairwise connected upon deleting any third vertex has size at most k. -/
def AtLevel (k : ℕ) : Prop :=
  ∀ I : Set R, (∀ i ∈ I, ∀ j ∈ I, ∀ z, r i ≠ z → r j ≠ z →
    ReflTransGen (withoutVertex E z) (r i) (r j)) → Nat.card I ≤ k
/-- There are no cut arcs with a nonterminal head. -/
def Unsplit : Prop := ∀ u v, Bridge E u v → leaf E v
/-- Each row lists a genuine unsplittable network's vertex count, switching
space size and number of distinct displayed families, in this order. -/
def PieceEvidence (k : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  ∃ (X I : Type) (e : X → X → Prop) (f : I → X) (g : I → Bool → X) (a : X),
    BinaryTC e f g a ∧ Unsplit e ∧ AtLevel e f k ∧
    t = (Nat.card X, Nat.card (I → Bool), Structural.count e f g)
/-- An arbitrary finite network at level k can be factored by recursively
cutting bridges. Each resulting piece has at most two to the k switchings.
Total piece sizes, local switchings and vertex visits for exhaustive local
enumeration are bounded independently of any supplied decomposition. -/
theorem decompose {X I : Type} (D : X → X → Prop) (f : I → X) (g : I → Bool → X)
    (a : X) (hd : BinaryTC D f g a) (k : ℕ) (hk : AtLevel D f k) :
    ∃ L : List (ℕ × ℕ × ℕ),
      (∀ t ∈ L, PieceEvidence k t ∧ t.2.1 ≤ 2 ^ k) ∧
      (L.map Prod.fst).sum ≤ 2 * (Nat.card X - 1) ∧
      (L.map (fun t => t.2.1)).sum ≤ (Nat.card X - 1) * 2 ^ k ∧
      (L.map (fun t => t.1 * t.2.1)).sum ≤ 2 * (Nat.card X - 1) * 2 ^ k ∧
      (L.map (fun t => t.2.2)).prod = Structural.count D f g := by
  exact TreeChildCount.Structural.decompose D f g a hd k hk
end
section
variable {V R : Type*} (E : V → V → Prop) (p : R → Bool → V)
/-- Reticulations whose two parents are not joined by an arc in either direction. -/
abbrev Visible := {i : R // ¬ E (p i false) (p i true) ∧ ¬ E (p i true) (p i false)}
/-- On an arbitrary level-one binary tree-child network, a factor of two
is contributed by precisely the reticulations whose parents are nonadjacent.
No supplied block decomposition or cycle normal form is required. -/
theorem level_one {X I : Type*} (D : X → X → Prop) (f : I → X) (g : I → Bool → X)
    (a : X) (hd : BinaryTC D f g a) (hk : AtLevel D f 1) :
    Structural.count D f g = 2 ^ Nat.card (Visible D g) := by
  exact TreeChildCount.Structural.level_one D f g a hd hk
end
end DisplayedTrees
