module
public import TreeCount.ConstructionProof

@[expose] public section
namespace TreeChildCount.Build
set_option synthInstance.maxSize 512

/-- Loop budget with each intermediate table stored once. Charge ordered
pairs, two parent positions per index, temporary rows, and per matrix cell
eight fixed tests plus the successor and intervening-index scans. The last
three terms charge the child-pair scan, Warshall updates and join scan.
A test or update is a bounded collection of table operations. -/
def constructionWork {α : Type*} (m c : ℕ) (L : List α) : ℕ :=
  let u := m + c
  let n := L.length
  m ^ 2 + 2 * u + n + n ^ 2 * (8 + u + u ^ 2) +
    n ^ 3 + (warshallUpdates L).length + n ^ 3

private theorem work_le {α : Type*} {m c : ℕ} (L : List α)
    (hc : c ≤ m ^ 2) (hn : L.length ≤ 8 * (m+1)^3) :
    constructionWork m c L ≤ 2200 * (m+1)^10 := by
  let t := m+1
  have ht : 0 < t := by unfold t; omega
  have hu : m+c ≤ t ^ 2 := by
    unfold t
    rw [show (m+1)^2 = m^2 + 2*m + 1 by ring]
    omega
  have h₀ : m ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left (by unfold t; omega) _
  have h₁ : 1 ≤ t ^ 4 := Nat.one_le_pow _ _ ht
  have h₂ : t ^ 2 ≤ t ^ 4 := Nat.pow_le_pow_right ht (by omega)
  have h₃ : (m+c) ^ 2 ≤ t ^ 4 := by
    rw [show t^4 = (t^2)^2 by ring]
    exact Nat.pow_le_pow_left hu 2
  have h₄ : L.length ^ 2 * (8 + (m+c) + (m+c)^2) ≤ 640 * t^10 := by
    calc
      _ ≤ (8*t^3)^2 * (10*t^4) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hn 2) (by omega)
      _ = _ := by ring
  have h₅ : L.length ^ 3 ≤ 512 * t^9 := by
    calc
      _ ≤ (8*t^3)^3 := Nat.pow_le_pow_left hn 3
      _ = _ := by ring
  have h₆ := Nat.pow_le_pow_right ht (show 9 ≤ 10 by omega)
  have h₇ := Nat.pow_le_pow_right ht (show 2 ≤ 10 by omega)
  have h₈ := Nat.pow_le_pow_right ht (show 3 ≤ 10 by omega)
  have hw : (warshallUpdates L).length = L.length ^ 3 := by
    rw [warshallUpdates,List.length_product,List.length_reverse,List.length_product]
    ring
  change L.length ≤ 8*t^3 at hn
  unfold constructionWork
  change m^2 + 2*(m+c) + L.length + L.length^2*(8+(m+c)+(m+c)^2) +
    L.length^3 + (warshallUpdates L).length + L.length^3 ≤ 2200*t^10
  omega

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem listing {A : Type*} [Fintype A] [DecidableEq A]
    (L : List A) (h : ∀ a, a ∈ L) :
    L.Nodup ↔ L.length = Fintype.card A := by
  have hL : L.toFinset = Finset.univ := Finset.ext fun a => by simp [h]
  rw [← Finset.card_univ,← hL,eq_comm]
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (L : Multiset A))).symm

private theorem list_length (L : List V) (hl : ∀ v, v ∈ L) (hlen : L.length = Fintype.card V) :
    (itemList G L).length = Fintype.card (Item G) := by
  apply (listing _ (itemList_complete G L hl)).mp
  have hn := (listing L hl).mpr hlen
  exact itemList_nodup G hn

private theorem row_bound (L : List V) (hl : ∀ v, v ∈ L) (hlen : L.length = Fintype.card V) :
    let A := rows L (itemList G L)
    A.Nodup ∧ A.length ≤ 8 * (Fintype.card V + 1)^3 := by
  classical
  have h := list_length G L hl hlen
  have he : (rows L (itemList G L)).length =
      5*(Fintype.card V + Fintype.card (Item G)) +
        Fintype.card V * (Fintype.card (Item G)+1) := by
    have hprod : (L.product (List.finRange (Fintype.card (Item G)+1))).length =
        L.length * (List.finRange (Fintype.card (Item G)+1)).length :=
      List.length_product _ _
    simp only [rows,List.length_append,List.length_map,hprod,List.length_finRange,
      h,hlen]
    ring
  constructor
  · apply (listing _ (rows_complete _ _ hl (itemList_complete G L hl))).mpr
    rw [he]
    simp only [Slot,Label,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring
  · rw [he]
    have h₁ := item_card_le G
    have h₂ := Nat.mul_le_mul_left (Fintype.card V) (Nat.add_le_add_right h₁ 1)
    have eq (n : ℕ) : 8*(n+1)^3 = 8*n^3+24*n^2+24*n+8 := by ring
    have eq' (n : ℕ) : n*(n^2+1) = n^3+n := by ring
    rw [eq]
    rw [eq'] at h₂
    omega


/-- Scanning a complete vertex list without repeats constructs the binary
query in the fixed enumeration order. Each temporary slot appears once.
The tables describe exactly the live binary vertices and arcs, including
all surviving vertices. There are at most 8(m+1)³ temporary rows,
7(m+m²) output vertices and 2200(m+1)¹⁰ budgeted loop iterations. -/
theorem construct_query (L : List V) (hl : ∀ v, v ∈ L) (hlen : L.length = Fintype.card V) :
    let m := Fintype.card V
    let J := itemList G L
    let A := rows L J
    let T := tables (route G) (fun j => (indexOf (Item G) j).val)
      (fun u => (indexOf (V ⊕ Item G) u).val) A
    A.Nodup ∧ (∀ x, x ∈ A) ∧
    (∀ y, binaryLive (route G) y → ∃! x, x ∈ A ∧ decode x = y) ∧
    (∀ x, T.1 x = true ↔ binaryLive (route G) (decode x)) ∧
    (∀ x y, T.2 x y = true ↔ binaryArc (route G) (decode x) (decode y)) ∧
    A.length ≤ 8 * (m+1)^3 ∧
    Nat.card {x // binaryLive (route G) x} ≤ 7 * (m + m^2) ∧
    constructionWork m J.length A ≤ 2200 * (m+1)^10 := by
  have hA := rows_complete _ _ hl (itemList_complete G L hl)
  have hB := row_bound G L hl hlen
  obtain ⟨hV,hE⟩ := table_correct (route G) _ hA
  refine ⟨hB.1,hA,?_,hV,hE,hB.2,query_size G,work_le _ ?_ hB.2⟩
  · intro y hy
    obtain ⟨x,hx⟩ := covers (route G) y hy.1
    exact ⟨x,⟨hA x,hx⟩,fun _ h => decode_injective (h.2.trans hx.symm)⟩
  · exact (list_length G L hl hlen).le.trans (item_card_le G)

end TreeChildCount.Build
