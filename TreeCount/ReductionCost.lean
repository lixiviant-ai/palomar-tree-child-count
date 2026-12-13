module
public import TreeCount.ConstructionCost
public import TreeCount.Hardness
public import TreeCount.SourceCost

@[expose] public section
namespace TreeChildCount
open Build
set_option synthInstance.maxSize 2048

private theorem reduction_total (m a b c : ℕ)
    (ha : a = m^2) (hb : b ≤ 2200*(m+1)^10) (hc : c = m+1) :
    m + 2*a + b + c ≤ 2205*(m+1)^10 := by
  have h₁ := Nat.pow_le_pow_right (show 0 < m + 1 by omega) (show 1 ≤ 10 by omega)
  rw [pow_one] at h₁
  have h₂ := (Nat.pow_le_pow_left (Nat.le_succ m) 2).trans
    (Nat.pow_le_pow_right (show 0 < m + 1 by omega) (show 2 ≤ 10 by omega))
  omega

private theorem record_enum (n : ℕ) :
    (∀ v, v ∈ sourceRecords n) ∧ (sourceRecords n).length = Fintype.card (SourceVertex n) := by
  constructor
  · rintro ⟨i,a,b,c⟩
    cases a <;> cases b <;> cases c <;> simp [sourceRecords]
  · simp only [sourceRecords,List.length_product,List.length_finRange,List.length_cons,
      List.length_nil,source_card]

/-- Construct one binary tree-child query from the record list of a circuit
with at least two wires. The surviving table addresses correspond bijectively
to network vertices and the Boolean matrix gives the actual arcs. The work
bound charges the record list, adjacency and edge scans, construction loops
and signed scan, with the oracle call excluded. The indicated remainder in
the trace computed with the scanned edge count is the accepting-input count. -/
theorem reduction_cost {n : ℕ} (C : Circuit n) (hn : 2 ≤ n) :
    letI := sourceOrder n
    let G := conflict C
    let m := n * 8
    let J := itemList G (sourceRecords n)
    let A := rows (sourceRecords n) J
    let R := SourceVertex n ⊕ Item G
    let T := tables (route G) (fun j => (indexOf (Item G) j).val)
      (fun u => (indexOf R u).val) A
    let W := {x // binaryLive (route G) x}
    ((sourceTable C).length = m^2 ∧ ((sourceTable C).map Prod.fst).Nodup ∧
      ∀ a b, ((a,b),true) ∈ sourceTable C ↔ G.Adj a b) ∧
    sourceEdges C = G.edgeFinset.card ∧
    A.Nodup ∧ (∀ x, x ∈ A) ∧ A.length ≤ 8 * (m+1)^3 ∧
    ∃ (E : W → W → Prop) (r : R → W) (p : R → Bool → W) (root : W)
      (e : W ≃ {s // T.1 s = true}),
      Structural.BinaryTC E r p root ∧
      (∀ x, Build.decode (e x).val = x.val) ∧
      (∀ x y, E x y ↔ T.2 (e x).val (e y).val = true) ∧
      (∀ i y, E (r i) y → Structural.leaf E y) ∧
      (∀ x y z, ¬ ((E x y ∨ E y x) ∧ (E y z ∨ E z y) ∧ (E z x ∨ E x z))) ∧
      Nat.card W ≤ 7 * (m + m^2) ∧ Fintype.card R ≤ m + m^2 ∧
      let D := Structural.count E r p
      let Z := digitTrace m (sourceEdges C) D
      D ≤ 2 ^ (m + m^2) ∧ Z.length = m+1 ∧
      (∀ z ∈ Z, z.natAbs ≤ 2 ^ (m * (m+1))) ∧
      m + 2*(sourceTable C).length + constructionWork m J.length A + Z.length ≤
        2205*(m+1)^10 ∧
      ∃ h : m-n < Z.length, (Z[m-n] % (2 : ℤ) ^ (m+1)).toNat = acceptingCount C := by
  let _ := sourceOrder n
  let G := conflict C
  let m := n*8
  let J := itemList G (sourceRecords n)
  let A := rows (sourceRecords n) J
  let R := SourceVertex n ⊕ Item G
  let T := tables (route G) (fun j => (indexOf (Item G) j).val)
    (fun u => (indexOf R u).val) A
  let W := {x // binaryLive (route G) x}
  let Q := {s // T.1 s = true}
  obtain ⟨hL,hN⟩ := record_enum n
  obtain ⟨hna,haa,hcov,hl,he,hsize,_,hw⟩ := construct_query G _ hL hN
  rw [source_card] at hsize hw
  obtain ⟨E,r,p,root,hb,ha,hleaf,ht,hs,hr,hd,hz,hout⟩ := circuit_hardness C hn
  let f : Q → W := fun s => ⟨Build.decode s.val,(hl _).mp s.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      exact Subtype.ext (decode_injective (congrArg Subtype.val h))
    · intro x
      obtain ⟨s,⟨_,h⟩,_⟩ := hcov _ x.property
      have hv : binaryLive (route G) (Build.decode s) := h.symm ▸ x.property
      exact ⟨⟨s,(hl _).mpr hv⟩,Subtype.ext h⟩
  let e := (Equiv.ofBijective f hf).symm
  have hv (x : W) : Build.decode (e x).val = x.val := congrArg Subtype.val (e.symm_apply_apply x)
  have hEdge : sourceEdges C = G.edgeFinset.card := source_edges C
  refine ⟨source_table C,hEdge,hna,haa,hsize,E,r,p,root,e,hb,hv,?_,hleaf,ht,hs,hr,?_⟩
  · intro x y
    have hab := he (e x).val (e y).val
    rw [hv,hv] at hab
    exact (ha x y).trans hab.symm
  · let D := Structural.count E r p
    obtain ⟨hlen,hscan⟩ := digit_scan m (sourceEdges C) D
    have hidx : m-n < (digitTrace m (sourceEdges C) D).length := by rw [hlen]; omega
    refine ⟨hd,hlen,?_,reduction_total m _ _ _ (source_table C).1 hw hlen,hidx,?_⟩
    · rw [hEdge]
      exact hz
    · refine (hscan n (by unfold m; omega) hidx).trans ?_
      rw [hEdge]
      exact hout

end TreeChildCount
