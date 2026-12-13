"""Build the stand-alone comparison statements from the library."""
from pathlib import Path
import re
root=Path(__file__).resolve().parents[1]
def src(f): return (root/'TreeCount'/(f+'.lean')).read_text(encoding='utf8').split('namespace TreeChildCount\n')[1]
def before(f,term): return src(f).split(term)[0].strip()
def statement(f,n):
 s=src(f)
 i=s.index('theorem '+n+' ')
 start=s.rfind('/--',0,i)
 doc=s[start:i] if start>=0 and s[start:i].count('-/')==1 else '/-- '+n.replace('_',' ')+'. -/\n'
 return doc+s[i:s.index(':= by',i)] + ':= by\n  sorry'
def section(*parts):return 'section\n\n'+'\n\n'.join(parts)+'\n\nend\n\n'
def main():
 s="""module
public import Mathlib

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

"""
 s+=section(before('Basic','end TreeChildCount').replace('\ninstance','\n/-- Decidability of the item test. -/\ninstance'))
 s+=section(before('Graph','omit'), *[('omit [Fintype V] in\n' if n in ['route_distinct','route_private','route_indep'] else '')+statement('Graph',n) for n in ['route_distinct','route_private','item_card_eq','route_deg','route_indep']])
 s+=section(before('Index','theorem itemList_complete'),"""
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
end Build""")
 s+=section(before('Geometry','omit'),statement('Geometry','clusters_eq_iff'))
 s+=section(before('Reach','private def below'),statement('Reach','reach_clusters'))
 s+=section(before('Count','/-- Each attachment'),statement('Count','displayed_eq'),'omit [Indexed ι] [Indexed (V ⊕ ι)]',statement('Algebra','count_eq_weighted_indep'),statement('Algebra','modular_count'))
 s+=before('Recovery','/-- One observation')+'\n\n'+statement('Recovery','one_query')+'\n\n'
 s+=before('Paths','/-- Recovery')+'\n\n'+statement('Paths','path_recovery')+'\n\n'
 s+=statement('Shift','answer_bound')+'\n\n/-- The signed shift'+src('Shift').split('/-- The signed shift')[1].split('/-- The shift decoder')[0].rstrip()+'\n\n'+statement('Shift','shift_recovery')+'\n\n'
 s+=section(before('Digits','variable {V'),statement('Digits','all_sizes'))
 s+=section(before('Deletion','/-- Every retained'),statement('Deletion','retained_subgraph'),statement('Deletion','deletion_clusters'))
 s+=section(before('Order','omit').replace(' (opt : ι → Bool → Option V)',''))
 s+=before('Model','/-- Every nonempty')+'\n\n'+statement('Model','network_valid')+'\n\n'+statement('Model','recover_from_deletions')+'\n\n'
 s+=section(before('Suppression','private theorem paths'),statement('Suppression','suppression'),statement('Suppression','reduced_recovery'))
 def part(f,a,b):
  return (root/'TreeCount'/(f+'.lean')).read_text(encoding='utf8').split(a,1)[1].split(b,1)[0].strip()
 def body(f):return part(f,'namespace TreeChildCount.','end TreeChildCount.').split('\n',1)[1].strip()
 s+=section(before('Binary','end TreeChildCount'),statement('BinaryCount','binary_count'))
 s+=section(before('Predicate','end TreeChildCount'),src('Canonical').split('/-- Flipping')[1].split('private lemma')[0].join(['/-- Flipping','']).strip())
 s+='namespace Structural\n'+section(body('Structural').split('variable (h :')[0],body('Display').split('/-- A rooted')[1].split('variable (r')[0].join(['/-- A rooted','']).strip(),body('Separation').split('/-- Ordinary arcs')[1].split('/-- A split')[0].join(['/-- Ordinary arcs','']).strip())
 s+=section(body('Cut').split('variable (h :')[0].replace('root u v','u v'))
 s+='end Structural\nopen Structural\n'
 s+=section("""variable {V R : Type*} (E : V → V → Prop) (r : R → V) (p : R → Bool → V)
    (root : V) (h : BinaryTC E r p root)
include h
/-- Display by a spanning leaf subdivision is equivalent to switching. -/
theorem display_iff (C : Set (Set V)) :
    (∃ S u, displays E S u C) ↔ ∃ σ, family E r p σ = C := by
  sorry
/-- Pair tests characterize a whole switching fibre. -/
theorem fibre_test (σ τ : R → Bool) : meets (testPair E r p (family E r p τ)) σ ↔
    family E r p σ = family E r p τ := by
  sorry
/-- Count one canonical string for each distinct tree. -/
theorem canonical_switchings [Fintype R] [LinearOrder R] :
    Structural.count E r p = Nat.card {s : R → Bool //
      canonical (testPair E r p (family E r p s)) s} := by
  sorry
/-- Incomparable parents give distinct trees. -/
theorem normal_count [Fintype R] (hn : Normal E p) :
    Structural.count E r p = 2 ^ Fintype.card R := by
  sorry
/-- The same formula holds for a temporal network. -/
theorem temporal_count [Fintype R] {T : Type*} [LinearOrder T] (τ : V → T)
    (ht : Temporal E r τ) : Structural.count E r p = 2 ^ Fintype.card R := by
  sorry
/-- Factor the count at any undirected bridge. -/
theorem bridge_count (u v : V) (cut : Bridge E u v) : Structural.count E r p =
    Nat.card (Set.range (topFamily E r p v)) * Nat.card (Set.range (bottomFamily E r p v)) := by
  sorry""")
 s+=section(body('Complexity').split('theorem plan_cost')[0],'/-- One polynomial'+part('Complexity','/-- One polynomial',':= by').replace('count E','Structural.count E')+' := by\n  sorry')
 s+=section('variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]',statement('Bridge','bridge'),"""/-- Compressed query size. -/
theorem query_size : Nat.card {x // binaryLive (route G) x} ≤
    7 * (Fintype.card V + Fintype.card V ^ 2) := by
  sorry""")
 s+=section(before('Source','end TreeChildCount'),statement('SourceProof','source_reduction'),before('DigitCost','private lemma'),statement('Hardness','circuit_hardness'))
 s+=section(before('SourceRegular','omit').replace('Build.vertexList_nodup Build.vertexList_all','(Finset.sort_nodup _ _) (by simp [Build.vertexList])'),statement('SourceRegular','regular_half'),statement('SourceRegular','regular_budget'))
 s+=section('variable {V : Type*} [Fintype V]',before('SourceInterpolation','private lemma'),statement('SourceInterpolation','regular_interpolation'))
 s+=section(before('BlobColour','namespace Blob'),statement('SingleBlob','single_blob'),statement('SingleBlob','conflict_single_blob'))
 s+=section(before('SourceCost','private lemma'),statement('SourceCost','source_table'),statement('SourceCost','source_edges'))
 s+=section(before('Oracle','/-- Reduction for').replace('count E','Structural.count E'),statement('Oracle','verifier_reduction'))
 s+=section(body('LevelBlock').split('variable (h')[0].replace('(root : V)','').rstrip(),
   ('/-- Each row '+part('Decompose','/-- Each row','/-- An arbitrary')).replace('count e','Structural.count e'),
   ('/-- An arbitrary '+part('Decompose','/-- An arbitrary',':= by')).replace('count D','Structural.count D')+' := by\n  sorry')
 s+=section('variable {V R : Type*} (E : V → V → Prop) (p : R → Bool → V)',
   '/-- Reticulations '+part('TriangleBit','/-- Reticulations','include h'),
   ('/-- On an arbitrary '+part('ActualLevelOne','/-- On an arbitrary',':= by')).replace('count D','Structural.count D')+' := by\n  sorry')
 s=re.sub(r'/-- [^/]*? -/',lambda m: ' '.join(m[0].split()) if len(m[0])<143 else m[0],s)
 s=re.sub(r'[ \t]+\n','\n',s)
 s=re.sub(r'\n{2,}', '\n',s)
 s+='end DisplayedTrees\n'
 imports=sorted({line for p in (root/'TreeCount').glob('*.lean') for line in p.read_text(encoding='utf8').splitlines() if line.startswith('public import Mathlib.')})
 s=s.replace('public import Mathlib','\n'.join(imports))
 (root/'Challenge.lean').write_text(s,encoding='utf8')
if __name__=='__main__': main()
