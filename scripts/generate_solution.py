"""Fill the Challenge with applications of checked library theorems."""
from pathlib import Path
import re,json
root=Path(__file__).resolve().parents[1]
s=(root/'Challenge.lean').read_text(encoding='utf8')
s=re.sub(r'(?:public import Mathlib[^\n]*\n)+','public import TreeCount\n',s)
args=dict(route_distinct='G j',route_private='G v',item_card_eq='G',route_deg='G v',route_indep='G I',
 clusters_eq_iff='opt h η ξ b c',reach_clusters='opt η b',displayed_eq='opt h',
 count_eq_weighted_indep='opt',modular_count='opt hdeg',one_query='G',path_recovery='G',answer_bound='G',shift_recovery='G',all_sizes='G k hk',
 retained_subgraph='opt η b (x := x) (y := y)',deletion_clusters='opt η b',
 network_valid='G',recover_from_deletions='G',suppression='opt η b',reduced_recovery='G')
args.update({"binary_count":"opt","display_iff":"E r p root h C","fibre_test":"E r p root h σ τ","canonical_switchings":"E r p root h","normal_count":"E r p root h hn","temporal_count":"E r p root h τ ht","bridge_count":"E r p root u v h cut","table_membership":"V R","bridge":"G","query_size":"G","source_reduction":"C hn","circuit_hardness":"C hn","regular_half":"G d hd hp I hi","regular_budget":"G d hd s","regular_interpolation":"G d hd hp","single_blob":"G hc","conflict_single_blob":"C","source_table":"C","source_edges":"C","verifier_reduction":"length f wires C a k lower upper spec x","decompose":"D f g a hd k hk","level_one":"D f g a hd hk"})
names=[]
def fill(m):
 n=m[2]
 names.append('DisplayedTrees.'+n)
 lets=''
 if n in ('clusters_eq_iff','reach_clusters','displayed_eq','retained_subgraph','deletion_clusters','suppression','binary_count'):
  lets='  let _ : TreeChildCount.Indexed ι := ⟨indexOf ι⟩\n  let _ : TreeChildCount.Indexed (V ⊕ ι) := ⟨indexOf (V ⊕ ι)⟩\n'
 prefix='Structural.' if n in ('display_iff','fibre_test','canonical_switchings','normal_count','temporal_count','bridge_count','decompose','level_one') else 'Machine.' if n=='table_membership' else ''
 return m[1]+lets+'  exact TreeChildCount.'+prefix+n+' '+args[n]+'\n'
s=re.sub(r'^(theorem (\w+) .*?:= by\n)  sorry\n',fill,s,flags=re.M|re.S)
assert len(names)==len(args)
(root/'Solution.lean').write_text(s,encoding='utf8')
(root/'comparator.json').write_text(json.dumps(dict(challenge_module='Challenge',solution_module='Solution',theorem_names=names,permitted_axioms=['propext','Quot.sound','Classical.choice']),indent=2)+'\n',encoding='utf8')
