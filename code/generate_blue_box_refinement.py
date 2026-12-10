"""Generate rational subdivisions from the independent-box mesh JSON.
The emitted arithmetic checks are all checked by the Lean kernel.
"""
import argparse
import json
import re
from fractions import Fraction as Q
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('json', type=Path)
parser.add_argument('--out', type=Path, required=True)
args = parser.parse_args()
m = json.loads(args.json.read_text())
assert 'independent_strip' in m
out = args.out
s = (out / 'BlueSpliceGraphMatching.lean').read_text()
mt = {x: json.loads(re.search('def ' + x + r' : List ℕ := (\[.*?\])', s).group(1))
      for x in ('spliceBlackTimes', 'spliceRedTimes', 'panelBlackTimes', 'panelRedTimes')}

def rat(x):
    x = Q(x)
    return str(x.numerator) if x.denominator == 1 else f'({x.numerator}/{x.denominator})'

def leanlist(xs):
    return '[' + ','.join(xs) + ']'

rows = [[[], []], [[], []]]
ids = [[], []]
for c, k, vs in m['marked_arcs']:
    for (a, x, u), (b, y, v) in zip(vs, vs[1:]):
        ids[c].append((u, v))
        for side, (lo, hi) in enumerate(((a, b), (x, y))):
            ts = mt[('spliceBlackTimes', 'spliceRedTimes', 'panelBlackTimes', 'panelRedTimes')[2*side+c]]
            p, q = (Q(ts[k]) + (ts[k+1]-ts[k])*Q(t) for t in (lo, hi))
            j = int(p)
            assert 0 <= p-j < q-j <= 1
            rows[side][c].append((j, p-j, q-j))
for c in range(2):
    assert all(v == w for (_, v), (w, _) in zip(ids[c], ids[c][1:]+ids[c][:1]))
    for side in range(2):
        rr = rows[side][c]
        assert rr[0][0]+rr[0][1] == 0
        assert all(j+hi == l+lo for (j, _, hi), (l, lo, _) in zip(rr, rr[1:]))

text = '''import KnotGeometry.RationalPolygonRefinement
import KnotGeometry.BlueSpliceGraphMatching

/-! Generated actual source/target rational refinements of the
independent-box marked graph. -/
noncomputable section
namespace KnotGeometry.BlueBoxRefinedParameters
open Set PolygonCycle PolygonRealization RationalPolygonRefinement
open Figure2Realizations BlueSpliceData MarkedProjectionMatching
set_option maxHeartbeats 0
set_option maxRecDepth 100000

'''
text += f'def count (c : Fin 2) : ℕ := if c.val=0 then {len(ids[0])-1} else {len(ids[1])-1}\n\n'
for side, name, L in ((0, 'source', 'splice'), (1, 'target', 'panelB')):
    for c, comp in enumerate(('Black', 'Red')):
        rr = rows[side][c]
        n = len(rr)-1
        ns = name+comp
        P = f'({L}.get ⟨{c},by decide⟩)'
        ts = [j+a for j,a,b in rr]+[rr[-1][0]+rr[-1][2]]
        text += f'def {ns}Times : List ℚ := {leanlist(map(rat,ts))}\n'
        text += f'def {ns}Rows : List (Row {P}) := {leanlist(f"⟨{j},{rat(a)},{rat(b)}⟩" for j,a,b in rr)}\n'
        text += f'''def {ns} : Data {P} {n} where
  t i := {ns}Times.getD i 0
  row i := {ns}Rows.getD i.val ⟨0,0,0⟩
  first := by decide +kernel
  last := by decide +kernel
  strict := by decide +kernel
  bounds := by decide +kernel
  start := by decide +kernel
  finish := by decide +kernel

'''
    text += f'''def {name} (c : Component {L}) : Data ({L}.get c) (count c) :=
  Fin.cases {name}Black (fun j => Fin.cases {name}Red (fun k => Fin.elim0 k) j) c

'''
text += '''abbrev K := Σ c : Fin 2,Domain (count c)
def A : K ≃ₜ Parameter splice := param splice count source
def B : K ≃ₜ Parameter panelB := param panelB count target

'''
for c, comp in enumerate(('Black','Red')):
    target_times = {j+a:i for i,(j,a,b) in enumerate(rows[1][c])}
    target_n = mt[('panelBlackTimes','panelRedTimes')[c]][-1]
    a_ix, b_ix = [], []
    for j in range(target_n):
        i = target_times.get(Q(j),0)
        k, a, _ = rows[0][c][i]
        a_ix.append(k)
        b_ix.append(i)
    text += f'def cross{comp}Ref : List (Edge {len(ids[c])-1}) := {leanlist(map(str,b_ix))}\n'
    text += f'def cross{comp}Source : List (Edge (splice.get ⟨{c},by decide⟩).n) := {leanlist(map(str,a_ix))}\n'
    text += f'''theorem cross{comp}Certificate : ∀ j : Edge (panelB.get ⟨{c},by decide⟩).n,
    ((panelB.get ⟨{c},by decide⟩).at j).visit=0 ∨
    let i := cross{comp}Ref.getD j.val 0
    let l := cross{comp}Source.getD j.val 0
    target{comp}.t i.val=j.val ∧ source{comp}.t i.val=l.val ∧
      ((splice.get ⟨{c},by decide⟩).at l).z=2*((panelB.get ⟨{c},by decide⟩).at j).z := by decide +kernel

'''
text += '''#print axioms A
#print axioms B
#print axioms crossBlackCertificate
#print axioms crossRedCertificate
end KnotGeometry.BlueBoxRefinedParameters
'''
(out/'BlueBoxRefinedParameters.lean').write_text(text)
text = '''import KnotGeometry.BlueBoxRefinedParameters
import KnotGeometry.BlueBoxMeshLabels
namespace KnotGeometry.BlueBoxRefinedEdges
open PolygonCycle BlueBoxRefinedParameters BlueBoxMeshData
'''
for c, comp in enumerate(('Black','Red')):
    text += f'def {comp.lower()}Edges : List (V×V) := {leanlist(f"({u},{v})" for u,v in ids[c])}\n'
text += '''def edge (c : Fin 2) : Edge (count c) → V×V :=
  Fin.cases (fun i => blackEdges.getD i.val (0,0)) (fun j => Fin.cases (fun i => redEdges.getD i.val (0,0)) (fun k => Fin.elim0 k) j) c
end KnotGeometry.BlueBoxRefinedEdges
'''
(out/'BlueBoxRefinedEdges.lean').write_text(text)
