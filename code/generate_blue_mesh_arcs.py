"""Emit exact Lean marked-subarc certificates for the shared mesh hierarchy.

Run after generate_blue_mesh_lean.py, with the same input JSON and output
module directory. No generated arithmetic assertion is trusted by Lean.
"""
import argparse
import json
import re
import runpy
import sys
import tempfile
from pathlib import Path
from fractions import Fraction as Q

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('json', type=Path)
parser.add_argument('--out', type=Path, required=True)
args = parser.parse_args()
G = args.out
with tempfile.TemporaryDirectory() as scratch:
    original_argv = sys.argv
    try:
        sys.argv = ['generate_blue_mesh_lean.py', str(args.json), '--out', scratch]
        g = runpy.run_path(str(Path(__file__).with_name('generate_blue_mesh_lean.py')))
    finally:
        sys.argv = original_argv
m, root, fs, fmt = g['m'], g['root'], g['fs'], g['fmt']
s = (G / 'BlueSpliceGraphMatching.lean').read_text()
mt = {x: json.loads(re.search('def ' + x + r' : List ℕ := (\[.*?\])', s).group(1))
      for x in ('spliceBlackTimes', 'spliceRedTimes', 'panelBlackTimes', 'panelRedTimes')}

def rat(x):
    return str(x.numerator) if x.denominator == 1 else f'({x.numerator}/{x.denominator})'

def oldtimes(ts, k, a, b):
    lo = ts[k]; d = ts[k+1] - lo
    v = Q(lo) + d*a; w = Q(lo) + d*b; j = int(v); u = v-j; v = w-j
    assert 0 <= u <= v <= 1 and j < ts[-1]
    return j, rat(u), rat(v)

def memf(n, j):
    if n.small:
        return f'(show {fmt(fs[j])} ∈ fs{n.i} from by decide +kernel)'
    if j in n.left.ids:
        return f'(List.mem_append.mpr (Or.inl {memf(n.left,j)}))'
    return f'(List.mem_append.mpr (Or.inr {memf(n.right,j)}))'

def sproof(c, k, a, b, u, v):
    j, x0, x1 = oldtimes(mt[('spliceBlackTimes','spliceRedTimes')[c]], k, a, b)
    l, y0, y1 = oldtimes(mt[('panelBlackTimes','panelRedTimes')[c]], k, a, b)
    f = next(i for i,f in enumerate(fs) if u in f and v in f)
    a,b = rat(a),rat(b); checks = ' '.join(['(by decide +kernel)']*10)
    return f'  subarc H hH {c} {k} {j} {l} {a} {b} {x0} {x1} {y0} {y1} {checks} {u} {v}\n    ⟨{fmt(fs[f])}, {memf(root,f)}, by decide +kernel, by decide +kernel⟩\n    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)'

def header(prev):
    return f'import KnotGeometry.{prev}\n\nnoncomputable section\nnamespace KnotGeometry.BlueMeshArc\nopen PolygonCycle PolygonRealization BlueMeshData PlanarMeshGluing PlanarMeshArcCoverage\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n'

arcs = m['marked_arcs']; decls = []
for c,k,vs in arcs:
    pre=[];parts=[]
    for z,((a,u),(b,v)) in enumerate(zip(vs,vs[1:])):
        a,b=Q(a),Q(b);name=f'part{c}_{k}_{z}';parts.append(name)
        pre.append(f'theorem {name} (H : R2 → R2) (hH : EdgeMap H) :\n    HoldsOn (ArcMatch H {c} {k}) (rationalTime {rat(a)} (by decide +kernel)) (rationalTime {rat(b)} (by decide +kernel)) :=\n'+sproof(c,k,a,b,u,v))
    term=f'({parts[0]} H hH)'
    for p in parts[1:]:term=f'(append_interval {term} ({p} H hH))'
    pre.append(f'theorem arc{c}_{k} (H : R2 → R2) (hH : EdgeMap H) : ∀ t,ArcMatch H {c} {k} t := by\n  apply full_rational_interval\n  exact {term}')
    decls.append('\n\n'.join(pre))
print('arcs',len(decls),'subarcs',sum(len(x[2])-1 for x in arcs))
modules=[]
for i in range(0,len(decls),4):
    mod=f'BlueMeshArcBlock{i//4:02}'
    (G/(mod+'.lean')).write_text(header('BlueMeshArcBase' if i==0 else f'BlueMeshArcBlock{i//4-1:02}')+'\n\n'.join(decls[i:i+4])+'\nend KnotGeometry.BlueMeshArc\n')
    modules.append(mod)
text = f'''import KnotGeometry.{modules[-1]}

noncomputable section
namespace KnotGeometry.BlueMeshArc
open PolygonCycle PolygonRealization BlueSpliceGraphMatching
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem all_arcs (H : R2 → R2) (hH : EdgeMap H) (c : Fin 2) (i : Edge (count c)) (t : Time) : ArcMatch H c i t := by
  fin_cases c
'''
for c, ts in enumerate((mt['spliceBlackTimes'],mt['spliceRedTimes'])):
    text += '  · fin_cases i\n'
    for k in range(len(ts)-1):
        text += f'    · exact arc{c}_{k} H hH t\n'
text += '#print axioms all_arcs\nend KnotGeometry.BlueMeshArc\n'
(G/'BlueMeshArcAll.lean').write_text(text)
modules.append('BlueMeshArcAll')
(G/'blue_mesh_arc_modules.txt').write_text('\n'.join(modules)+'\n')
