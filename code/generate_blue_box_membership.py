"""Emit structural membership witnesses in the generated augmented mesh.
The large global certificate is split as before; no finite decision ever
has to normalize the entire mesh to find one marked triangle.
"""
import argparse
import runpy
import sys
import tempfile
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('json', type=Path)
parser.add_argument('--out', type=Path, required=True)
args = parser.parse_args()
with tempfile.TemporaryDirectory() as scratch:
    old = sys.argv
    try:
        sys.argv = ['generate_blue_mesh_lean.py', str(args.json), '--independent-box', '--out', scratch]
        g = runpy.run_path(str(Path(__file__).with_name('generate_blue_mesh_lean.py')))
    finally:
        sys.argv = old
m, root, fs, fmt = g['m'], g['root'], g['fs'], g['fmt']

def memf(n,j):
    if n.small:
        return f'(show {fmt(fs[j])} ∈ fs{n.i} from by decide +kernel)'
    if j in n.left.ids:
        return f'(List.mem_append.mpr (Or.inl {memf(n.left,j)}))'
    return f'(List.mem_append.mpr (Or.inr {memf(n.right,j)}))'

header = '''\nnoncomputable section
namespace KnotGeometry.BlueBoxMeshMembership
open Set PolygonCycle PolygonRealization BlueBoxMeshArcs BlueBoxMeshStrip
open BlueBoxRefinedParameters BlueBoxMeshData PlanarMeshGluing
set_option maxHeartbeats 0
set_option maxRecDepth 100000
'''
rows=[[],[]]
for c,k,vs in m['marked_arcs']:
    rows[c].extend((u,v) for (_,_,u),(_,_,v) in zip(vs,vs[1:]))
modules=[]
decls=[]
for c in range(2):
    for i,(u,v) in enumerate(rows[c]):
        j=next(j for j,f in enumerate(fs) if u in f and v in f)
        decls.append(f'''theorem mark{c}_{i} : ∃ f∈faces,(ids {c} {i}).1∈vertices f ∧ (ids {c} {i}).2∈vertices f :=
  ⟨{fmt(fs[j])}, {memf(root,j)}, by decide +kernel, by decide +kernel⟩''')
for i in range(0,len(decls),16):
    n=f'BlueBoxMeshMembershipBlock{i//16:02}'
    imports=(f'import KnotGeometry.{modules[-1]}\n' if modules else 'import KnotGeometry.BlueBoxMeshData\nimport KnotGeometry.BlueBoxMeshStrip\n')
    (args.out/(n+'.lean')).write_text(imports+header+'\n\n'.join(decls[i:i+16])+'\nend KnotGeometry.BlueBoxMeshMembership\n')
    modules.append(n)
text=f'import KnotGeometry.{modules[-1]}\n'+header
text+='theorem marked_membership (c : Fin 2) (i : Edge (count c)) : ∃ f∈faces,(ids c i).1∈vertices f ∧ (ids c i).2∈vertices f := by\n  fin_cases c\n'
for c in range(2):
    text+='  · fin_cases i\n'
    for i in range(len(rows[c])):
        text+=f'    · exact mark{c}_{i}\n'
text+='\ntheorem strip_membership (f : Face BlueBoxMeshData.V) (hf : f∈stripFaces) : f∈faces := by\n'
text+='  simp only [stripFaces,List.mem_cons,List.mem_nil_iff,or_false] at hf\n  rcases hf with '+'|'.join(['rfl']*8)+'\n'
for band in m['independent_strip']['bands']:
    for j in band:
        text+=f'  · exact {memf(root,j)}\n'
text+='\n#print axioms marked_membership\n#print axioms strip_membership\nend KnotGeometry.BlueBoxMeshMembership\n'
(args.out/'BlueBoxMeshMembership.lean').write_text(text)
modules.append('BlueBoxMeshMembership')
(args.out/'blue_box_membership_modules.txt').write_text('\n'.join(modules)+'\n')
