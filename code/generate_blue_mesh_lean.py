"""Deterministic emission of small Lean certificates from exact mesh JSON.
The output makes no assertions trusted by Lean: all finite checks use decide +kernel.
"""
import argparse, json, math
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
from functools import lru_cache
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('json',type=Path);parser.add_argument('--out',type=Path,required=True)
parser.add_argument('--independent-box',action='store_true')
args=parser.parse_args();m=json.loads(args.json.read_text());fs=m['triangles']; nv=len(m['source']); L=m['square_side']; corner=m['corners']; out=args.out;out.mkdir(parents=True,exist_ok=True)
if args.independent_box:
 import tempfile
 scratch=tempfile.TemporaryDirectory(); out=Path(scratch.name)
assert (nv,len(fs)) == ((560,1114) if args.independent_box else (550,1094)) and L==250
assert args.independent_box == ('independent_strip' in m)
qs=[[tuple(map(Q,p)) for p in m[side]] for side in ('source','target')]
den=[math.lcm(*(x.denominator for p in side for x in p)) for side in qs]
ps=[[tuple(int(x*d) for x in p) for p in side] for side,d in zip(qs,den)]
assert all(Q(x,d)==q for side,zs,d in zip(qs,ps,den) for p,z in zip(side,zs) for q,x in zip(p,z))
bs=[[(min(p[j][0] for j in f),max(p[j][0] for j in f),min(p[j][1] for j in f),max(p[j][1] for j in f)) for f in fs] for p in ps]
def bb(side,ids):
 b=bs[side];return (min(b[i][0] for i in ids),max(b[i][1] for i in ids),min(b[i][2] for i in ids),max(b[i][3] for i in ids))
nodes=[]
class Node:
 def __init__(self,ids):
  self.boxes=[bb(s,ids) for s in range(2)];self.ids=ids;self.left=self.right=None
  if len(ids)>1:
   def score(t):
    s,a=t; ii=sorted(ids,key=lambda i:(bs[s][i][a]+bs[s][i][a+1],i)); k=len(ii)//2
    B=[(bb(side,ii[:k]),bb(side,ii[k:])) for side in range(2)]
    return sum(Q((x[1]-x[0])*(x[3]-x[2])+(y[1]-y[0])*(y[3]-y[2]),den[s]**2) for s,(x,y) in enumerate(B))
   s,a=min([(s,a) for s in range(2) for a in (0,2)],key=score);ii=sorted(ids,key=lambda i:(bs[s][i][a]+bs[s][i][a+1],i));k=len(ii)//2
   self.left=Node(ii[:k]);self.right=Node(ii[k:]);self.ids=self.left.ids+self.right.ids
  self.i=len(nodes);nodes.append(self)
 @property
 def small(self):return len(self.ids)<=16
 @property
 def kids(self):return [] if self.left is None else [self.left,self.right]
root=Node(list(range(len(fs))))
coarse=[]
def visit(n):
 if not n.small:
  visit(n.left);visit(n.right)
 coarse.append(n)
visit(root)
fmt=lambda p:'('+','.join(map(str,p))+')'
box=lambda b:'⟨'+','.join(map(str,b))+'⟩'
ls=lambda xs:'['+','.join(xs)+']'
res={}
for n in coarse:
 E=Counter((a,b) for i in n.ids for a,b in zip(fs[i],fs[i][1:]+fs[i][:1])); E=E-Counter({(b,a):k for (a,b),k in E.items()});res[n.i]=sorted(E.elements())
outer=list(zip(corner,corner[1:]+corner[:1]));assert Counter(res[root.i])==Counter(outer);res[root.i]=outer
head='''set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
'''
modules=[]
s=['import KnotGeometry.PlanarMeshIntegerCertificate',head,'namespace KnotGeometry.BlueMeshData','open PlanarMeshGluing PlanarMeshIntegerCertificate',f'abbrev V := Fin {nv}',f'def edgeKey (e : V×V) : Nat := e.1.val*{nv}+e.2.val']
(out/'BlueMeshLabels.lean').write_text('\n\n'.join(s+['end KnotGeometry.BlueMeshData'])+'\n');modules.append('BlueMeshLabels')
s=[]
for idx,n in enumerate(coarse):
 i=n.i;bl=ls(map(fmt,res[i]));s.append(f'def bd{i} : List (V×V) := {bl}')
 if n.small:
  s.append(f'def fs{i} : List (Face V) := {ls(fmt(fs[j]) for j in n.ids)}')
  s.append(f'theorem bal{i} : EdgeBalance (labelMeshEdges fs{i}) bd{i} := by\n  apply perm_of_radix_eq edgeKey 19\n  decide +kernel')
 else:
  l,r=n.left.i,n.right.i;s.append(f'def fs{i} : List (Face V) := fs{l} ++ fs{r}')
  s.append(f'theorem bal{i} : EdgeBalance (labelMeshEdges fs{i}) bd{i} := by\n  exact meshBalance_merge _ _ _ _ _ bal{l} bal{r} (by apply perm_of_radix_eq edgeKey 19; decide +kernel)')
 if (idx+1)%12==0 or idx+1==len(coarse):
  name=f'BlueMeshBalance{len(modules)-1:02}'
  hdr=[f'import KnotGeometry.{modules[-1]}',head,'namespace KnotGeometry.BlueMeshData','open PlanarMeshGluing PlanarMeshIntegerCertificate']
  (out/(name+'.lean')).write_text('\n\n'.join(hdr+s+['end KnotGeometry.BlueMeshData'])+'\n');modules.append(name);s=[]
s=[f'import KnotGeometry.{modules[-1]}',head,'namespace KnotGeometry.BlueMeshData','open PlanarMeshGluing PlanarMeshIntegerCertificate']
s += [f'def faces : List (Face V) := fs{root.i}',f'def boundary : List (V×V) := corners {" ".join(map(str,corner))}',f'theorem balance : EdgeBalance (labelMeshEdges faces) boundary := bal{root.i}', '#print axioms balance','end KnotGeometry.BlueMeshData']
(out/'BlueMeshData.lean').write_text('\n\n'.join(s)+'\n');modules.append('BlueMeshData')
# Coordinates are a balanced decision tree, not repeated traversal of a 550-entry list.
def pointfun(side,lo,hi):
 if hi-lo==1:return fmt(ps[side][lo])
 mid=(hi+lo)//2
 return f'if v.val<{mid} then ({pointfun(side,lo,mid)}) else ({pointfun(side,mid,hi)})'
def form(n,side):
 b=box(n.boxes[side]);p=ps[side]
 if not n.kids:
  f=fs[n.ids[0]];return f'.leaf {b} ⟨{fmt(f)},{fmt(tuple(fmt(p[j]) for j in f))}⟩'
 return f'.branch {b} ({form(n.left,side)}) ({form(n.right,side)})'
def gap(a,b,side):
 a,b=a.boxes[side],b.boxes[side];return a[1]<b[0] or b[1]<a[0] or a[3]<b[2] or b[3]<a[2]
@lru_cache(None)
def cost(a,b,side):
 if gap(a,b,side):return 1
 if not a.kids and not b.kids:return 10
 return 1+sum(cost(x,y,side) for x in (a.kids or [a]) for y in (b.kids or [b]))
# Cross-check only a bounded chunk at a time; split cross propositions
# through the sound structural left/right rules, never omit a pair.
for side,name in enumerate(('Source','Target')):
 ns=f'KnotGeometry.BlueMesh{name}'
 s=['import KnotGeometry.BlueMeshData',head,f'namespace {ns}','open BlueMeshData PlanarMeshGluing PlanarMeshInteger PlanarMeshIntegerCertificate',f'def denominator : ℤ := {den[side]}',f'def p (v : V) : ZPoint := {pointfun(side,0,nv)}']
 mod=f'BlueMesh{name}Points'
 (out/(mod+'.lean')).write_text('\n\n'.join(s+['end '+ns])+'\n');modules.append(mod);s=[]
 for idx,n in enumerate(coarse):
  i=n.i
  if n.small:
   s.append(f'def t{i} : PlanarMeshInteger.Tree V := {form(n,side)}')
   s.append(f'theorem wf{i} : checkTree p t{i}=true := by decide +kernel')
   s.append(f'theorem dt{i} : t{i}.rows.all rowDetCheck=true := by decide +kernel')
   s.append(f'theorem fe{i} : t{i}.faces=fs{i} := rfl')
  else:
   l,r=n.left.i,n.right.i;s.append(f'def t{i} : PlanarMeshInteger.Tree V := .branch {box(n.boxes[side])} t{l} t{r}')
   s.append(f'theorem wf{i} : checkTree p t{i}=true := tree_branch_check p _ _ _ (by decide +kernel) wf{l} wf{r}')
   s.append(f'theorem dt{i} : t{i}.rows.all rowDetCheck=true := rowDet_branch _ _ _ dt{l} dt{r}')
   s.append(f'theorem fe{i} : t{i}.faces=fs{i} := by change (t{l}.rows++t{r}.rows).map Row.face=fs{l}++fs{r}; rw [List.map_append]; exact congrArg₂ List.append fe{l} fe{r}')
  if (idx+1)%12==0 or idx+1==len(coarse):
   mod=f'BlueMesh{name}Tree{idx//12:02}'
   hdr=[f'import KnotGeometry.{modules[-1]}',head,f'namespace {ns}','open BlueMeshData PlanarMeshGluing PlanarMeshInteger PlanarMeshIntegerCertificate']
   (out/(mod+'.lean')).write_text('\n\n'.join(hdr+s+['end '+ns])+'\n');modules.append(mod);s=[]
 s=[f'import KnotGeometry.{modules[-1]}',head,f'namespace {ns}','open BlueMeshData PlanarMeshGluing PlanarMeshInteger PlanarMeshIntegerCertificate']
 s.append(f'theorem bounds : ∀ v : V,0≤(p v).1 ∧ (p v).1≤{L}*denominator ∧ 0≤(p v).2 ∧ (p v).2≤{L}*denominator := by decide +kernel')
 s.append(f'theorem corner_check : p {corner[0]}=(0,0) ∧ p {corner[1]}=({L}*denominator,0) ∧ p {corner[2]}=({L}*denominator,{L}*denominator) ∧ p {corner[3]}=(0,{L}*denominator) := by decide +kernel')
 s.append(f'theorem interior_check : ∀ v : V, v≠{corner[0]} → v≠{corner[1]} → v≠{corner[2]} → v≠{corner[3]} → 0<(p v).1 ∧ (p v).1<{L}*denominator ∧ 0<(p v).2 ∧ (p v).2<{L}*denominator := by decide +kernel')
 s += [f'#print axioms wf{root.i}',f'#print axioms dt{root.i}','#print axioms bounds','end '+ns]
 (out/f'BlueMesh{name}Tree.lean').write_text('\n\n'.join(s)+'\n');modules.append(f'BlueMesh{name}Tree')
 # proof chunks of 30 check declarations; each module imports the previous one.
 decl=[];counter=0
 @lru_cache(None)
 def cp(a,b):
  global counter
  ident=f'cross{a.i}_{b.i}'
  if cost(a,b,side)<=700 or (a.small and b.small):
   body=f'crossCheck_sound p 24 t{a.i} t{b.i} wf{a.i} wf{b.i} (by decide +kernel)'
  elif not a.small and (b.small or len(a.ids)>=len(b.ids)):
   l,r=cp(a.left,b),cp(a.right,b);body=f'cross_left p _ _ _ _ {l} {r}'
  else:
   l,r=cp(a,b.left),cp(a,b.right);body=f'cross_right p _ _ _ _ {l} {r}'
  decl.append(f'theorem {ident} : Cross p t{a.i} t{b.i} := {body}');return ident
 for n in coarse:
  i=n.i
  if n.small:body=cp(n,n)
  else:body=f'separated_branch p _ _ _ sep{n.left.i} sep{n.right.i} {cp(n.left,n.right)}'
  decl.append(f'theorem sep{i} : Separated p t{i} := {body}')
 # One shared proof file initially; split to independent compilations if memory demands.
 chunks=[decl[i:i+30] for i in range(0,len(decl),30)]
 prev=f'BlueMesh{name}Tree'
 for j,chunk in enumerate(chunks):
  mod=f'BlueMesh{name}Sep{j:02}'
  hdr=[f'import KnotGeometry.{prev}',head,f'namespace {ns}','open BlueMeshData PlanarMeshGluing PlanarMeshInteger PlanarMeshIntegerCertificate']
  (out/(mod+'.lean')).write_text('\n\n'.join(hdr+chunk+['end '+ns])+'\n');prev=mod;modules.append(mod)
 s=[f'import KnotGeometry.{prev}',head,f'namespace {ns}','open BlueMeshData PlanarMeshGluing PlanarMeshInteger PlanarMeshIntegerCertificate',f'''theorem meshCertificate : PlanarMeshRational.Certificate {L} faces (actualPoint denominator p) := by
  have hdet := det_from_rows p t{root.i} (checkTree_sound p t{root.i} wf{root.i}) dt{root.i}
  rw [fe{root.i}] at hdet
  exact certificate {L} denominator (by decide +kernel) p faces t{root.i}
    (by change t{root.i}.faces.Perm fs{root.i}; rw [fe{root.i}]) sep{root.i}
    hdet bounds {" ".join(map(str,corner))} corner_check balance
#print axioms meshCertificate
end {ns}''']
 (out/f'BlueMesh{name}.lean').write_text('\n\n'.join(s)+'\n');modules.append(f'BlueMesh{name}')
 print(name,'proof declarations',len(decl),'chunks',len(chunks),'denominator',den[side])
print('nodes',len(coarse),'root',root.i,'largest residual',max(map(len,res.values())))

(out/'blue_mesh_modules.txt').write_text('\n'.join(modules)+'\n')

# Keep both independent certificates in distinct namespaces; the original
# generated files and build list are byte-identical in default mode.
if args.independent_box:
 for mod in modules:
  p=out/(mod+'.lean')
  text=p.read_text().replace('BlueMesh','BlueBoxMesh')
  if mod.endswith('Points'):
   text=text.replace('import KnotGeometry.BlueBoxMeshData','import KnotGeometry.BlueBoxMeshLabels',1)
  elif mod in ('BlueMeshSourceTree00','BlueMeshTargetTree00'):
   text='import KnotGeometry.BlueBoxMeshData\n'+text
  (args.out/(mod.replace('BlueMesh','BlueBoxMesh')+'.lean')).write_text(text)
 (args.out/'blue_box_mesh_modules.txt').write_text('\n'.join(mod.replace('BlueMesh','BlueBoxMesh') for mod in modules)+'\n')
