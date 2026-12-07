"""Exact local compatible meshes for the separated actual A survivor and splice.
The normalized square is [0,20]^2, representing [20,40] x [90,210].
Boundary subdivisions are retained. The source legs use the formulas proved
in BlueSeparatedLegs. This script checks finite rational data, not the
geometric identification of the complete links. Run with --out to emit Lean.
"""
from fractions import Fraction as Q
from collections import Counter
from functools import lru_cache
from pathlib import Path
import math, argparse, json, hashlib

def cross(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def dot(a,b,c):return (b[0]-a[0])*(c[0]-a[0])+(b[1]-a[1])*(c[1]-a[1])
def between(a,b,x): return cross(a,b,x)==0 and dot(x,a,b)<=0
def lerp(a,b,t):return tuple(x+(y-x)*t for x,y in zip(a,b))
def area(poly): return sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(poly,poly[1:]+poly[:1]))
def segments_intersect(a,b,c,d):
    if max(a[0],b[0])<min(c[0],d[0]) or max(c[0],d[0])<min(a[0],b[0]) or max(a[1],b[1])<min(c[1],d[1]) or max(c[1],d[1])<min(a[1],b[1]):return False
    return cross(a,b,c)*cross(a,b,d)<=0 and cross(c,d,a)*cross(c,d,b)<=0

def intriangle(a,b,c,x):return cross(a,b,x)>=0 and cross(b,c,x)>=0 and cross(c,a,x)>=0

def eartri(poly,p):
    seq=list(poly); res=[]
    assert area([p[k] for k in seq])>0
    while len(seq)>3:
        for i,b in enumerate(seq):
            a,c=seq[i-1],seq[(i+1)%len(seq)]
            if cross(p[a],p[b],p[c])<=0:continue
            if any(intriangle(p[a],p[b],p[c],p[x]) for x in seq if x not in (a,b,c)):continue
            if any(segments_intersect(p[a],p[c],p[x],p[y]) for x,y in zip(seq,seq[1:]+seq[:1]) if not ({a,c}&{x,y})):continue
            res.append((a,b,c));seq.pop(i);break
        else: raise ValueError(('no ear',seq,[p[k] for k in seq]))
    assert cross(*(p[k] for k in seq))>0
    res.append(tuple(seq));return res

def clip(poly,a,b):
    out=[]
    for x,y in zip(poly,poly[1:]+poly[:1]):
        u,v=cross(a,b,x),cross(a,b,y)
        if u>=0:out.append(x)
        if u*v<0:out.append(lerp(x,y,u/(u-v)))
    return list(dict.fromkeys(out))

def intersection(a,b):
    for x,y in zip(b,b[1:]+b[:1]):
        a=clip(a,x,y)
        if not a:break
    return a

def affine(P,tri,x,p):
    a,b,c=(P[k] for k in tri);d=cross(a,b,c)
    u=cross(x,b,c)/d;v=cross(a,x,c)/d;w=cross(a,b,x)/d
    assert min(u,v,w)>=0 and u+v+w==1
    return tuple(u*p[tri[0]][i]+v*p[tri[1]][i]+w*p[tri[2]][i] for i in range(2))

def separator(p, a, b):
    """Produce a single exact affine separator; verify all six signs."""
    A, Bp = [p[k] for k in a], [p[k] for k in b]
    shared = set(a) & set(b)
    def val(l,x): return l[0]*x[0]+l[1]*x[1]+l[2]
    def valid(l):
        return all((val(l,p[k])==0 if k in shared else val(l,p[k])>0) for k in a) and all((val(l,p[k])==0 if k in shared else val(l,p[k])<0) for k in b)
    for i in range(2):
        lo,hi=min(x[i] for x in A),max(x[i] for x in Bp)
        if lo>hi:
            l=(Q(i==0),Q(i==1),-(lo+hi)/2)
            assert valid(l);return l
        lo,hi=min(x[i] for x in Bp),max(x[i] for x in A)
        if lo>hi:
            l=(-Q(i==0),-Q(i==1),(lo+hi)/2)
            assert valid(l);return l
    lines=[]
    for C,D,sign in ((A,Bp,1),(Bp,A,-1)):
        for x,y in zip(C,C[1:]+C[:1]):
            if max(cross(x,y,z) for z in D)<=0:
                dx,dy=y[0]-x[0],y[1]-x[1]
                lines.append((-sign*dy,sign*dx,sign*(dy*x[0]-dx*x[1])))
    assert lines, (a,b)
    l=tuple(sum(v[i] for v in lines) for i in range(3))
    if not shared:
        lo,hi=min(val(l,x) for x in A),max(val(l,x) for x in Bp)
        assert lo>hi,(a,b,lo,hi)
        l=(l[0],l[1],l[2]-(lo+hi)/2)
    assert valid(l),(a,b,shared,l)
    return l


# boundary vertices in CCW order, two arcs directed from upper to lower
B=[(20,90),(30,90),(40,90),(40,100),(40,200),(40,210),(20,210),(20,200)]
S=B+[(Q(119,4),200),(Q(115,4),190),(Q(115,4),Q(2234,23)),(30,Q(2188,23)),
     (Q(121,4),200),(Q(117,4),190),(Q(117,4),150),(Q(117,4),Q(2258,23)),(30,Q(2212,23)),(30,100)]
T=B+[(25,200),(25,190),(25,94),(30,94),(35,200),(35,190),(28,190),(28,96),(30,96),(30,100)]
left=[7,8,9,10,11,1];right=[4,12,13,14,15,16,17,3]; boundary=list(range(8));
faces=[[0,1,11,10,9,8,7],[3,4,12,13,14,15,16,17],[1,2,3,17,16,15,14,13,12,4,5,6,7,8,9,10,11]]
S=[(Q(x)-20,(Q(y)-90)/6) for x,y in S];T=[(Q(x)-20,(Q(y)-90)/6) for x,y in T]
def good_ear(seq,i,p):
 a,b,c=seq[i-1],seq[i],seq[(i+1)%len(seq)]
 return cross(p[a],p[b],p[c])>0 and not any(intriangle(p[a],p[b],p[c],p[x]) for x in seq if x not in (a,b,c)) and not any(segments_intersect(p[a],p[c],p[x],p[y]) for x,y in zip(seq,seq[1:]+seq[:1]) if not ({a,c}&{x,y}))
@lru_cache(None)
def common(seq):
 if len(seq)==3:return [seq] if all(cross(*(p[k] for k in seq))>0 for p in (S,T)) else None
 for i,b in enumerate(seq):
  if all(good_ear(seq,i,p) for p in (S,T)):
   t=common(seq[:i]+seq[i+1:]);
   if t is not None:return [(seq[i-1],b,seq[(i+1)%len(seq)])]+t
 return None
tri=[]
# First try common ears. For any residual incompatibility use an exact overlay
# of the two triangulations in a convex reference polygon.
s,t=dict(enumerate(S)),dict(enumerate(T))
for j,face in enumerate(faces):
    P={a:(Q(i),Q(i*i)) for i,a in enumerate(face)}
    seq=face[:]
    while len(seq)>3:
        for i,b in enumerate(seq):
            if all(good_ear(seq,i,p) for p in (s,t)):
                tri.append((seq[i-1],b,seq[(i+1)%len(seq)]));seq.pop(i);break
        else:break
    if len(seq)==3:
        assert all(cross(*(p[k] for k in seq))>0 for p in (s,t))
        tri.append(tuple(seq));continue
    A,Bt=eartri(seq,s),eartri(seq,t)
    pcs=[]
    for aa in A:
        for bb in Bt:
            poly=intersection([P[k] for k in aa],[P[k] for k in bb])
            if len(poly)>=3 and area(poly)>0:pcs.append((aa,bb,poly))
    allv=sorted({x for _,_,poly in pcs for x in poly})
    vmap={v:k for k,v in P.items()}
    def key(x,aa,bb):
        if x not in vmap:vmap[x]=len(s)
        k=vmap[x]
        for p,tt in [(s,aa),(t,bb)]:
            val=affine(P,tt,x,p)
            if k in p:assert p[k]==val
            p[k]=val
        return k
    for aa,bb,poly in pcs:
        pts=[]
        for x,y in zip(poly,poly[1:]+poly[:1]):
            mid=sorted([p for p in allv if between(x,y,p) and p!=y],key=lambda p:dot(x,y,p))
            assert mid[0]==x;pts.extend(mid)
        assert len(pts)==len(set(pts))
        if len(pts)==3:tri.append(tuple(key(x,aa,bb) for x in pts))
        else:
            ctr=tuple(sum(x[i] for x in pts)/len(pts) for i in range(2));k=key(ctr,aa,bb)
            for x,y in zip(pts,pts[1:]+pts[:1]):tri.append((k,key(x,aa,bb),key(y,aa,bb)))
# independent certificate checks
assert s.keys()==t.keys()
E=Counter((a,b) for f in tri for a,b in zip(f,f[1:]+f[:1]))
bd=list(zip(boundary,boundary[1:]+boundary[:1]))
B=Counter(bd)
assert E+Counter({(b,a):k for (a,b),k in B.items()})==Counter({(b,a):k for (a,b),k in E.items()})+B
assert all(E[a,b]==E[b,a]==1 for arc in (left,right) for a,b in zip(arc,arc[1:]))
for p in (s,t):
    assert len(set(p.values()))==len(p)
    assert all(cross(*(p[k] for k in f))>0 for f in tri)
    assert all(0<=x<=20 and 0<=y<=20 for x,y in p.values())
    assert sum(cross(*(p[k] for k in f)) for f in tri)==800
    for i,a in enumerate(tri):
        for b in tri[:i]:separator(p,a,b)
assert all(s[k]==t[k] for k in s if any(x in (0,20) for x in s[k]))
assert set(s)==set(range(len(s)))
print("Local exact compatible mesh:",len(s),"vertices,",len(tri),"triangles")
raw=json.dumps(dict(source=[list(map(str,s[k])) for k in range(len(s))],target=[list(map(str,t[k])) for k in range(len(s))],triangles=tri,boundary=bd,left=left,right=right),sort_keys=True,separators=(",",":")).encode()
print("SHA-256:",hashlib.sha256(raw).hexdigest())
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--json",type=Path)
parser.add_argument("--out",type=Path)
args=parser.parse_args()
if args.json:args.json.write_bytes(raw)
if args.out:
    args.out.mkdir(parents=True,exist_ok=True)
    fmt=lambda p:'('+','.join(map(str,p))+')'
    ls=lambda xs:'['+','.join(xs)+']'
    h=['import KnotGeometry.PlanarMeshLocalCertificate',
       'namespace KnotGeometry.BlueLocalMeshData',
       'open PlanarMeshGluing PlanarMeshInteger PlanarMeshIntegerCertificate',
       'set_option maxHeartbeats 6000000','set_option maxRecDepth 30000',
       f'abbrev V := Fin {len(s)}',f'def faces : List (Face V) := {ls(fmt(f) for f in tri)}',
       f'def bd : List (V×V) := {ls(fmt(f) for f in bd)}',
       f'def edgeKey (e : V×V) : Nat := e.1.val*{len(s)}+e.2.val',
       'theorem balance : EdgeBalance (labelMeshEdges faces) bd := by\n  apply perm_of_radix_eq edgeKey 10\n  decide +kernel',
       '#print axioms balance','end KnotGeometry.BlueLocalMeshData']
    (args.out/'BlueLocalMeshData.lean').write_text('\n\n'.join(h)+'\n')
    for side,P in [('Source',s),('Target',t)]:
        d=math.lcm(*(x.denominator for p in P.values() for x in p))
        p=[tuple(int(x*d) for x in P[k]) for k in range(len(P))]
        h=['import KnotGeometry.BlueLocalMeshData',f'namespace KnotGeometry.BlueLocalMesh{side}',
           'open BlueLocalMeshData PlanarMeshGluing PlanarMeshInteger PlanarMeshIntegerCertificate',
           'set_option maxHeartbeats 12000000','set_option maxRecDepth 30000',f'def den : ℤ := {d}',
           f'def p (v : V) : ZPoint := {ls(fmt(x) for x in p)}.getD v.val (0,0)']
        def box(fs):
            v=[p[k] for f in fs for k in f];return '⟨'+','.join(map(str,(min(x for x,y in v),max(x for x,y in v),min(y for x,y in v),max(y for x,y in v))))+'⟩'
        def tree(fs):
            if len(fs)==1:
                f=fs[0];return f'.leaf {box(fs)} ⟨{fmt(f)},{fmt(tuple(fmt(p[k]) for k in f))}⟩'
            m=len(fs)//2
            return f'.branch {box(fs)} ({tree(fs[:m])}) ({tree(fs[m:])})'
        h += [f'def leftTree : PlanarMeshInteger.Tree V := {tree(tri[:len(tri)//2])}',f'def rightTree : PlanarMeshInteger.Tree V := {tree(tri[len(tri)//2:])}',
              f'def fullTree : PlanarMeshInteger.Tree V := .branch {box(tri)} leftTree rightTree',
              'theorem wf_left : checkTree p leftTree=true := by decide +kernel',
              'theorem wf_right : checkTree p rightTree=true := by decide +kernel',
              'theorem wf_full : checkTree p fullTree=true := by decide +kernel',
              'theorem det_check : fullTree.rows.all rowDetCheck=true := by decide +kernel',
              'theorem faces_eq : fullTree.faces=faces := rfl',
              'theorem bounds : ∀ v : V,0≤(p v).1 ∧ (p v).1≤20*den ∧ 0≤(p v).2 ∧ (p v).2≤20*den := by decide +kernel',
              'theorem sep_left : Separated p leftTree := crossCheck_sound p 16 leftTree leftTree wf_left wf_left (by decide +kernel)',
              'theorem sep_right : Separated p rightTree := crossCheck_sound p 16 rightTree rightTree wf_right wf_right (by decide +kernel)',
              'theorem cross : Cross p leftTree rightTree := crossCheck_sound p 16 leftTree rightTree wf_left wf_right (by decide +kernel)',
              'theorem sep_full : Separated p fullTree := separated_branch p _ _ _ sep_left sep_right cross',
              '#print axioms wf_full','#print axioms det_check','#print axioms bounds','#print axioms sep_full',f'end KnotGeometry.BlueLocalMesh{side}']
        (args.out/f'BlueLocalMesh{side}.lean').write_text('\n\n'.join(h)+'\n')
