"""Exact rational compatible triangulations of the A-derived splice and B.

This generator and independent geometric checks are computational evidence.
The generic Lean mesh soundness theorems are separate; the complete concrete
finite certificate is not yet instantiated in Lean. No source panel is changed.
Run: python3 code/check_blue_mesh.py [--output path.json]
"""
import argparse
import hashlib
import json
from check_blue_splice import B, black, red
from fractions import Fraction as Q
from collections import defaultdict, Counter
from itertools import combinations

def cross(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def dot(a,b,c):return (b[0]-a[0])*(c[0]-a[0])+(b[1]-a[1])*(c[1]-a[1])
def between(a,b,x): return cross(a,b,x)==0 and dot(x,a,b)<=0
def lerp(a,b,t):return tuple(x+(y-x)*t for x,y in zip(a,b))
def area(poly): return sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(poly,poly[1:]+poly[:1]))
def refine():
    S=[black,red]; T=B
    ps,pt={},{}; edges=[]; arcs=[]
    for i,(s,t) in enumerate(zip(S,T)):
        u,v=[j for j,x in enumerate(s) if x[3]],[j for j,x in enumerate(t) if x[3]]
        assert [s[j][3] for j in u]==[t[j][3] for j in v] and u[0]==v[0]==0
        u.append(len(s));v.append(len(t))
        for k in range(len(u)-1):
            ns,nt=u[k+1]-u[k],v[k+1]-v[k]
            ts=sorted({Q(j,ns) for j in range(ns+1)}|{Q(j,nt) for j in range(nt+1)})
            def point(p,j,l,x):
                y=x*l; a=y.numerator//y.denominator
                return lerp(p[(j+a)%len(p)][:2],p[(j+a+1)%len(p)][:2],y-a)
            ids=[]
            for x in ts:
                key=(0,abs(s[(u[k] if x==0 else u[k+1])%len(s)][3])) if x in (0,1) else (1,i,k,x)
                for d,z in ((ps,point(s,u[k],ns,x)),(pt,point(t,v[k],nt,x))):
                    if key in d: assert d[key]==z
                    d[key]=z
                ids.append(key)
            edges.extend(zip(ids,ids[1:]))
            arcs.append((i,k,list(zip(ts,ids))))
    return ps,pt,edges,arcs

def facecycles(p,edges):
    adj=defaultdict(list)
    for a,b in edges:
        assert a!=b and b not in adj[a] and a not in adj[b];adj[a].append(b);adj[b].append(a)
    def dr(a,b):
        x,y=p[a];u,v=p[b]; assert (x==u)!=(y==v)
        return 0 if u>x else 1 if v>y else 2 if u<x else 3
    for a,ns in adj.items():ns.sort(key=lambda b:dr(a,b))
    remaining={(a,b) for a,ns in adj.items() for b in ns};res={}
    while remaining:
        start=h=min(remaining);seq=[]
        while h in remaining:
            remaining.remove(h);a,b=h;seq.append(a);ns=adj[b];h=b,ns[(ns.index(a)-1)%len(ns)]
        assert h==start and len(seq)==len(set(seq))
        j=seq.index(min(seq)); seq=tuple(seq[j:]+seq[:j]); res[seq]=area([p[k] for k in seq])
    return res

def segments_intersect(a,b,c,d):
    if max(a[0],b[0])<min(c[0],d[0]) or max(c[0],d[0])<min(a[0],b[0]) or max(a[1],b[1])<min(c[1],d[1]) or max(c[1],d[1])<min(a[1],b[1]):return False
    return cross(a,b,c)*cross(a,b,d)<=0 and cross(c,d,a)*cross(c,d,b)<=0

def visible(p,edge,outer,a,b):
    A,B=p[a],p[b]
    for c,d in zip(outer,outer[1:]+outer[:1]):
        if a in (c,d):
            e=d if c==a else c
            if between(A,B,p[e]) or between(A,p[e],B):return False
        elif segments_intersect(A,B,p[c],p[d]):return False
    return True

s,t,edges,arcs=refine(); fs,ft=facecycles(s,edges),facecycles(t,edges)
assert fs.keys()==ft.keys(); outer=next(k for k,a in fs.items() if a<0);assert ft[outer]<0
print('refined',len(s),'edges',len(edges),'faces',len(fs),'outer len',len(outer))
R=[(2,j) for j in range(4)]
for j,p in enumerate([(0,0),(250,0),(250,250),(0,250)]):s[R[j]]=t[R[j]]=tuple(map(Q,p))
vis={j:[a for a in outer if all(visible(p,edges,outer,a,R[j]) for p in (s,t))] for j in range(4)}
print('visibility count',[(j,len(v)) for j,v in vis.items()])
for i,j in combinations(range(4),2):
    found=False
    for a in vis[i]:
        for b in vis[j]:
            if a==b or any(segments_intersect(p[a],p[R[i]],p[b],p[R[j]]) for p in (s,t)):continue
            u,v=outer.index(a),outer.index(b)
            walk=lambda a,b,L: list(L[a:b+1]) if a<=b else list(L[a:])+list(L[:b+1])
            # outer box CCW path R_i -> R_j, then inner b -> a CW, close
            f1=walk(i,j,R)+walk(v,u,outer)
            f2=walk(j,i,R)+walk(u,v,outer)
            if not all(area([p[k] for k in f])>0 for p in (s,t) for f in (f1,f2)):continue
            print('bridges',i,j,a,b,'areas',[[area([p[k] for k in f]) for f in (f1,f2)] for p in (s,t)])
            found=True;break
        if found:break
    if found:break
assert found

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

faces=[list(x) for x in sorted(fs) if x!=outer]+[f1,f2]
assert len(faces)==52
tris=[]
for j,face in enumerate(faces):
    P={a:(Q(i),Q(i*i)) for i,a in enumerate(face)}
    def good_ear(seq,i,p):
        a,b,c=seq[i-1],seq[i],seq[(i+1)%len(seq)]
        return cross(p[a],p[b],p[c])>0 and not any(intriangle(p[a],p[b],p[c],p[x]) for x in seq if x not in (a,b,c)) and not any(segments_intersect(p[a],p[c],p[x],p[y]) for x,y in zip(seq,seq[1:]+seq[:1]) if not ({a,c}&{x,y}))
    seq=face[:]; common=[]
    while len(seq)>3:
        for i,b in enumerate(seq):
            if all(good_ear(seq,i,p) for p in (s,t)):
                common.append((seq[i-1],b,seq[(i+1)%len(seq)]));seq.pop(i);break
        else:break
    tris.extend(common)
    A,Bt=eartri(seq,s),eartri(seq,t)
    pcs=[]
    for aa in A:
        for bb in Bt:
            poly=intersection([P[k] for k in aa],[P[k] for k in bb])
            if len(poly)>=3 and area(poly)>0:pcs.append((aa,bb,poly))
    allv=sorted({x for _,_,poly in pcs for x in poly})
    vmap={v:k for k,v in P.items()}
    def key(x,aa,bb):
        k=vmap.get(x,(3,j,x))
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
        if len(pts)==3:
            tris.append(tuple(key(x,aa,bb) for x in pts))
        else:
            ctr=tuple(sum(x[i] for x in pts)/len(pts) for i in range(2));k=key(ctr,aa,bb)
            for x,y in zip(pts,pts[1:]+pts[:1]):tris.append((k,key(x,aa,bb),key(y,aa,bb)))
def oriented_edges(tris):
    return Counter((a,b) for tri in tris for a,b in zip(tri,tri[1:]+tri[:1]))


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


def verify_mesh(s,t,triangles,graph_edges,corners):
    """Check the output independently of the face triangulation algorithm.

    Positive nonzero determinants, strict separators for unshared
    vertices, and exact oriented edge balance are the hypotheses of
    the reusable Lean mesh soundness theorems. Here they are evaluated
    by exact Python Fraction arithmetic, not the Lean kernel.
    """
    assert s.keys()==t.keys()
    assert len(set(triangles))==len(triangles)
    E=oriented_edges(triangles)
    outer=Counter(zip(corners,corners[1:]+corners[:1]))
    Er=Counter({(b,a):k for (a,b),k in E.items()})
    Or=Counter({(b,a):k for (a,b),k in outer.items()})
    assert E+Or==Er+outer
    assert all(E[e]==E[e[::-1]]==1 for e in graph_edges)
    assert all((s[k]==t[k]) for k in s if any(x in (0,250) for x in s[k]))
    for p in (s,t):
        assert len(set(p.values()))==len(p)
        assert all(len(set(tri))==3 and cross(*(p[k] for k in tri))>0 for tri in triangles)
        assert sum(cross(*(p[k] for k in tri)) for tri in triangles)==2*250**2
        assert all(0<=x<=250 and 0<=y<=250 for x,y in p.values())
        for i,a in enumerate(triangles):
            for b in triangles[:i]:
                separator(p,a,b)


verify_mesh(s,t,tris,edges,R)
keys=sorted(s)
ids={k:i for i,k in enumerate(keys)}
certificate={
    "square_side":250,
    "source":[list(map(str,s[k])) for k in keys],
    "target":[list(map(str,t[k])) for k in keys],
    "triangles":[[ids[k] for k in tri] for tri in tris],
    "corners":[ids[k] for k in R],
    "marked_arcs":[[i,j,[[str(x),ids[k]] for x,k in a]] for i,j,a in arcs],
}
raw=json.dumps(certificate,separators=(",",":"),sort_keys=True).encode()
print("Compatible rational meshes verified:",len(keys),"vertices,",len(tris),"triangles")
print("Exact separation, oriented boundary balance, fixed outer square and marked edges passed.")
print("Certificate SHA-256:",hashlib.sha256(raw).hexdigest())
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--output",type=str,help="write the deterministic rational certificate JSON")
args=parser.parse_args()
if args.output:
    with open(args.output,"wb") as f:f.write(raw)
