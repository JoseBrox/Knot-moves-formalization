"""Insert the two genuine red miter-ribbon boundaries in a paired graph.

All coordinates and edge times are exact Fractions. The red source is
A's unchanged red projection, equivalently the splice's red projection.
This produces separate red-ribbon mesh data; it is not a Lean proof.
"""
from fractions import Fraction as Q


def sign(x):
    return (x > 0) - (x < 0)


def normal(poly, j):
    a, b = poly[j % len(poly)], poly[(j+1) % len(poly)]
    return (-sign(b[1]-a[1]), sign(b[0]-a[0]))


def vertex_normal(poly, j):
    a, b = normal(poly, j-1), normal(poly, j)
    return a if a == b else tuple(x+y for x,y in zip(a,b))


def lerp(a,b,t):
    return tuple(x+(y-x)*t for x,y in zip(a,b))


def parameter(p, a,b,x):
    """Strictly interior affine parameter, or None."""
    v = next((i for i in range(2) if p[b][i]!=p[a][i]), None)
    assert v is not None
    u = (p[x][v]-p[a][v])/(p[b][v]-p[a][v])
    if 0<u<1 and lerp(p[a],p[b],u)==p[x]: return u


def refine_red_ribbon(s,t,edges,arcs,source,target,width=Q(1,10)):
    """Add the ribbon sides and transverse cuts at all paired red knots.
    At each mixed crossing the existing perpendicular black edge is split
    at the corresponding ribbon side point. Keep both old time lists.
    """
    assert 0<width<1
    pmap=(s,t); polys=(source,target)
    visits=tuple([j for j,x in enumerate(p) if x[3]]+[len(p)] for p in polys)
    cuts={}; red_edges=[]
    for comp,k,rows in arcs:
        if comp!=1: continue
        for x,y,key in rows:
            for i,(p,poly,vs,z) in enumerate(zip(pmap,polys,visits,(x,y))):
                index=vs[k]+(vs[k+1]-vs[k])*z
                j=index.numerator//index.denominator
                u=index-j
                n=lerp(vertex_normal(poly,j),vertex_normal(poly,j+1),u)
                base=lerp(poly[j%len(poly)][:2],poly[(j+1)%len(poly)][:2],u)
                assert base==p[key]
                for side in (-1,1):
                    sidekey=(5,side,key)
                    q=tuple(v+side*width*d for v,d in zip(base,n))
                    if sidekey in p: assert p[sidekey]==q
                    p[sidekey]=q
                    cuts[key,side]=sidekey
        red_edges.extend((a[2],b[2]) for a,b in zip(rows,rows[1:]))
    assert len({a for a,b in red_edges})==len(red_edges)
    # Crossing labels are the shared red/black graph vertices. Each black
    # subedge touching one must traverse precisely one radial cut.
    removed=set(); added=[]; result=[]; split_count=0
    for comp,k,rows in arcs:
        if comp!=0:
            result.append((comp,k,rows));continue
        rr=[rows[0]]
        for (x,y,a),(xx,yy,b) in zip(rows,rows[1:]):
            ins=[]
            for key in (a,b):
                if (key,-1) not in cuts: continue
                options=[]
                for side in (-1,1):
                    c=cuts[key,side]
                    u,v=parameter(s,a,b,c),parameter(t,a,b,c)
                    assert (u is None)==(v is None), (a,b,key,side,u,v)
                    if u is not None: options.append((u,v,c))
                assert len(options)==1,(a,b,key,options)
                ins.extend(options)
            if ins:
                removed.add(frozenset((a,b)))
                ins.sort()
                assert all(u<uu and v<vv for (u,v,_),(uu,vv,_) in zip(ins,ins[1:]))
                keys=[a]+[c for _,_,c in ins]+[b]
                added.extend(zip(keys,keys[1:]))
                rr.extend((x+(xx-x)*u,y+(yy-y)*v,c) for u,v,c in ins)
                split_count+=len(ins)
            rr.append((xx,yy,b))
        result.append((comp,k,rr))
    # Two four-sided bands for every paired red subarc. At a mixed
    # crossing the black edge already contains the radial cut.
    quads=[]
    for a,b in red_edges:
        for side in (-1,1):
            c,d=cuts[a,side],cuts[b,side]
            added.extend(((a,c),(b,d),(c,d)))
            quads.append((a,b,d,c))
    out=[]; seen=set()
    for a,b in [e for e in edges if frozenset(e) not in removed]+added:
        k=frozenset((a,b))
        if k not in seen:out.append((a,b));seen.add(k)
    assert len(cuts)==2*len(red_edges)
    assert len(quads)==2*len(red_edges)
    print('red ribbon:',len(red_edges),'paired subarcs;',split_count,'black cuts;',len(quads),'quadrilateral bands')
    return out,result,quads
