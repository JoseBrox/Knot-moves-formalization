#!/usr/bin/env python3
"""Independent exact replay of the B/C relative detour certificate.

Read literal paths and checkpoints from Lean/Figure2Isotopy.lean.
Build the full edge/rotation dictionaries (including the boundary and
marked terminals), explicitly check connectedness and Euler characteristic
at every stage, and construct each new signed word from the dual route.
"""
from ast import literal_eval
from collections import Counter
from pathlib import Path
import re
from check_panels import read_list, rotations

SRC = (Path(__file__).resolve().parents[1] / "Lean/Figure2Isotopy.lean").read_text()
BOUNDARY = (0, 4, 1, 2, 3, 5)
K = 3


def canonical(words, p):
    names, out = {}, []
    for w in words:
        out.append(tuple((1 if x > 0 else -1)*names.setdefault(abs(x), len(names)+1)
                         for x in w))
    w = out[-1]
    j = w.index(min(w)) if w else 0
    out[-1] = w[j:] + w[:j]
    return tuple(out), frozenset(names[x] for x in p if x in names)


def split(w, starts):
    j = w.index(starts[0])
    w = w[j:] + w[:j]
    i, j = w.index(starts[1]), w.index(starts[2])
    assert 0 < i < j
    return [w[:i], w[i:j], w[j:]]


def graph(state, gap=None):
    words, p = state
    visits = [x for w in words for x in w]
    assert len(set(visits)) == len(visits) and set(visits) == {-x for x in visits}
    assert 0 not in visits and set(p) <= {abs(x) for x in visits}
    mate, rotate, loc = {}, {}, {}
    def edge(a, b, i, j):
        assert a not in mate and b not in mate
        mate[a], mate[b] = b, a
        loc[a], loc[b] = (i,j,True), (i,j,False)
    for i, w in enumerate(words):
        if i < K:
            a = [(0,2*i)]+[(x,1) for x in w]
            b = [(x,0) for x in w]+[(0,2*i+1)]
        else:
            assert w
            a = [(x,1) for x in w[-1:]+w[:-1]]
            b = [(x,0) for x in w]
        for j, (d,e) in enumerate(zip(a,b)):
            if (i,j) == gap:
                edge(d,(0,6),i,j)
                edge((0,7),e,i,j)
            else:
                edge(d,e,i,j)
        for x in w:
            if x > 0:
                cycle = [(x,1),(-x,1),(x,0),(-x,0)]
                if x not in p:
                    cycle.reverse()
                rotate.update(zip(cycle,cycle[1:]+cycle[:1]))
    cycle = [(0,i) for i in BOUNDARY]
    rotate.update(zip(cycle,cycle[1:]+cycle[:1]))
    if gap is not None:
        rotate[0,6] = (0,6)
        rotate[0,7] = (0,7)
    assert set(mate) == set(rotate)
    reached, queue = {(0,0)}, [(0,0)]
    for d in queue:
        for e in (mate[d],rotate[d]):
            if e not in reached:
                reached.add(e)
                queue.append(e)
    assert reached == set(mate), "Disconnected projection"
    successor = {d:rotate[e] for d,e in mate.items()}
    todo, faces, index = set(successor), [], {}
    while todo:
        d = start = min(todo)
        face = []
        while d in todo:
            todo.remove(d)
            index[d] = len(faces)
            face.append(d)
            d = successor[d]
        assert d == start
        faces.append(face)
    v = len(visits)//2+1+(2 if gap is not None else 0)
    assert v-len(mate)//2+len(faces) == 2, "Nonplanar rotation system"
    return faces,index,mate,loc


def face_move(state,k,d):
    words,p = state
    fs,idx,mate,_ = graph(state)
    f = fs[idx[d]]
    assert len(f) == k and all(x != 0 for x,_ in f)
    ls = {abs(x) for x,_ in f}
    assert len(ls) == k
    es = [(x,mate[x,o][0]) for x,o in f]
    levels = sorted((x > 0)+(y > 0) for x,y in es)
    if k == 1:
        assert levels == [1]
    elif k == 2:
        assert levels == [0,2] and len(ls & p) == 1
    else:
        assert k == 3 and levels == [0,1,2] and len({x for e in es for x in e}) == 6
    if k == 3:
        swap = {x:y for a,b in es for x,y in ((a,b),(b,a))}
        out = [[swap.get(x,x) for x in w] for w in words]
    else:
        out = [[x for x in w if abs(x) not in ls] for w in words]
    result = canonical(out,p)
    graph(result)
    return result


def pass_move(state,i,j,n,path):
    words,p = state
    old = words[i][j:j+n]
    assert n > 0 and len(old) == n
    over = old[0] > 0
    assert all((x > 0) == over for x in old)
    ls = {abs(x) for x in old}
    q = set(p)-ls
    base = [tuple(x for x in w if abs(x) not in ls) for w in words]
    off = sum(abs(x) not in ls for x in words[i][:j])
    if i == K and off == len(base[i]):
        off = 0
    fs,idx,mate,loc = graph((base,q),(i,off))
    face, seen = idx[0,6], set()
    edits, run = {}, []
    fresh = max(abs(x) for w in words for x in w)
    for label,d in enumerate(path,fresh+1):
        assert face not in seen and idx[d] == face
        seen.add(face)
        e = mate[d]
        assert d not in ((0,6),(0,7)) and e not in ((0,6),(0,7))
        face = idx[e]
        w,k,forward = loc[d]
        x = label if over else -label
        assert (w,k) not in edits
        edits[w,k] = (-x,)
        run.append(x)
        if over != forward:
            q.add(label)
    assert face == idx[0,7] and face not in seen
    assert (i,off) not in edits
    edits[i,off] = tuple(run)
    out = []
    for w,word in enumerate(base):
        v = []
        for k in range(len(word)+1):
            v.extend(edits.get((w,k),()))
            if k < len(word):
                v.append(word[k])
        out.append(v)
    result = canonical(out,q)
    graph(result)
    return result


def literal_diagram(s):
    arcs,cycles,p = literal_eval("(" + s + ")")
    return tuple(map(tuple,arcs+cycles)), frozenset(p)


def common():
    m = re.search(r"^def common : Relative.Diagram :=\s*⟨([^⟩]+)⟩",SRC,re.M)
    return literal_diagram(m[1])


def chunks(name):
    body = SRC.split("def "+name+"Chunks :",1)[1]
    body = body.split("\n\ndef ",1)[0].split("\n\nset_option",1)[0]
    matches = re.findall(r"\(\[(.*?)\],\s*(?:⟨([^⟩]+)⟩|(common))\)",body,re.S)
    count = 0
    for moves,data,final in matches:
        ms = []
        pattern = r"\.pass (\d+) (\d+) (\d+) (\[[^\]]*\])|\.face (\d+) \((-?\d+),\s*(true|false)\)"
        for a,b,c,path,k,x,o in re.findall(pattern,moves):
            if a:
                ms.append(("pass",int(a),int(b),int(c),literal_eval(path)))
            else:
                ms.append(("face",int(k),(int(x),int(o=="true"))))
        count += len(ms)
        yield ms, common() if final else literal_diagram(data)
    assert count == body.count(".pass")+body.count(".face")


def main():
    b = split(read_list("blackB"),[1,9,11]) + [read_list("redB")]
    c = split(read_list("blackC"),[-7,-6,-16])
    c = [w[::-1] for w in c[::-1]] + [read_list("redC")[::-1]]
    for name,words,p in (("b",b,read_list("positiveB")),("c",c,read_list("positiveC"))):
        s = canonical(words,p)
        graph(s)
        counts = Counter()
        for ms,target in chunks(name):
            for m in ms:
                s = (face_move if m[0] == "face" else pass_move)(s,*m[1:])
                counts[m[0]] += 1
            assert s == target
        assert s == common()
        assert sum(counts.values()) == (23 if name == "b" else 21)
        print(f"{name.upper()}: {dict(counts)}; exact planar relative replay to common tangle")
    words,p = common()
    w = list(sum(words[:3],()))
    r = list(words[3])
    assert rotations([w,r],set(p)) == (22,24)
    print("Both relative witnesses agree; common zero-twist closure: 22 crossings, 24 faces.")


if __name__ == "__main__":
    main()
