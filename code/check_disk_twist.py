"""Independent exact check of the PL disk-twist and relative move certificates.

Use fractions rather than the Lean integer-numerator implementation.
The open tangle check contracts the complementary disk to one vertex,
checks the specified boundary cyclic order, and reconstructs every face.
"""
import ast
import re
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from check_panels import read_list, rotations
from check_certificate import load
from check_tangles import read_braid

ROOT = Path(__file__).resolve().parents[1]
BLOW = (ROOT / "Lean/Figure2Blowdown.lean").read_text()
SLIDE = (ROOT / "Lean/Figure2Slide.lean").read_text()


def read(source, name):
    m = re.search(r"^def " + name + r"\s*:[^=]*:=\s*(\[[^\]]*\])", source, re.M)
    assert m, name
    return ast.literal_eval(m[1])


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def det(a, b):
    return a[0]*b[1]-a[1]*b[0]


def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]


def turn(p, k):
    for _ in range(k):
        p = (-p[1], p[0])
    return p


def paths(twisted):
    scales = read(BLOW, "scales")
    out = []
    for a, b, p in read(BLOW, "endpoints"):
        levels = list(enumerate(scales)) if twisted else [(0, scales[0]), (4, scales[-1])]
        out.append([(*a, 0)] + [(*(s*x for x in turn(p, i if twisted else 0)), i+1)
                                for i, s in levels] + [(*b, 6)])
    polygon = read(BLOW, "polygon")
    assert set(p[:2] for path in out for p in (path[0], path[-1])) == set(polygon)
    # Strictly convex CCW in image-coordinate determinant convention.
    assert all(det(sub(b, a), sub(p, a)) > 0
               for path in out for p in path[1:-1]
               for a, b in zip(polygon, polygon[1:]+polygon[:1]))
    for path in out:
        assert all(a[2] < b[2] for a, b in zip(path, path[1:]))
    for a, b in combinations(out, 2):
        assert [p[2] for p in a] == [p[2] for p in b]
        ds = [sub(p[:2], q[:2]) for p, q in zip(a, b)]
        assert all(det(u, v) != 0 or dot(u, v) > 0 for u, v in zip(ds, ds[1:]))
    return out


def project(paths):
    segments = [(i, j, a, b) for i, w in enumerate(paths)
                for j, (a, b) in enumerate(zip(w, w[1:]))]
    assert all(a[:2] != b[:2] for _, _, a, b in segments)
    coords, positive, events = set(), set(), [[] for _ in paths]
    label = 29
    sums = {}
    for (i, j, a, b), (k, l, c, d) in combinations(segments, 2):
        e, f, g = sub(b, a), sub(d, c), sub(c, a)
        D = det(e, f)
        if i == k and l == j+1:
            assert D or dot(e, f) > 0
            continue
        if not D:
            if det(e, g) == 0:
                axis = 0 if e[0] else 1
                assert max(min(a[axis], b[axis]), min(c[axis], d[axis])) > min(
                    max(a[axis], b[axis]), max(c[axis], d[axis]))
            continue
        t, u = Q(det(g, f), D), Q(det(g, e), D)
        if not (0 <= t <= 1 and 0 <= u <= 1):
            continue
        assert 0 < t < 1 and 0 < u < 1
        z, w = a[2]+t*e[2], c[2]+u*f[2]
        assert z != w
        xy = (a[0]+t*e[0], a[1]+t*e[1])
        assert xy not in coords
        coords.add(xy)
        label += 1
        over = z > w
        handedness = (D > 0) == over
        events[i].append((j+t, label if over else -label))
        events[k].append((l+u, -label if over else label))
        if handedness:
            positive.add(label)
        if i != k:
            pair = tuple(sorted((i, k)))
            sums[pair] = sums.get(pair, 0) + (1 if handedness else -1)
    return [[x for _, x in sorted(ev)] for ev in events], positive, sums


def canonical(words, positive):
    names, out = {}, []
    for w in words:
        out.append(tuple((1 if x > 0 else -1)*names.setdefault(abs(x), len(names)+1)
                         for x in w))
    return tuple(out), frozenset(names[x] for x in positive if x in names)


def cut(w, p):
    i = w.index(-7)
    w = w[i:]+w[:i]
    j, k = w.index(-6), w.index(-16)
    return canonical([w[:j], w[j:k], w[k:]], p)


def faces(state, boundary):
    words, p = state
    visits = [x for w in words for x in w]
    assert len(set(visits)) == len(visits) and set(visits) == {-x for x in visits}
    assert 0 not in visits and p <= {abs(x) for x in visits}
    mate, rotate = {}, {}
    for i, w in enumerate(words):
        start = [(0, 2*i)]+[(x, 1) for x in w]
        end = [(x, 0) for x in w]+[(0, 2*i+1)]
        for a, b in zip(start, end):
            mate[a], mate[b] = b, a
    for x in visits:
        if x > 0:
            cycle = [(x, 1), (-x, 1), (x, 0), (-x, 0)]
            if x not in p:
                cycle.reverse()
            rotate.update(zip(cycle, cycle[1:]+cycle[:1]))
    cycle = [(0, x) for x in boundary]
    rotate.update(zip(cycle, cycle[1:]+cycle[:1]))
    successor = {d: rotate[e] for d, e in mate.items()}
    todo, cycles = set(successor), []
    while todo:
        d = start = min(todo)
        f = []
        while d in todo:
            f.append(d)
            todo.remove(d)
            d = successor[d]
        assert d == start
        cycles.append(f)
    assert len(cycles) == len(visits)//2+len(words)+1
    return cycles, mate


def cert(source, name):
    m = re.search(r"^def " + name + r"\s*:[^=]*:=\s*(\[[^\]]*\])", source, re.M)
    assert m, name
    return ast.literal_eval(m[1].replace("true", "True").replace("false", "False"))


def replay(state, moves, boundary):
    faces(state, boundary)
    for k, dart in moves:
        words, p = state
        cycles, mate = faces(state, boundary)
        f, = [f for f in cycles if dart in f]
        assert len(f) == k and all(x != 0 for x, _ in f)
        labels = {abs(x) for x, _ in f}
        assert len(labels) == k
        edges = [(x, mate[x, o][0]) for x, o in f]
        levels = sorted((x > 0)+(y > 0) for x, y in edges)
        if k == 1:
            assert levels == [1]
        elif k == 2:
            assert levels == [0, 2] and len(labels & p) == 1
        else:
            assert k == 3 and levels == [0, 1, 2] and len({x for e in edges for x in e}) == 6
        if k == 3:
            swap = {x:y for a,b in edges for x,y in [(a,b),(b,a)]}
            words = [[swap.get(x,x) for x in w] for w in words]
        else:
            words = [[x for x in w if abs(x) not in labels] for w in words]
        state = canonical(words, p)
        faces(state, boundary)
    return state


def attach(g, state, left):
    words, p = state
    n = len(g)
    order, visits, pos = [0, 1, 2], [[], [], []], set()
    for k, gen in enumerate(g, 1):
        j = abs(gen)-1
        a, b = order[j:j+2]
        o, u = (a, b) if gen > 0 else (b, a)
        visits[o].append(k)
        visits[u].append(-k)
        if ((a == 2) != (b == 2)) == (gen > 0):
            pos.add(k)
        order[j:j+2] = b, a
    assert order == [0, 1, 2]
    w = [tuple((abs(x)+n)*(1 if x > 0 else -1) for x in a) for a in words]
    for i, vs in enumerate(visits):
        v = tuple(vs if i == 2 else vs[::-1])
        w[i] = v+w[i] if left == (i == 2) else w[i]+v
    return canonical(w, pos | {x+n for x in p})


def main():
    assert project(paths(False)) == ([[], [], []], set(), {})
    arcs, p, sums = project(paths(True))
    assert sums == {(0,1):2,(0,2):2,(1,2):2}
    assert len(p) <= 9 and sum(map(len, arcs)) == 18
    # Reorient the first arc and splice the three red-disk intersections.
    for x in {abs(x) for x in arcs[0]}:
        if sum(abs(y) == x for y in arcs[0]) % 2:
            p.symmetric_difference_update({x})
    arcs[0].reverse()
    w = read_list("blackC")
    red, signs = read_list("redC"), set(read_list("positiveC"))
    black_pairs = read(BLOW, "blackPairs")
    assert set(red) == {-x for pair in black_pairs for x in pair}
    for (a, b), v in zip(black_pairs, arcs):
        assert (a < 0) == (abs(a) in signs)
        assert (b < 0) != (abs(b) in signs)
        j = w.index(a)
        assert w[j+1] == b
        w[j:j+2] = v
    p |= signs-{abs(x) for x in red}
    assert w == read(BLOW, "blownWord") and p == set(read(BLOW, "blownPositive"))
    assert rotations([w], p) == (32, 34)
    print("Exact rational disk twist: 9 new crossings, 32-crossing planar splice, pair sums +2.")
    d, q, _ = load()
    boundary = [0, 5, 1, 4, 3, 2]
    assert replay(cut(w, p), cert(BLOW, "blowCertificate"), boundary) == cut(d, q)
    print("C disk-twist output to D with left box: 7 relative moves checked.")
    core = canonical([read(SLIDE, name) for name in ("top","middle","bottom","diagonal")], q)
    boundary = [0, 1, 3, 4, 7, 6, 5, 2]
    for name in ("plus", "minus"):
        g = read_braid("full"+name.title())
        a = replay(attach(g, core, True), cert(SLIDE, name+"Left"), boundary)
        b = replay(attach(g, core, False), cert(SLIDE, name+"Right"), boundary)
        assert a == b
        print(f"Box slide ({name}): 12 relative R3 moves checked.")


if __name__ == "__main__":
    main()
