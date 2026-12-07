"""Exact face-cycle comparison for the near-source splice and independent B.

This is an integer computational control, not a proof of an ambient
extension.  It leaves both source transcriptions unchanged.
Run: python code/check_blue_faces.py
"""
from collections import defaultdict
from check_blue_splice import B, black, red


def direction(a, b):
    dx, dy = b[0] - a[0], b[1] - a[1]
    assert (dx == 0) != (dy == 0)
    return 0 if dx > 0 else 1 if dy > 0 else 2 if dx < 0 else 3


def canonical(cycle):
    assert len(set(cycle)) == len(cycle) and cycle
    i = cycle.index(min(cycle))
    return tuple(cycle[i:] + cycle[:i])


def faces(link):
    adjacency = defaultdict(set)
    darts = {}
    for component in link:
        for a, b in zip(component, component[1:] + component[:1]):
            x, y = a[:2], b[:2]
            assert y not in adjacency[x] and x not in adjacency[y]
            adjacency[x].add(y)
            adjacency[y].add(x)
            if a[3]:
                darts[x, y] = (a[3], 1)
            if b[3]:
                darts[y, x] = (b[3], -1)
    ordered = {}
    for a, ns in adjacency.items():
        ordered[a] = sorted(ns, key=lambda b: direction(a, b))
        assert len({direction(a, b) for b in ns}) == len(ns)
        assert len(ns) in (2, 4)
    # Connectedness of the actual finite projected graph.
    todo, seen = [next(iter(ordered))], set()
    while todo:
        a = todo.pop()
        if a not in seen:
            seen.add(a)
            todo.extend(ordered[a])
    assert seen == set(ordered)
    halfedges = {(a, b) for a, ns in ordered.items() for b in ns}
    remaining = set(halfedges)
    result = {}
    while remaining:
        start = min(remaining)
        h = start
        vertices, marks = [], []
        while h in remaining:
            remaining.remove(h)
            a, b = h
            vertices.append(a)
            if h in darts:
                marks.append(darts[h])
            ns = ordered[b]
            h = (b, ns[(ns.index(a) - 1) % len(ns)])
        assert h == start
        assert len(set(vertices)) == len(vertices)
        area2 = sum(a[0] * b[1] - a[1] * b[0]
                    for a, b in zip(vertices, vertices[1:] + vertices[:1]))
        assert area2
        key = canonical(marks)
        assert key not in result
        result[key] = (vertices, area2)
    assert sum(area for _, area in result.values()) == 0
    assert len(ordered) - len(halfedges) // 2 + len(result) == 2
    exterior = [k for k, (_, area) in result.items() if area < 0]
    assert len(exterior) == 1
    assert set(d for k in result for d in k) == set(darts.values())
    return result, exterior[0]


if __name__ == '__main__':
    s, so = faces([black, red])
    b, bo = faces(B)
    assert len(s) == len(b) == 51
    assert s.keys() == b.keys() and so == bo
    print('Exact face-cycle control passed: 51 matching oriented cycles,')
    print('all simple, matching exterior:', so)
