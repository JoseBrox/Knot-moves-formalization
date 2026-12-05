"""Independent rotation-system and linking checks of the A/B/C Lean data.

Only Python's standard library is needed. This checks the recorded words,
not their identification with the published drawing or Kirby equivalence.
"""
import ast
import re
from pathlib import Path

SOURCE = (Path(__file__).resolve().parents[1] / "Lean/Figure2Panels.lean").read_text()


def read_list(name):
    match = re.search(r"^def " + re.escape(name) + r"\s*:[^=]*:=\s*(\[[^\]]*\])",
                      SOURCE, re.MULTILINE)
    assert match, name
    return ast.literal_eval(match.group(1))


def rotations(words, positive):
    visits = [x for w in words for x in w]
    assert all(words) and 0 not in visits
    assert len(visits) == len(set(visits)) and set(visits) == {-x for x in visits}
    assert positive <= {abs(x) for x in visits}
    mate = {}
    for w in words:
        for x, y in zip(w, w[1:] + w[:1]):
            mate[x, 1] = (y, 0)
            mate[y, 0] = (x, 1)
    rotate = {}
    for x in visits:
        if x > 0:
            cycle = [(x, 1), (-x, 1), (x, 0), (-x, 0)]
            if x not in positive:
                cycle.reverse()
            rotate.update(zip(cycle, cycle[1:] + cycle[:1]))
    successor = {d: rotate[e] for d, e in mate.items()}
    todo = set(successor)
    faces = 0
    while todo:
        start = d = min(todo)
        while d in todo:
            todo.remove(d)
            d = successor[d]
        assert d == start
        faces += 1
    # A connected projection: its component-intersection graph is connected.
    reached = {0}
    components = [set(map(abs, w)) for w in words]
    while True:
        enlarged = reached | {j for i in reached for j in range(len(words))
                              if components[i] & components[j]}
        if enlarged == reached:
            break
        reached = enlarged
    assert len(reached) == len(words)
    vertices = len(visits) // 2
    assert len(mate) == 4 * vertices
    assert faces == vertices + 2, (vertices, faces)
    return vertices, faces


def linking(a, b, p):
    b = set(b)
    twice = sum(1 if abs(x) in p else -1 for x in a if -x in b)
    assert twice % 2 == 0
    return twice // 2


def matrix(words, framings, p):
    return [[framings[i] if i == j else linking(a, b, p)
             for j, b in enumerate(words)] for i, a in enumerate(words)]


def main():
    ub = read_list("upperPre") + read_list("upperPost")
    lb = read_list("lowerPre") + read_list("lowerMid") + read_list("lowerPost")
    blue = read_list("blue")
    rb, bb, pb = read_list("redB"), read_list("blackB"), set(read_list("positiveB"))
    rc, bc, pc = read_list("redC"), read_list("blackC"), set(read_list("positiveC"))
    u, l, pa = ub + [-50, 51], lb + [52, -53], pb | {50, 51}
    panels = [
        ("A", [u, l, blue, rb], [0, 0, 0, 1], pa,
         [[0, 0, 1, 0], [0, 0, -1, 1], [1, -1, 0, 0], [0, 1, 0, 1]]),
        ("B", [bb, rb], [0, 1], pb, [[0, 1], [1, 1]]),
        ("C", [bc, rc], [0, 1], pc, [[0, 1], [1, 1]]),
    ]
    for name, words, framings, p, expected in panels:
        n, f = rotations(words, p)
        m = matrix(words, framings, p)
        assert m == expected
        print(f"Panel {name}: {n} crossings, {f} faces; linking matrix {m}")
    assert blue == [50, 53, -52, -51]
    assert u[-2:] == [-50, 51] and l[-2:] == [52, -53]
    joined = u[:-2] + l[:-2]
    assert joined[22:] + joined[:22] == bb
    assert pa - {50, 51, 52, 53} == pb
    assert 0 + 0 + 2 * linking(u, l, pa) == 0
    assert all(-x not in rc for x in rc)
    consecutive = set(zip(bc, bc[1:] + bc[:1]))
    for x, y in [(24, -29), (-28, 27), (-26, 25)]:
        assert (x, y) in consecutive and -x in rc and -y in rc and x*y < 0
    assert 0 - linking(bc, rc, pc)**2 == -1
    print("Bridge word reconnection and red-component framing calculation checked.")


if __name__ == "__main__":
    main()
