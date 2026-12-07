"""Exact integer checks for a derived A-splice representative of B.

This is computational evidence, not an ambient isotopy or framing proof.
It does not modify either independently transcribed panel.
Run from any directory: python code/check_blue_splice.py
"""
from pathlib import Path
import re

source = (Path(__file__).resolve().parents[1] /
          "Geometry/KnotGeometry/PolygonData.lean").read_text()


def parse(name):
    data = source.split(f"def {name} : Link :=")[1].split("\ndef ")[0].split("\nend ")[0]
    return [
        [tuple(map(int, m[:4])) + (m[4] == "true",)
         for m in re.findall(
             r"⟨\s*(-?\d+),\s*(-?\d+),\s*(-?\d+),\s*(-?\d+),\s*(true|false)⟩", c)]
        for c in re.split(r"⟩,\s*(?=⟨⟨)", data)
    ]


def scale(v):
    keep = abs(v[3]) <= 49
    return (v[0], v[1], 2*v[2], v[3] if keep else 0, v[4] if keep else False)


def word(vertices):
    return [v[3] for v in vertices if v[3]]


A, B = parse("panelA"), parse("panelB")
u, l, blue, red = [list(map(scale, a)) for a in A]
u = u[-1:] + u[:-1]
assert u[0][:2] == (40, 200) and u[-1][:2] == (20, 200)
assert l[-3][:2] == (30, 100) and l[-2][:2] == (30, 90)
l = l[-2:] + l[:-2]
assert l[0][:2] == (30, 90) and l[-1][:2] == (30, 100)
black = (u + [(25, 200, -1, 0, False), (25, 94, 0, 0, False),
              (30, 94, 0, 0, False)] + l +
         [(30, 96, 0, 0, False), (28, 96, 0, 0, False),
          (28, 190, 0, 0, False), (35, 190, 1, 0, False),
          (35, 200, 1, 0, False)])

# Match the independent B signed words including their chosen start visits.
for i, a in enumerate((black, red)):
    k = next(k for k, v in enumerate(a) if v[3] == word(B[i])[0])
    a[:] = a[k:] + a[:k]
    assert word(a) == word(B[i])
assert {v[3] for a in (black, red) for v in a if v[3] > 0 and v[4]} == {
    v[3] for a in B for v in a if v[3] > 0 and v[4]
}

# Independent integer implementation of the polygon validity conditions.
records = [(i, j, a[j], a[(j+1) % len(a)], a[(j+2) % len(a)])
           for i, a in enumerate((black, red)) for j in range(len(a))]


def disjoint(a, b, c, d):
    return max(a, b) < min(c, d) or max(c, d) < min(a, b)


def endpoint_interval(a, b, c, d):
    x = max(min(a, b), min(c, d))
    return a != b and x == min(max(a, b), max(c, d)) and x in [a, b]


def endpoint(a, b, c, d):
    return (endpoint_interval(a[0], b[0], c[0], d[0]) or
            endpoint_interval(a[1], b[1], c[1], d[1]))


def det(a, b, c, d):
    return (b[0]-a[0])*(d[1]-c[1]) - (b[1]-a[1])*(d[0]-c[0])


def dot(a, b, c, d):
    return (b[0]-a[0])*(d[0]-c[0]) + (b[1]-a[1])*(d[1]-c[1])


for i, j, a, b, c in records:
    assert a[:2] != b[:2] and (a[0] == b[0] or a[1] == b[1])
    assert not b[3] or (det(a, b, b, c) == 0 and dot(a, b, b, c) > 0)
    assert not a[3] or any(t[2][3] == -a[3] for t in records)
    for i2, j2, d, e, f in records:
        if (i, j) == (i2, j2):
            continue
        assert (disjoint(a[0], b[0], d[0], e[0]) or
                disjoint(a[1], b[1], d[1], e[1]) or
                (endpoint(a, b, d, e) and endpoint(d, e, a, b)))
        assert a[:3] != d[:3] and (not a[3] or a[3] != d[3])
        assert (a[:2] == d[:2]) == (a[3] != 0 and d[3] == -a[3])
        if a[:2] == d[:2]:
            assert a[2] != d[2] and (a[3] > 0) == (a[2] > d[2])
            assert det(a, b, d, e) != 0 and a[4] == d[4]
            assert a[4] == (det(a, b, d, e)*(1 if a[3] > 0 else -1) > 0)

print("Exact splice checker passed:", len(black), len(red), "vertices")
