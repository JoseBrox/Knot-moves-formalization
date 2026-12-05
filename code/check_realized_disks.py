#!/usr/bin/env python3
"""Exact independent geometric controls for the realized blue and red disks.

The integer polygon vertices are read from the same Lean declarations
checked by PolygonRealization. This is a rational computational control,
not a Lean proof of the disk hypotheses or of either surgery move.
"""
from fractions import Fraction as Q
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
SOURCE = (ROOT / "Geometry/KnotGeometry/PolygonData.lean").read_text()


def polygons(panel):
    match = re.search(rf"def panel{panel} : Link :=(.*?)(?=\ndef |\Z)", SOURCE, re.S)
    assert match, panel
    return [
        [tuple(map(int, row[:4])) for row in re.findall(
            r"(-?\d+),\s*(-?\d+),\s*(-?\d+),\s*(-?\d+),\s*(true|false)", block)]
        for block in match.group(1).split("⟨⟨")[1:]
    ]


def mix(a, b, t):
    return a + t * (b - a)


def point(a, b, t):
    return tuple(mix(Q(a[k]), Q(b[k]), t) for k in range(3))


def edges(poly):
    return zip(poly, poly[1:] + poly[:1])


def key(a, b):
    return tuple(sorted((tuple(a), tuple(b))))


def check(panel, disk, xs, ys, heights, expected_counts, expected_hits):
    ps = polygons(panel)
    assert [len(p) for p in ps] == expected_counts
    heights = [[Q(z) for z in row] for row in heights]

    def inside(p):
        return xs[0] <= p[0] <= xs[-1] and ys[0] <= p[1] <= ys[-1]

    def boundary(p):
        return inside(p) and (p[0] in (xs[0], xs[-1]) or p[1] in (ys[0], ys[-1]))

    def height(p):
        x, y = p[:2]
        i = next(i for i in range(len(xs) - 1) if xs[i] <= x <= xs[i+1])
        j = next(j for j in range(len(ys) - 1) if ys[j] <= y <= ys[j+1])
        u = (x - xs[i]) / (xs[i+1] - xs[i])
        v = (y - ys[j]) / (ys[j+1] - ys[j])
        return mix(mix(heights[j][i], heights[j][i+1], u),
                   mix(heights[j+1][i], heights[j+1][i+1], u), v)

    def cut(a, b):
        ts = {Q(0), Q(1)}
        for k, grid in enumerate((xs, ys)):
            if a[k] != b[k]:
                for v in grid:
                    t = Q(v-a[k], b[k]-a[k])
                    if 0 < t < 1:
                        ts.add(t)
        return sorted(ts)

    expected_boundary = {
        key((x, y), (x1, y))
        for x, x1 in zip(xs, xs[1:]) for y in (ys[0], ys[-1])
    } | {
        key((x, y), (x, y1))
        for y, y1 in zip(ys, ys[1:]) for x in (xs[0], xs[-1])
    }
    observed_boundary = set()
    hits = []
    for c, poly in enumerate(ps):
        for k, (a, b) in enumerate(edges(poly)):
            assert (a[0] == b[0]) != (a[1] == b[1]), (panel, c, k)
            ts = cut(a, b)
            for u, v in zip(ts, ts[1:]):
                p, q = point(a, b, u), point(a, b, v)
                mid = point(a, b, (u+v)/2)
                if c == disk:
                    assert all(map(boundary, (p, q, mid)))
                    assert p[2] == height(p) and q[2] == height(q)
                    edge = key(p[:2], q[:2])
                    assert edge not in observed_boundary
                    observed_boundary.add(edge)
                elif inside(mid):
                    assert inside(p) and inside(q)
                    dp, dq = p[2]-height(p), q[2]-height(q)
                    # Reject endpoint coincidences and non-transverse segments.
                    assert dp != 0 and dq != 0
                    if dp*dq < 0:
                        t = mix(u, v, -dp/(dq-dp))
                        hit = point(a, b, t)
                        assert inside(hit) and not boundary(hit)
                        assert height(hit) == hit[2]
                        sign = 1 if dq > dp else -1
                        hits.append((c+1, k, t, hit, sign))
                else:
                    # Even a subinterval outside the rectangle can touch its boundary.
                    for pt in (p, q):
                        if inside(pt):
                            assert pt[2] != height(pt)

    assert observed_boundary == expected_boundary
    assert hits == expected_hits, (panel, hits)
    print(f"Panel {panel}: boundary has {len(observed_boundary)} grid pieces; "
          f"{len(hits)} intersections, sum={sum(h[-1] for h in hits)}")
    for component, edge, t, hit, sign in hits:
        print(f"  component={component}, edge={edge}, t={t}, "
              f"point={tuple(map(str, hit))}, sign={sign:+d}")


check("A", 2, [20, 40], [80, 90, 100, 200, 210],
      [[0, 0], [Q(1,12), 1], [Q(1,6), -1], [1, -1], [0, 0]],
      [46, 72, 8, 30],
      [(1, 44, Q(1,2), (Q(30), Q(200), Q(0)), 1),
       (2, 69, Q(10,23), (Q(30), Q(2200,23), Q(0)), -1)])
check("C", 1, [30, 40, 50, 60, 70, 80], [100, 110, 120],
      [[0, -1, -1, 1, Q(1,2), 0],
       [0, Q(1,2), -1, 1, 1, -1],
       [0, 1, 1, 1, 1, 0]],
      [82, 10],
      [(1, 33, Q(1,2), (Q(55), Q(110), Q(0)), 1),
       (1, 58, Q(2,5), (Q(40), Q(108), Q(1,5)), -1),
       (1, 67, Q(1,3), (Q(220,3), Q(110), Q(1,3)), 1)])
