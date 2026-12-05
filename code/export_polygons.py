#!/usr/bin/env python3
"""Generate rectilinear projected PL-link data from the signed Gauss codes.

Uses the same independent orthogonal layout as redraw.py. Subdivide every
projected segment at every crossing. Lift crossing visits to z=+1/-1
(over/under), ordinary bends to z=0. Keep the oriented source base point.
No source pixels enter the construction.

The output is a geometric witness; its Lean proof must not trust the
renderer or the Python assertions.
"""
import argparse
import json
from pathlib import Path
from redraw import panels, layout


def polygon_data(words, signs):
    vertices, arrows, crossings, coords, events, components = layout(words, signs)
    successor = {a: (j, b) for j, (a, b) in enumerate(arrows)}
    remaining = set(successor)
    result = [None] * len(words)
    while remaining:
        start = v = min(remaining)
        points = []
        component = None
        while v in remaining:
            remaining.remove(v)
            j, end = successor[v]
            i = components[j]
            if component is None:
                component = i
            assert component == i
            x, y = vertices[v]
            points.append([int(x), int(y), 0, 0, False])
            for _, visit in sorted(events[j]):
                x, y = coords[abs(visit)]
                points.append([int(x), int(y), 1 if visit > 0 else -1, visit,
                               abs(visit) in signs])
            v = end
        assert v == start
        # Rotate at the first *crossing visit* of the source word.
        off = next(j for j, p in enumerate(points) if p[3] == words[component][0])
        points = points[off:] + points[:off]
        assert [p[3] for p in points if p[3]] == words[component]
        result[component] = points
    assert all(result)
    return result


NAMES = {"A": "panelA", "B": "panelB", "C": "panelC", "D": "panelD",
         "C-twisted": "twistedC", "BC-common": "commonBC"}


def render_lean(data):
    def v(p):
        return "⟨" + ", ".join(str(x).lower() for x in p) + "⟩"
    s = """import KnotGeometry.PolygonRealization

/-! Generated exact integer coordinates. Run code/export_polygons.py
    --lean to reproduce; these are derived from the existing Gauss codes. -/
namespace KnotGeometry.Figure2Realizations

open PolygonRealization

"""
    for name, polys in data.items():
        lines = []
        for ps in polys:
            points = [("\n     " if i > 0 and i % 4 == 0 else "") + v(p)
                      for i, p in enumerate(ps[1:])]
            lines.append("⟨" + v(ps[0]) + ",\n    [" + ", ".join(points) + "]⟩")
        s += "def " + NAMES[name] + " : Link :=\n  [" + ",\n   ".join(lines) + "]\n\n"
    return s + "end KnotGeometry.Figure2Realizations\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = {name: polygon_data(words, set(signs))
            for name, (words, signs, framings) in panels().items()}
    if args.lean or args.check:
        rendered = render_lean(data)
        if args.check:
            path = Path(__file__).resolve().parents[1] / "Geometry/KnotGeometry/PolygonData.lean"
            assert path.read_text(encoding="utf-8") == rendered
            print("All six polygon data files reproduced exactly.")
        else:
            print(rendered, end="")
    else:
        for name, ps in data.items():
            print("POLYGON " + name + " " + json.dumps(ps, separators=(",", ":")))
