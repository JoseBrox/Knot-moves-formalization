#!/usr/bin/env python3
"""Generate rectilinear projected PL-link data from the signed Gauss codes.

Uses the same independent orthogonal layout as redraw.py. Subdivide every
projected segment at every crossing. Lift crossing visits to z=+1/-1
(over/under), ordinary bends to z=0. Keep the oriented source base point.
No source pixels enter the construction.

The output is a geometric witness; its Lean proof must not trust the
renderer or the Python assertions.
"""
import json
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


if __name__ == "__main__":
    for name, (words, signs, framings) in panels().items():
        data = polygon_data(words, set(signs))
        print("POLYGON " + name + " " + json.dumps(data, separators=(",", ":")))
