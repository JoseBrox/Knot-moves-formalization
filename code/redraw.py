#!/usr/bin/env python3
"""Independent control drawings from the Lean signed Gauss codes, without source pixels.

Spherogram computes the orthogonal layout; we read the Gauss data back from
its actual oriented line segments and crossing assignments before drawing SVG.
No simplification is performed for these control drawings.
"""
from pathlib import Path
import argparse
import ast
import re
import random
from collections import Counter
import math
from check_panels import read_list
from check_certificate import load
from spherogram import Crossing, Link
from spherogram.links.orthogonal import OrthogonalLinkDiagram

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "data" / "redraws"
COLORS = ("#20242a", "#59636d", "#2463b1", "#bd3146")


def panels():
    u = read_list("upperPre") + read_list("upperPost") + [-50, 51]
    l = (read_list("lowerPre") + read_list("lowerMid") +
         read_list("lowerPost") + [52, -53])
    red, p = read_list("redB"), read_list("positiveB")
    w, q, _ = load()
    data = {
        "A": ([u, l, read_list("blue"), red], sorted(p + [50, 51]), [0, 0, 0, 1]),
        "B": ([read_list("blackB"), red], p, [0, 1]),
        "C": ([read_list("blackC"), read_list("redC")], read_list("positiveC"), [0, 1]),
        "D": ([w], sorted(q), [-1]),
    }
    # The derived PL disk-twist diagram is a new, substantive control.
    source = ROOT / "Lean" / "Figure2Blowdown.lean"
    if source.exists():
        def read(name):
            m = re.search(r"^def " + name + r"\s*:[^=]*:=\s*(\[[^\]]*\])", source.read_text(), re.M)
            assert m, name
            return ast.literal_eval(m[1])
        data["C-twisted"] = ([read("blownWord")], read("blownPositive"), [-1])
    source = ROOT / "Lean" / "Figure2Isotopy.lean"
    if source.exists():
        def read_common(name):
            m = re.search(r"^def " + name + r"\s*:[^=]*:=\s*(\[[^\]]*\])", source.read_text(), re.M)
            assert m, name
            return ast.literal_eval(m[1])
        data["BC-common"] = ([read_common("commonBlack"),read_common("commonRed")],
                             read_common("commonPositive"),[0,1])
    return data


def cyclic_key(w):
    w = tuple(w)
    return min(w[i:] + w[:i] for i in range(len(w))) if w else ()


def make_link(words, positive):
    """Spherogram uses CCW order and slot zero is the incoming under-strand.
    The Lean sign is the determinant in image (y-down) coordinates.
    Hence a Lean positive crossing has Spherogram sign -1.
    """
    visits = [v for word in words for v in word]
    assert len(visits) == len(set(visits)) and set(visits) == {-v for v in visits}
    assert 0 not in visits
    cs = {i: Crossing(i) for i in sorted({abs(v) for v in visits})}
    slots = {}
    for i, c in cs.items():
        cycle = [(-i, 0), (i, 0), (-i, 1), (i, 1)]
        if i not in positive:
            cycle = [cycle[0], cycle[3], cycle[2], cycle[1]]
        for j, dart in enumerate(cycle):
            slots[dart] = (c, j)
        c.make_tail(0)
        c.make_tail(1 if i in positive else 3)
        c.orient()
    for word in words:
        for x, y in zip(word, word[1:] + word[:1]):
            c, i = slots[x, 1]
            d, j = slots[y, 0]
            c[i] = d[j]
    link = Link(list(cs.values()))
    assert link.is_planar() and len(link.crossings) == len(cs)
    assert {c.label for c in link.crossings if c.sign == -1} == set(positive)
    assert Counter(map(cyclic_key, words)) == Counter(
        cyclic_key([e.crossing.label if e.is_over_crossing() else -e.crossing.label
                    for e in comp]) for comp in link.link_components
    ), "Spherogram round trip changed an oriented component"
    return link


def intersection(a, b, c, d):
    """Exact intersection of two open axis-aligned segments (or None)."""
    if a[0] == b[0] and c[1] == d[1]:
        a, b, c, d = c, d, a, b
    if a[1] == b[1] and c[0] == d[0]:
        x, y = c[0], a[1]
        if min(a[0], b[0]) < x < max(a[0], b[0]) and min(c[1], d[1]) < y < max(c[1], d[1]):
            return x, y
    return None


def layout(words, positive):
    random.seed(0)
    diag = OrthogonalLinkDiagram(make_link(words, positive))
    vertices, arrows, crossings = diag.plink_data()
    vertices = [tuple(v) for v in vertices]
    segments = [(vertices[a], vertices[b]) for a, b in arrows]
    assert all(a != b and (a[0] == b[0] or a[1] == b[1]) for a, b in segments)
    # Independently enumerate geometric intersections, not just Spherogram's list.
    seen = {}
    for i, (a, b) in enumerate(segments):
        for j in range(i):
            c, d = segments[j]
            pt = intersection(a, b, c, d)
            if pt is not None:
                seen[frozenset((i, j))] = pt
            else:
                # Reject collinear overlaps and any endpoint hitting another
                # segment interior (unless it is the common bend itself).
                if a[0] == b[0] == c[0] == d[0]:
                    assert max(min(a[1], b[1]), min(c[1], d[1])) >= min(max(a[1], b[1]), max(c[1], d[1]))
                if a[1] == b[1] == c[1] == d[1]:
                    assert max(min(a[0], b[0]), min(c[0], d[0])) >= min(max(a[0], b[0]), max(c[0], d[0]))
                for (x, y), (v, w) in [(a,(c,d)), (b,(c,d)), (c,(a,b)), (d,(a,b))]:
                    assert not (v[0] == w[0] == x and min(v[1], w[1]) < y < max(v[1], w[1]))
                    assert not (v[1] == w[1] == y and min(v[0], w[0]) < x < max(v[0], w[0]))
    assert len(seen) == len(crossings)
    events = [[] for _ in arrows]
    coords = {}
    positive_readback = set()
    for under, over, virtual, label in crossings:
        assert not virtual and label not in coords
        pt = seen.pop(frozenset((under, over)))
        coords[label] = pt
        for j, sign in [(under, -1), (over, 1)]:
            a, b = segments[j]
            distance = abs(pt[0] - a[0]) + abs(pt[1] - a[1])
            events[j].append((distance, sign * label))
        a, b = segments[over]
        c, d = segments[under]
        if (b[0]-a[0])*(d[1]-c[1]) - (b[1]-a[1])*(d[0]-c[0]) > 0:
            positive_readback.add(label)
    assert not seen and len(set(coords.values())) == len(coords)
    assert positive_readback == set(positive), (positive_readback, set(positive))
    # Reconstruct the oriented curves by their geometric bend graph.
    assert len(set(vertices)) == len(vertices), "Coincident bends"
    successor = {a: (j, b) for j, (a, b) in enumerate(arrows)}
    assert len(successor) == len(arrows) == len(vertices)
    assert {b for a, b in arrows} == set(successor)
    remaining = set(successor)
    input_indices = {cyclic_key(w): i for i, w in enumerate(words)}
    colors = {}
    readback = []
    while remaining:
        start = v = min(remaining)
        arc, word = [], []
        while v in remaining:
            remaining.remove(v)
            j, v = successor[v]
            arc.append(j)
            word.extend(x for _, x in sorted(events[j]))
        assert v == start
        i = input_indices[cyclic_key(word)]
        readback.append(cyclic_key(word))
        for j in arc:
            colors[j] = i
    assert Counter(readback) == Counter(map(cyclic_key, words))
    return vertices, arrows, crossings, coords, events, colors


def svg(name, words, positive, framings, drawing):
    vertices, arrows, crossings, coords, events, components = drawing
    palette = [COLORS[0]] if name == "D" else (
        [COLORS[0], COLORS[3]] if name in ("B","C","BC-common") else list(COLORS))
    # The grid is generated solely from the Gauss code by Spherogram.
    # Do not change layout using the source image.
    scale, margin = 3.2, 20
    xmin, ymin = map(min, zip(*vertices))
    xmax, ymax = map(max, zip(*vertices))
    width = max(440 if name == "BC-common" else 340, round((xmax - xmin) * scale + 2 * margin))
    height = round((ymax - ymin) * scale + 2 * margin + 56)
    def xy(p):
        return margin + (p[0] - xmin) * scale, margin + (p[1] - ymin) * scale + 38
    def line(x1, y1, x2, y2, color):
        return (f'<path d="M{x1:.1f} {y1:.1f} L{x2:.1f} {y2:.1f}" '
                f'stroke="{color}" stroke-width="2.8" stroke-linecap="round" fill="none"/>')
    parts = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" width="{width}" height="{height}" role="img">',
             f'<title>Panel {name}, m=0 — reconstructed from signed Gauss code</title>',
             '<rect width="100%" height="100%" rx="6" fill="white"/>',
             f'<text x="{margin}" y="22" font-family="sans-serif" font-size="15" font-weight="bold" fill="#20242a">Panel {name} · m=0 · Gauss-code control</text>']
    legend = " / ".join(f"{i+1}: {f:+d}" for i, f in enumerate(framings))
    parts.append(f'<text x="{margin}" y="39" font-family="sans-serif" font-size="11" fill="#48515b">Framings by component: {legend}</text>')
    for i, (j, k) in enumerate(arrows):
        a, b = vertices[j], vertices[k]
        length = abs(a[0] - b[0]) + abs(a[1] - b[1])
        def at(t):
            return xy((a[0] + (b[0]-a[0])*t/length, a[1] + (b[1]-a[1])*t/length))
        start = 0.0
        # The under-strand gap is symmetric and cannot touch an endpoint
        # or another crossing (orthogonal grid spacing is 10).
        for dist, label in sorted(events[i]):
            if label < 0:
                gap = 1.65
                assert dist-gap > start and dist+gap < length
                parts.append(line(*at(start), *at(dist-gap), palette[components[i]]))
                start = dist+gap
        parts.append(line(*at(start), *at(length), palette[components[i]]))
    for label, pt in sorted(coords.items()):
        x, y = xy(pt)
        parts.append(f'<text x="{x+4.5:.1f}" y="{y-4.5:.1f}" font-family="sans-serif" font-size="9" fill="#606c7a">{label}</text>')
    parts.append('</svg>')
    return "\n".join(parts) + "\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit", action="store_true", help="emit SVG and preview PNG for review via CI logs")
    parser.add_argument("--check", action="store_true", help="compare regenerated files to committed ones")
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    for name, (words, signs, framings) in panels().items():
        drawing = layout(words, signs)
        rendered = svg(name, words, signs, framings, drawing)
        path = OUT / (name + ".svg")
        if args.check:
            assert path.read_text(encoding="utf-8") == rendered, path
        else:
            path.write_text(rendered, encoding="utf-8")
        print(f"Panel {name}: {sum(map(len, words))//2} crossings; {len(words)} components; exact geometric Gauss round trip passed")
        if args.emit:
            import base64
            import cairosvg
            print(f"SVG_BEGIN {name}")
            print(rendered, end="")
            print(f"SVG_END {name}")
            png = cairosvg.svg2png(bytestring=rendered.encode())
            data = base64.b64encode(png).decode()
            print(f"PNG_BEGIN {name}")
            for i in range(0, len(data), 4096):
                print(data[i:i+4096])
            print(f"PNG_END {name}")


if __name__ == "__main__":
    main()
