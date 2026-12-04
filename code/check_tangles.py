#!/usr/bin/env python3
"""Independent exact check of the parametric Figure 2 certificate.

The Lean source is the single source of truth for the tangle, braids and
moves. This checker constructs the entire rotation system, including an
exterior vertex for the four ends, rather than following Lean's open darts.
The finite checks are not a substitute for the Lean induction on exponents.
"""
from ast import literal_eval
from collections import Counter
from pathlib import Path
import re
from check_certificate import load, faces as closed_faces

SOURCE = (Path(__file__).resolve().parents[1] / "Lean/Figure2.lean").read_text(
    encoding="utf-8"
)


def tangle(literal):
    a, b, p = literal_eval("(" + literal + ")")
    return (tuple(a), tuple(b)), frozenset(p)


def read_tangle(name):
    m = re.search(r"^def " + name + r" : Tangle :=\s*⟨([^⟩]+)⟩", SOURCE, re.M)
    assert m, name
    return tangle(m[1])


def read_braid(name):
    m = re.search(r"^def " + name + r" : Braid := \[([^\]]+)\]", SOURCE, re.M)
    assert m, name
    gens = {".s1": 1, ".s2": 2, ".s1Inv": -1, ".s2Inv": -2}
    return tuple(gens[g.strip()] for g in m[1].split(","))


def read_moves(name):
    body = SOURCE.split("def " + name + " : List Move :=", 1)[1]
    body = body.split("\n\ndef ", 1)[0].split("\n\nset_option", 1)[0]
    pat = r"\.(fwd|rev) (\d+) \((-?\d+), (true|false)\)(?:\s*⟨([^⟩]+)⟩)?"
    result = []
    for direction, k, x, out, target in re.findall(pat, body):
        assert (direction == "rev") == bool(target)
        result.append((direction, int(k), (int(x), int(out == "true")),
                       tangle(target) if target else None))
    assert len(result) == body.count(".fwd") + body.count(".rev")
    return result


def normalize(arcs, pos):
    names = {}
    out = []
    for arc in arcs:
        word = []
        for x in arc:
            assert x
            v = names.setdefault(abs(x), len(names) + 1)
            word.append(v if x > 0 else -v)
        out.append(tuple(word))
    return tuple(out), frozenset(names[x] for x in pos if x in names)


def attach(gens, diagram):
    arcs, pos = diagram
    order, words, positive = [0, 1, 2], [[], [], []], set()
    for n, gen in enumerate(gens, 1):
        k = abs(gen) - 1
        a, b = order[k:k + 2]
        o, u = (a, b) if gen > 0 else (b, a)
        words[o].append(n)
        words[u].append(-n)
        if ((a == 2) != (b == 2)) == (gen > 0):
            positive.add(n)
        order[k:k + 2] = b, a
    assert order == [0, 1, 2], "Braid is not pure"
    n = len(gens)
    a, b = (tuple((abs(x) + n) * (1 if x > 0 else -1) for x in w)
            for w in arcs)
    return normalize((a + tuple(reversed(words[1])),
                      tuple(words[2]) + b + tuple(reversed(words[0]))),
                     positive | {x + n for x in pos})


def rotation_faces(diagram):
    arcs, pos = diagram
    visits = arcs[0] + arcs[1]
    assert len(set(visits)) == len(visits) and 0 not in visits
    assert set(visits) == {-x for x in visits}
    assert pos <= {abs(x) for x in visits}
    rotation, mate = {}, {}
    for x in visits:
        if x < 0:
            continue
        cycle = [(x, 1), (-x, 1), (x, 0), (-x, 0)]
        if x not in pos:
            cycle.reverse()
        rotation.update(zip(cycle, cycle[1:] + cycle[:1]))
    # Contract the complementary disk to one exterior vertex. Its cyclic
    # order is A-start, B-end, A-end, B-start, in our rotation convention.
    cycle = [(0, i) for i in [0, 3, 1, 2]]
    rotation.update(zip(cycle, cycle[1:] + cycle[:1]))
    for i, arc in enumerate(arcs):
        start = [(0, 2*i)] + [(x, 1) for x in arc]
        end = [(x, 0) for x in arc] + [(0, 2*i+1)]
        for a, b in zip(start, end):
            mate[a], mate[b] = b, a
    successor = {d: rotation[mate[d]] for d in mate}
    remaining, cycles = set(successor), []
    while remaining:
        start = min(remaining)
        f, d = [], start
        while d in remaining:
            f.append(d)
            remaining.remove(d)
            d = successor[d]
        assert d == start
        cycles.append(f)
    # V=c+1, E=2c+2; connected because each open arc hits the exterior.
    assert len(cycles) == len(visits)//2 + 3, "Nonplanar tangle"
    return cycles, mate


def move(diagram, k, dart):
    arcs, pos = diagram
    cycles, mate = rotation_faces(diagram)
    f, = [f for f in cycles if dart in f]
    assert len(f) == k and all(x != 0 for x, _ in f), (k, f)
    labels = {abs(x) for x, _ in f}
    assert len(labels) == k
    edges = [(x, mate[x, out][0]) for x, out in f]
    levels = sorted((x > 0) + (y > 0) for x, y in edges)
    if k == 1:
        assert levels == [1]
    elif k == 2:
        assert levels == [0, 2] and len(labels & pos) == 1
    elif k == 3:
        assert levels == [0, 1, 2]
        assert len({x for edge in edges for x in edge}) == 6
    else:
        raise AssertionError(k)
    if k == 3:
        swap = {x: y for a, b in edges for x, y in [(a, b), (b, a)]}
        out = tuple(tuple(swap.get(x, x) for x in arc) for arc in arcs)
    else:
        out = tuple(tuple(x for x in arc if abs(x) not in labels) for arc in arcs)
    result = normalize(out, pos)
    rotation_faces(result)
    return result


def replay(diagram, moves):
    counts = Counter()
    rotation_faces(diagram)
    for direction, k, dart, target in moves:
        if direction == "fwd":
            diagram = move(diagram, k, dart)
        else:
            assert move(target, k, dart) == diagram
            diagram = target
        counts[direction, k] += 1
    return diagram, counts


def close(outside, inside):
    (a, b), p = outside
    (c, d), q = inside
    n = max(abs(x) for x in a + b)
    def shift(w):
        return tuple((abs(x) + n) * (1 if x > 0 else -1) for x in w)
    return shift(c) + a + shift(d) + b, p | {x + n for x in q}


if __name__ == "__main__":
    right, outside = read_tangle("right"), read_tangle("outside")
    plus, minus = read_braid("fullPlus"), read_braid("fullMinus")
    assert plus == (1, 2)*3 and minus == tuple(-g for g in reversed(plus))
    start = attach(plus, right)
    end, counts = replay(start, read_moves("plusCertificate"))
    assert end == right and sum(counts.values()) == 24
    print("Positive full twist: 24 local moves verified", dict(sorted(counts.items())))
    end, counts = replay(attach(minus, start), read_moves("cancellationCertificate"))
    assert end == right and counts == Counter({("fwd", 2): 6})
    print("Inverse cancellation: 6 R2 moves verified")
    w, p, _ = load()
    z, q = close(outside, right)
    assert normalize((tuple(w),), p) == normalize((z,), q)
    print("Zero-twist closure matches original signed word")
    # Smoke check for the explicit braid evaluation; the universal statement
    # is proved in Lean by induction, not by these five examples.
    for exponent in range(-2, 3):
        t = right
        for _ in range(abs(exponent)):
            t = attach(minus if exponent < 0 else plus, t)
        rotation_faces(t)
        w, p = close(outside, t)
        closed_faces(list(w), p)
    print("Five representative closed diagrams are planar")
