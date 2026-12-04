#!/usr/bin/env python3
"""Independent exact replay of the Figure 2 zero-twist candidate certificate.

The Lean source is the single source of truth for the three literal lists.
This implementation constructs the full rotation and face permutations rather
than using Lean's direct face-successor formula. No third-party dependencies.
"""
from ast import literal_eval
from collections import Counter
from pathlib import Path
import re


def load():
    source = (Path(__file__).resolve().parents[1] / "Lean/KnotMoves.lean").read_text(
        encoding="utf-8"
    )
    def read(name):
        match = re.search(r"^def " + name + r"\s*:[^=]*:=\s*(\[[^\]]*\])",
                          source, flags=re.MULTILINE)
        if match is None:
            raise ValueError(f"Missing literal list: {name}")
        return literal_eval(match.group(1))
    return read("initial"), set(read("positive")), read("certificate")


def faces(word, positive):
    n = len(word)
    assert 0 not in word and len(set(word)) == n
    assert set(word) == {-x for x in word}
    positions = {x: i for i, x in enumerate(word)}
    rotation, mate = {}, {}
    for x in positions:
        if x < 0:
            continue
        o, u = positions[x], positions[-x]
        cycle = [2*o+1, 2*u+1, 2*o, 2*u]
        if x not in positive:
            cycle.reverse()
        rotation.update(zip(cycle, cycle[1:] + cycle[:1]))
    for i in range(n):
        a, b = 2*i+1, 2*((i+1) % n)
        mate[a], mate[b] = b, a
    successor = {d: rotation[mate[d]] for d in mate}
    remaining = set(successor)
    cycles = []
    while remaining:
        start = min(remaining)
        f, d = [], start
        while d in remaining:
            f.append(d)
            remaining.remove(d)
            d = successor[d]
        assert d == start
        cycles.append(f)
    if n:
        assert len(cycles) == n//2 + 2, "Rotation system is not planar"
    return cycles, mate


def replay(word, positive, certificate):
    counts = Counter()
    initial_faces, _ = faces(word, positive)
    print(f"Initial: {len(word)//2} crossings, {len(initial_faces)} faces")
    for step, (k, dart) in enumerate(certificate, 1):
        cycles, mate = faces(word, positive)
        f, = [f for f in cycles if dart in f]
        assert len(f) == k, (step, k, f)
        labels = {abs(word[d//2]) for d in f}
        assert len(labels) == k
        edges = [(d//2, mate[d]//2) for d in f]
        levels = sorted(sum(word[i] > 0 for i in edge) for edge in edges)
        if k == 1:
            assert levels == [1]
        elif k == 2:
            assert levels == [0, 2]
            assert len(labels & positive) == 1
        elif k == 3:
            assert levels == [0, 1, 2]
            assert len({i for edge in edges for i in edge}) == 6
        else:
            raise AssertionError(f"Unexpected move type: {k}")
        if k == 3:
            for a, b in edges:
                word[a], word[b] = word[b], word[a]
        else:
            word = [x for x in word if abs(x) not in labels]
        counts[k] += 1
        faces(word, positive)
    assert not word, word
    print(f"Verified {sum(counts.values())} moves: "
          f"R1={counts[1]}, R2={counts[2]}, R3={counts[3]}; final word empty.")


if __name__ == "__main__":
    replay(*load())
