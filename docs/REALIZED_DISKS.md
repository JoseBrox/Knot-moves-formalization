# Actual rectangle crossing-disk controls

**Status:** exact rational geometric control of the fixed (m=0) polygon realizations, not a Lean theorem about their spanning disks or Kirby surgery. The polygon embeddings themselves and their signed crossings have already passed the Lean kernel audit. This control uses those actual integer coordinates, rather than a new source transcription.

## Explicit disk graphs

For panel A take the blue rectangle $20\le x\le40,\ 80\le y\le210$. At the indicated grid points use these heights:

| y | x=20 | x=40 |
|---:|---:|---:|
| 80 | 0 | 0 |
| 90 | 1/12 | 1 |
| 100 | 1/6 | −1 |
| 200 | 1 | −1 |
| 210 | 0 | 0 |

For panel C take the red rectangle $30\le x\le80,\ 100\le y\le120$, with the following heights:

| y | x=30 | x=40 | x=50 | x=60 | x=70 | x=80 |
|---:|---:|---:|---:|---:|---:|---:|
| 100 | 0 | −1 | −1 | 1 | 1/2 | 0 |
| 110 | 0 | 1/2 | −1 | 1 | 1 | −1 |
| 120 | 0 | 1 | 1 | 1 | 1 | 0 |

Interpolate bilinearly in each grid rectangle. The pieces agree along common edges, giving a continuous function h on the whole rectangle. The graph map $(x,y)\mapsto(x,y,h(x,y))$ is a homeomorphism onto its image, with the planar projection as inverse. Thus the image is an embedded topological disk. In particular, extend h continuously to the plane by clamping x and y to the rectangle. The ambient vertical shear $(x,y,z)\mapsto(x,y,z-h(x,y))$, with inverse obtained by adding h, flattens the disk. It need not be smooth.

The exact control checks that the graph boundary equals the designated blue/red polygon: each rectilinear polygon edge is split at the grid lines, its endpoint heights agree, and all boundary grid segments occur exactly once.

## Complete segment-intersection calculation

The other components are rectilinear in projection. Split each spatial edge at every grid line it meets. Within each resulting segment whose midpoint is in the rectangle, one planar coordinate is constant and the other stays in a single grid interval. Consequently the restriction of h to this segment is affine in the edge parameter, even though h is bilinear on a cell. The height difference z−h is affine, so its unique zero in a segment is determined by the two endpoint values. Exact rational arithmetic therefore determines *all* intersections. The checker also tests grid endpoints of outside segments for possible boundary intersections and rejects zero endpoint differences. Each listed intersection is strictly interior to a segment with a nonzero signed height-difference change, and lies in the disk interior.

| Panel | Component (1-based) | Edge (0-based) | Edge parameter | Spatial point | Sign of z−h change |
|---|---:|---:|---:|---|---:|
| A | 1 | 44 | 1/2 | (30, 200, 0) | + |
| A | 2 | 69 | 10/23 | (30, 2200/23, 0) | − |
| C | 1 | 33 | 1/2 | (55, 110, 0) | + |
| C | 1 | 58 | 2/5 | (40, 108, 1/5) | − |
| C | 1 | 67 | 1/3 | (220/3, 110, 1/3) | + |

For A there is one passage of each black component, opposite relative signs, and none of the red component. For C there are exactly three passages of the black component, algebraic sum +1 in the upward graph-normal convention. Changing the disk orientation reverses all signs, so the orientation-independent absolute algebraic counts agree with the surgery calculations. These are geometric PL sign changes, not claims about smooth transversality at a nonsmooth disk.

Reproduce with:

```sh
python3 code/check_realized_disks.py
```

The computation reads the kernel-checked declarations in [PolygonData.lean](../Geometry/KnotGeometry/PolygonData.lean), uses only standard-library fractions, and checks the full list of exact answers. The same calculation was independently run with rational arithmetic on the GitHub-returned coordinate data before the script was added.

## Remaining formal obligations

Turn this calculation into a small real-parameter Lean disk checker (piecewise affine restrictions of the bilinear interpolation, clipping by grid-line parameters, boundary coverage), give the disk graphs marked bicollars or smooth equivalents, identify the twist and bridge replacements in these coordinates, and relate the marked box collars to every integer exponent. Then transport the actual tube parametrizations and compute their integer framings. The present disk calculation is source-specific geometric evidence; it does not supply those formal soundness or surgery equivalence theorems.
