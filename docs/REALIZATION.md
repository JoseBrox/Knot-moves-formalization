# Geometric realization of the signed diagrams (P8)

## Verified scope

All four candidate source panels at m=0, plus the 32-crossing disk-twisted C and 22-crossing common B/C diagrams, have actual **unframed polygonal link realizations** in real three-space. The exact coordinates are generated from the independent Spherogram layouts. Lean proves an embedding theorem and the signed crossing characterization for these coordinates, and compares the resulting component words and positive-label sets to the original Lean declarations. No theorem assumes the renderer is correct. The integer surgery coefficients remain metadata at this stage: the numerical framings must still be realized as actual framed tube parametrizations.

| Diagram | Number of polygon vertices | Components | Crossings |
| --- | ---: | ---: | ---: |
| A | 156 | 4 | 53 |
| B | 144 | 2 | 49 |
| C | 92 | 2 | 29 |
| D | 74 | 1 | 23 |
| C-twisted | 102 | 1 | 32 |
| BC-common | 66 | 2 | 22 |

The actual geometric realizations are independent of the source pixels. The original paper's transcription fidelity and marked box identification are still subject to the source audit. The original six SVGs are the projections of the same coordinate layouts, with underpass gaps added for display.

## Parameter space and map

[PolygonCycle.lean](../Geometry/KnotGeometry/PolygonCycle.lean) defines the domain of an n+1-edge polygon independently: quotient the product of Fin(n+1) and the closed real unit interval by identifying the endpoint of each edge with the start of the cyclic successor. The quotient map to AddCircle of period n+1 sends (i,t) to i+t modulo the period. Every class has a representative with 0 ≤ t < 1; two such representatives have the same additive-circle coordinate iff their index and parameter agree. Surjectivity follows by taking a half-open representative of the additive circle and its integer floor. Compactness and the Hausdorff property give a homeomorphism, composed with mathlib's ordinary circle homeomorphism. The disjoint union of components therefore has the usual topology of a finite union of circles; its topology is not defined through the spatial image.

[PolygonRealization.lean](../Geometry/KnotGeometry/PolygonRealization.lean) defines each spatial edge by the genuine affine interpolation of its two integer vertices, cast to real coordinates. The maps agree at cyclic seams and are continuous by quotient topology. A finite checker tests the following:

1. Each projected edge is nondegenerate and rectilinear.
2. For every two distinct edges, their x or y coordinate intervals are strictly separated, or the overlap forces both parameters to be at endpoints. The latter is checked using integer interval bounds and varying coordinates.
3. Distinct vertices have distinct spatial coordinates. They coincide in projection iff they have opposite nonzero signed labels. Each nonzero label has its opposite, and no nonzero signed label occurs twice.
4. At a paired projected vertex the heights are unequal and ordered by the over/under visit. The determinant of the outgoing planar tangents is nonzero and agrees with the prescribed handedness. At each crossing the incoming/outgoing planar directions are positively collinear.

The real lemmas prove that an affine coordinate lies in its endpoint range for every real unit-interval parameter. If two ranges touch in one value which is an endpoint of a nonconstant affine coordinate, the parameter must be 0 or 1. Thus the distinct-edge collision test applies to all points, not just vertices. The same-edge projected map is injective by nondegeneracy. Using half-open representatives, every distinct projected coincidence must be at two marked start vertices. The spatial separation condition excludes spatial collisions. A compact-to-Hausdorff argument gives the homeomorphism from a finite disjoint union of ordinary circles to the actual compact image. The integer determinants/dot products are proved equal after casting to real tangent-vector expressions. The theorem `signed_crossings` characterizes all and only actual distinct projected coincidences.

## Exact connection to the original code

[PolygonData.lean](../Geometry/KnotGeometry/PolygonData.lean) contains the six coordinate lists. For every projected crossing both strands are subdivided at that position, and the corresponding visits are lifted to z=+1 and z=−1; ordinary bends have z=0. The order of each polygon is the oriented traversal of that component, based at the first visit of the original word. The `words` function extracts nonzero visits in that order. The `positiveLabels` function extracts the positively handed over-visits. The six declarations in [Figure2Realizations.lean](../Geometry/KnotGeometry/Figure2Realizations.lean) contain the actual polygons, a proof of the real geometry hypotheses from the finite checker, and exact equalities of the component words and the sets of positive labels to the original Lean declarations. The `RealizedProjection.embedding` map is a homeomorphism of a finite disjoint union of ordinary unit circles onto the actual image in real three-space.

The [kernel audit](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47472083381) passed on commit [f735443](https://github.com/JoseBrox/Knot-moves-formalization/commit/f735443052f3fcdb718b862beb40e51297c00ee7); all sixteen new end declarations use only the permitted axioms (see the [ledger](../results/STATUS.md)). The data generator [export_polygons.py](../code/export_polygons.py) reruns the same orthogonal layout independently of Lean and of the source image, and emits the same data. The [regeneration audit](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47471423450) passed.

## Reproduce

From the repository root, with the pinned redraw requirements installed:

```sh
PYTHONHASHSEED=0 python3 code/export_polygons.py --check
cd Geometry
lake update
lake build
```

The geometry Lake project compiles the necessary original diagram modules directly from ../Lean. It does not duplicate their words. The diagram proof remains a separate mathlib-free development.

## Remaining geometric work

- The checker here is for closed rectilinear projected polygonal links with all crossings subdivided. It proves actual unframed PL realizations, not a general uniqueness theorem for planar diagrams or an ambient isotopy theorem. It does not identify a particular face or relative disk of an arbitrary checker state.
- The all-integer families need compatible marked disk/box realizations and geometric insertion of the actual pure braid in those slots. The finite zero-twist realizations and the all-integer combinatorial chain do not imply this by themselves.
- The checked elementary and detour moves need geometric local witnesses (including their disk and collar hypotheses), with actual ambient maps and transported framing. The separate verified slab and cylinder maps are reusable geometric infrastructure, not proofs that each word move satisfies their hypotheses.
- Construct actual framed tubes and identify the integer surgery coefficients relative to the preferred longitudes; establish the actual local blow-down and bridge cancellation and compatible smooth gluing. The geometry project already defines actual tube filling spaces and proves transport and ±1 endpoint homeomorphisms, but no final smooth surgery theorem is claimed.
