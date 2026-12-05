# Geometric filling infrastructure (P8)

This is a standalone mathlib project. The signed-diagram checker in `Lean/` continues to use only Lean's own libraries. No diagram word is identified with a geometric link by definition.

## Verified statements

In [Surgery.lean](KnotGeometry/Surgery.lean) let the solid torus be the product of the closed unit disk in ℂ and the unit circle in ℂ, with the ordinary metric subspace and product topologies. The actual homeomorphism is `(z,w) ↦ (conj(w) * z,w)`, with inverse `(z,w) ↦ (w*z,w)`. Both coordinate maps extend to smooth real maps on ℂ × ℂ. The quotient gluing theorem `changeGluing` uses the ordinary quotient topology of a topological sum and identifies spaces by an exterior homeomorphism respecting the attaching maps. It does not assume a manifold theorem.

The gluing of two solid tori uses filling boundary coordinates (v,u), meridian then longitude. In the exterior, the disk-boundary factor is the removed unknot's preferred longitude, and the second factor is its meridian. The meridional attaching map is (u,v); the +1 and -1 attaching maps are (vu,v) and (conj(v)u,v), respectively. These coordinates are checked by Lean. The induced quotient maps reduce both to meridional filling.

[SphereFilling.lean](KnotGeometry/SphereFilling.lean) identifies the meridional quotient with the bidisk boundary `max ‖z‖ ‖w‖ = 1` by a continuous bijection from a compact space to a Hausdorff space, then explicitly constructs the radial homeomorphism with the standard Euclidean sphere `‖z‖² + ‖w‖² = 1`. The two end declarations are `plusOneSphere` and `minusOneSphere`, actual mathlib `Homeomorph` values.

## Additional verified geometric lemmas

[LinkFilling.lean](KnotGeometry/LinkFilling.lean) generalizes the gluing homeomorphism to different exterior types. It restricts an ambient homeomorphism to the complement of an arbitrary deleted set and proves that the transported set is its actual image. Its end declaration `plusOneWithOthers` gives a homeomorphism between the +1 and meridional fillings when other deleted regions and attaching maps are transported by the solid-torus twist. The geometric identification of those regions with framed tubular neighborhoods and the integer framing-change formula remain separate.

[HeightIsotopy.lean](KnotGeometry/HeightIsotopy.lean) proves that two continuous lifts of the same planar projection, with the same strict height ordering on each projection fibre, are joined by linear interpolation of heights. The interpolated maps are jointly continuous in time and the domain, injective at every time, and homeomorphisms onto their actual images for a compact domain and a Hausdorff projection space. This is an isotopy through embeddings for a fixed projection, **not** an ambient isotopy extension theorem or a theorem relating different Gauss codes.

[Follow-up CI run 47467882781](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47467882781) accepted these two modules and their eight additional audited declarations. The axiom sets are subsets of the three allowed axioms.

[FramedFilling.lean](KnotGeometry/FramedFilling.lean) defines `FramedTubes` by continuous injective parametrizations of solid tori in an ambient topological space, with disjoint images and open interiors. The exterior is the actual complement of those interiors. `Filled` attaches a disjoint union of solid tori by swapping the filling meridian with the original framed longitude. Lean proves that every attaching point lies in the exterior and that the actual quotient filling is invariant under ambient homeomorphisms carrying all parametrized tubes (`filledPush`). It also proves `restoredHomeo`: attaching the original tubes without swapping restores the original compact Hausdorff ambient space for finite index sets. The latter is a continuous-bijection proof using compactness of the closed exterior and the finite union of compact pieces. The framing is encoded in the tube parametrization; a numerical framing theorem relative to the preferred longitude of the core knot remains necessary.

[Audit 47468666022](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47468666022) passed all four new audited declarations and the earlier geometric tests. No topological invariance axiom is included in the definition of a tube system.

[AmbientRotation.lean](KnotGeometry/AmbientRotation.lean) proves an actual smooth ambient diffeomorphism of the standard real vector space ℂ × ℝ. Given any smooth real angle function of squared radius and height, the map multiplies the complex coordinate by its unit phase and preserves those two arguments. Its inverse is the rotation with the negative angle. Explicit smooth-transition cutoffs specialize it to a family `cylinderTwist (n : ℤ) (t : ℝ)` supported in squared radius ≤ 4 and height between −2 and 2. At t=0 it is the identity; at every time the central axis is fixed, and at t=1 the inner core (squared radius ≤ 3 and height in [−1,1]) is fixed because the angle there is 2πn. The straight-strand endpoint formula and joint continuity are checked. The smooth structures are the standard mathlib ones, not structures defined by transporting along the desired result. This formalizes the ambient map used in the paper-level twist lemma; identifying the actual diagram tangle and its framing with these cylinder coordinates is still open.

[Audit 47469274005](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47469274005) passed all eight new end declarations, using only the three permitted axioms. Earlier geometric declarations also passed again.

[SlabMoves.lean](KnotGeometry/SlabMoves.lean) provides actual ambient maps for local moves. For continuous functions a,b with values in (0,1), a piecewise-linear increasing vertical warp sends the graph (p,a(p)) to (p,b(p)) and fixes z outside [0,1]. Its inverse exchanges a and b. A jointly smooth planar motion, with a jointly smooth inverse, extends to a smooth diffeomorphism of three-space by applying its time parameter times a height cutoff; the map preserves height. A concrete class of planar graph shears is supplied. The composed graph motion raises the graph to the middle of the slab, moves it by the planar motion, and lowers it to the target graph height. It is an actual ambient homeomorphism fixing the slab exterior, and `graphMotion_filling` proves invariance of the actual framed-tube quotient under its transport. A specified smooth planar motion and an isolated slab graph are hypotheses: the module does not assert that every combinatorial overpass detour or Reidemeister move has such data. The vertical warp is only topological, not claimed smooth.

[Audit 47472051885](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47472051885) accepted all ten new end declarations with exactly the three permitted axioms. The earlier failed algebra/elaboration checks were repaired.

## Reproduction and trust

Lean 4.19.0, mathlib exact revision [c44e0c8ee63ca166450922a373c7409c5d26b00b](https://github.com/leanprover-community/mathlib4/commit/c44e0c8ee63ca166450922a373c7409c5d26b00b). The audit uses the standard pinned mathlib library and its precompiled cache, rather than recompiling all of mathlib from source. Imports are analysis (complex numbers, calculus, real square root, finite-dimensional compactness), topology (Hausdorff/quotient/homeomorphism lemmas), and ordinary proof tactics. See the [CI workflow](../.github/workflows/verify-geometry.yml) for the exact commands.

```sh
cd Geometry
lake update
lake build
```

[Successful CI run 47465091579](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47465091579) on commit [85ba912](https://github.com/JoseBrox/Knot-moves-formalization/commit/85ba9123b5bad3477f59c613d164dfad9ef51711) accepted both source modules. All 13 audited end declarations list exactly `propext`, `Classical.choice`, and `Quot.sound`. The workflow runs the Lean elaborator and kernel, and checks the transitive axiom report.

## Limits

These are topological filling homeomorphisms, not yet a diffeomorphism theorem for a glued smooth manifold. The coordinate smoothness statements and the actual ambient cylinder diffeomorphisms do not prove compatibility of smooth quotient atlases. An arbitrary knot diagram has not been realized as a framed embedded link and then connected to these attaching maps. The general complement-transport and compatible-height results above supply some of the necessary geometric infrastructure. No isotopy, blow-down or cancellation soundness theorem for the Figure 2 word calculus is claimed here. The next steps are the geometric realization, framed surgery interpretation, local move soundness, smooth gluing, and final composition; see [the master plan](../docs/PLAN.md).
