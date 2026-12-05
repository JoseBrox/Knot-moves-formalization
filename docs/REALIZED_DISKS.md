# Actual rectangle crossing-disk controls

**Status:** the exact rational control below is now supplemented by kernel-checked real-parameter graph-disk theorems. The marked product bicollars are now kernel checked; their comparison with the surgery moves remains open. The polygon embeddings themselves and their signed crossings have already passed the Lean kernel audit. This control uses those actual integer coordinates, rather than a new source transcription.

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

The graph-disk checker is now implemented and verified in [GraphDisks.lean](../Geometry/KnotGeometry/GraphDisks.lean), [PanelDisks.lean](../Geometry/KnotGeometry/PanelDisks.lean), and [PanelDiskData.lean](../Geometry/KnotGeometry/PanelDiskData.lean). Each ramp product is affine on the certified rectilinear pieces, and exact rational endpoint/root checks prove the full real-parameter intersection theorem. The actual graph perimeters equal the designated component images, in both directions. The actual ambient flattening is a homeomorphism; [the Lean audit](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47477566644) passed with the three permitted axioms. Root claims check the signs of the endpoint height differences and their affine restriction; no smooth transversality at a nonsmooth grid disk is inferred.

Remaining: construct marked bicollars or smooth equivalents, identify the twist and bridge replacements in these coordinates, relate the marked box collars to every integer exponent, and transport the actual tube parametrizations and compute their integer framings. Neither the independent Python calculation nor the new exact Lean graph-disk theorems alone supplies the surgery equivalence theorem.

## Marked collar intervals (prompt 7)

In graph-flattened coordinates take the closed slab over each rectangle with |z−h(x,y)| ≤ 1/10. The entire intersections with the other polygon components are exactly the following closed intervals (the disk-boundary component itself is not part of this test).

| Disk | Component (1-based) | Edge | Closed parameter interval |
| --- | ---: | ---: | --- |
| Blue A | 1 | 44 | [19/40, 21/40] |
| Blue A | 2 | 69 | [38/115, 62/115] |
| Red C | 1 | 33 | [9/20, 11/20] |
| Red C | 1 | 58 | [19/50, 21/50] |
| Red C | 1 | 67 | [3/10, 11/30] |

The certificate checks affine height differences on the existing rational subdivisions, exact height values at the trimmed endpoints, and exclusion of every nonintersecting piece, including the endpoints of outside pieces. The root pieces are monotone in height, so the real-parameter interval statement is not a finite sampling assertion. The [earlier audit](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47478871712) compiled all eight interval-check and real-parameter intersection declarations with exactly the permitted axioms, but the file failed on the separate bicollar homeomorphism proof. The corrected candidate [commit 69ff268](https://github.com/JoseBrox/Knot-moves-formalization/commit/69ff26864cf1f026bb3f54b868674d94db8d18bf) remains on the review branch: [audit 47479141238](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47479141238) had not passed at the time of this update. No unchecked module is promoted.

The next comparison is with the standard product strands, preserving the lateral boundary and carrying the complementary arcs and tubular parametrizations; the collar intervals alone do not prove the actual diagram move or its framing transport.

**Audit update (prompt 8):** [run 47479141238](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47479141238) completed successfully. Its log contains all ten permitted-axiom reports, including the bicollar homeomorphism and its zero section. The previously pending module is now integrated on main. The preceding interval table is consequently a kernel-checked real-parameter statement.

## Source-passage identification (prompt 8; review)

Write s=z−h(x,y) in the flattened slab, with −1/10 ≤ s ≤ 1/10. The exact coordinates and edge parameters in the candidate SourcePassages module are:

| Panel / edge | Original edge parameter | Flattened point | Ordered nonzero visits |
| --- | --- | --- | --- |
| A / 44, component 1 | 1/2+s/4 | (30+5s,200,s) | (−50,51) |
| A / 69, component 2 | 10/23−24s/23 | (30,2200/23+240s/23,s) | (52,−53) |
| C / 58, component 1 | 2/5−s/5 | (40,108−4s,s) | (24,−29) |
| C / 33, component 1 | 1/2+s/2 | (55−5s,110,s) | (−26,25) |
| C / 67, component 1 | 1/3+s/3 | (220/3+10s/3,110,s) | (−28,27) |

These full-path and interval formulas, both crossing-pair comparisons, and the red intermediate-vertex statement compiled in [47508251400](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47508251400) with permitted axioms. The blue intermediate-vertex statement failed because vertex 68 is crossing 52, not an intermediate vertex. The [corrected candidate](https://github.com/JoseBrox/Knot-moves-formalization/blob/9d23b94d402973a82aeb46869969ee01ee16ca40/Geometry/KnotGeometry/SourcePassages.lean) awaits its full audit. No change to the polygon data is required. The order and signs in C are −,+,+ in the upward graph-height normal. These are not yet a proof of the oriented surgery twist on the exterior. The candidate transverse straightening maps preserve that height coordinate and fix the lateral boundary, but move the face endpoints; their extension to the complementary arcs is a separate task.

**Audit update (prompt 9):** [47508753178](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47508753178) passed all fourteen declarations on the corrected source. The affine formulas, parameter intervals, crossing pair identities and intermediate-vertex checks above are now verified in [SourcePassages.lean](../Geometry/KnotGeometry/SourcePassages.lean) on main. The lateral-relative straightening and comparison with the full standard models remain separate obligations.

### Product straightening (prompt 9)

[CollarStraightening.lean](../Geometry/KnotGeometry/CollarStraightening.lean) passed [47509574592](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47509574592). The five affine paths in the preceding table are carried to vertical segments at (30,200), (30,2200/23), (40,108), (55,110), and (220/3,110), respectively. The ambient homeomorphisms preserve height and fix the entire zero section and lateral rectangle exterior. The complementary arcs are transported by these maps, and their matching to the checker replacements remains necessary. The local negative full turn of the three red product strands and an explicit parallel translate has winding change −1 ([ProductFraming audit](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47509091409)); the global meridian/longitude identification is not yet asserted.

### Exact full-link relative decomposition (prompt 9)

[StraightenedRegions.lean](../Geometry/KnotGeometry/StraightenedRegions.lean) proves that the image of the entire other-component link inside each actual A/C crossing collar is exactly its certified union of vertical strands. The full transported link is the union of the marked strands and a retained remainder, whose intersection with the marked strands is exactly the marked face endpoints. No point of the complement is discarded. All eleven declarations passed [audit 47511630415](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47511630415) on [d227b12](https://github.com/JoseBrox/Knot-moves-formalization/commit/d227b126a1ec9dc6cce65acf6a0eae85044b3f9d). This verifies the actual relative source decomposition at m=0, not yet the matching to the checker replacement or a framed surgery equivalence.

**Prompt 9 resumed:** The actual continuous red-complement phase and its degree on the complete black polygon have passed [47512034362](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47512034362) and are integrated. The winding is −1 in the declared height convention; this does not assert a comparison with the normalized exterior meridian, which still requires an orientation and coordinate proof.

### Prompt 10: rounded red disk coordinates

[RedRoundCoordinates.lean](../Geometry/KnotGeometry/RedRoundCoordinates.lean) gives an explicit ambient homeomorphism taking the actual red graph disk and its boundary onto the round unit disk and circle. It preserves the entire transported black remainder, identifies the three vertical product passages with their round-disk coordinates, and proves that all three punctures are strictly interior. [Audit 47516991180](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47516991180) passed all fifteen declarations. [GraphPhaseComparison.lean](../Geometry/KnotGeometry/GraphPhaseComparison.lean) proves the upper/lower half-plane signs and central-plane values of the actual graph character. Any continuous meridional map satisfying the stated signs and agreeing on the central plane differs by the exponential of a continuous real correction on the whole complement, not only along the source knot. Consequently its actual black-loop degree is −1. [Audit 47517174917](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47517174917) passed all eight declarations. The remaining source exterior and localized twist audits must pass before identifying the actual surgery replacement.

### Prompt 10: actual compactified red exterior

[RedExteriorIdentification.lean](../Geometry/KnotGeometry/RedExteriorIdentification.lean) proves that the actual red source maps precisely to the core of the spherical +1 tube, that the whole surviving black source embeds in a genuine solid-torus exterior with a nonzero tube radius, and that the truncated actual graph disk is the meridian disk of that exterior at phase −1. The actual canonical exterior meridian angle has winding −1 along the whole black component, in the chosen coordinate convention; the continuous real correction is established on the entire red complement. All thirteen declarations passed [47527726818](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47527726818). This completes the stated topological exterior identification at m=0, not the matching to the checker replacement or normalized black framed tube.

### Prompt 11: the actual red meridian arc

[RedMeridianArc.lean](../Geometry/KnotGeometry/RedMeridianArc.lean) proves that a single sufficiently small common meridian arc of the actual red exterior meets the entire black source in exactly three transverse passages, with explicit continuous fibre profiles. The phase inversion uses height = t(1−|z|²)/(1+sqrt(1+t²(1−|z|²))) with t the imaginary-to-negative-real ratio. Compactness excludes all unmarked source arcs from the chosen neighbourhood, and the inverse phase formula holds at every height. All eleven declarations passed [47533668239](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47533668239).


## Prompt 12: complete projected rectangle contexts

[RectangleContext.lean](../Geometry/KnotGeometry/RectangleContext.lean) passed [47564229965](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47564229965). For every real half-open edge parameter of every non-boundary component, membership of the projected closed rectangle is equivalent to the following complete list. In A, black 1 has edge 44 and the initial vertex of 45; black 2 has edges 68, 69, 70 and the initial vertex of 71; red has none. In C, black has edges 32, 33, 34, 58, 66, 67 and the initial vertices of 35, 59, 68. Every other half-open edge lies outside. This certifies the full paths between marked crossings, including their portions outside the thin slab, while the actual relative checker homeomorphism and blue band replacement are separate obligations.
