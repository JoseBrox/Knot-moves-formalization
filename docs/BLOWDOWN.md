# P6 — Explicit disk twist and relative box transfer

## What is checked, and what is not

The earlier attempt to insert an ordinary three-strand braid directly at the six red visits failed planarity: the endpoints are arranged around a disk, not along two sides of a rectangle. The following construction instead uses a height-monotone polygonal tangle in three dimensions. It gives a concrete, reproducible candidate for the geometric +1 blow-down of C and its local isotopy to D. Independent Python exact-arithmetic and relative rotation-system checks passed. Lean 4.19.0 accepted the projection, seven-move sequence and symbolic transfer in the [successful audit](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47460811764); the geometric proof on paper is in [SOUNDNESS.md](SOUNDNESS.md). Neither a formal surgery theorem nor fidelity of the source transcription is assumed.

## Disk and twist

Work in x-right, y-down, z-toward-viewer coordinates. The red cyclic word is [-24,-25,26,-27,28,29]. The adjacent black pairs (24,-29), (-26,25), (-28,27) each enter and exit the right-hand disk of the clockwise red cycle, as indicated by crossing handedness; their endpoints exhaust the red crossings. This is the local disk pattern to justify geometrically in P8. The first pair is oriented over-to-under relative to the red component, the other two under-to-over.

Use the convex hexagon with vertices (2700,-1500), (2700,1500), (0,3000), (-2700,1500), (-2700,-1500), (0,-3000), in that cyclic order of red visits. Coordinates are scaled by 300. For each of the three strands, orient temporarily from under to over relative to red, and take its endpoint pair a,b at heights 0,6 and a base vector p:

| Strand | a | b | p |
| --- | --- | --- | --- |
| 1 | (0,-3000) | (2700,-1500) | (9,-19) |
| 2 | (0,3000) | (2700,1500) | (19,23) |
| 3 | (-2700,-1500) | (-2700,1500) | (-17,-4) |

The untwisted path uses xy vertices a, 69p, 88p, b at heights 0,1,5,6. The twisted path uses a, s_i R^i p (i=0,...,4), b at heights 0,1,...,5,6, where R(x,y)=(-y,x) and s=(69,81,71,76,88). In the central slab, interpolate the matrices s_i R^i linearly between successive heights. The matrices are invertible: after factoring R^i, a convex combination of a positive multiple of I and a positive multiple of R has positive determinant (the sum of two squares). This path through the orientation-preserving similarity matrices makes exactly one positive y-down full turn. It can be deformed to a uniform angular turn with positive scale, fixing the end matrices. The two outer collars agree with the untwisted paths. Thus the intended geometric model is a common full disk twist, not three unrelated strand displacements.

The finite checks verify strict interior placement of the intermediate vertices, increasing heights, and pairwise separation at every height interval (an endpoint-difference pair cannot interpolate to zero when its determinant is nonzero or its dot product is positive). The untwisted projection is crossing-free, the twisted projection has nine crossings. Segment-intersection parameters and depth comparisons are calculated using integers in Lean, and independently using Python Fraction. Equal-depth or degenerate projected intersections are rejected, as are triple points. Each pair of temporarily oriented strands has signed crossing sum +2 in the repository's y-down convention, i.e. −2 in the standard oriented sign used by Spherogram. This checks the sign of the intended negative full twist for a +1 surgery coefficient; the identification with the standard Kirby blow-down is justified on paper in [SOUNDNESS.md](SOUNDNESS.md).

Reverse the first projected arc and change the sign of precisely the crossings with one visit on that arc. Splice all three arcs in place of the corresponding adjacent black visits and remove the red component. The resulting 32-crossing word (23 old, 9 new) is explicitly recorded in Lean/Figure2Blowdown.lean and in README, with an independent Spherogram control. The separate checked framing arithmetic is 0−1²=−1.

## Relative reduction and box slide

The old parameter box in C lies at the three directed edges (-13,-7), (-15,-6), (-5,-16). Cut these edges in the new word and in D at the same old location. The ordered arcs start at -7,-6,-16, respectively. Contracting the complementary disk to one vertex gives boundary cyclic order [0,5,1,4,3,2] (2i=start, 2i+1=end). The independent checker reconstructs the face permutation including that vertex and checks planarity before and after each move. Seven moves, with canonical relabeling after every step, take the disk-twisted word to D with the box on its left: four R2 deletions, two R3 moves and one R1 deletion. They never use an open boundary edge. Consequently any correctly glued pure braid in the complementary box preserves this relative equivalence; the coefficient −1 is transported.

The printed D box is on the other side of a six-crossing sweep. The four oriented core arcs are [14,-13], [17,-15], [-16,18], [-18,-17,-14,13,15,16], with positive labels [13,14,15,17]. Their exterior cyclic order is [0,1,3,4,7,6,5,2]. The first three arcs run in the respective directions (−,−,+) in a left-to-right braid coordinate. Insert the actual evaluated positive full twist (s1 s2)^3 on the left or on the right, and independently reduce each in six R3 moves to a common word. Repeat with the actual inverse (s2^-1 s1^-1)^3. This gives a 12-R3 transfer certificate for each sign. The layered context induction in Lean/Relative.lean and Lean/Figure2Slide.lean moves arbitrary numbers of identical layers, not a finite selection of m. The untwisted sweep and its outside connectors are also specified explicitly.

## Reproduction and limits

- Lean/DiskProjection.lean: finite exact PL projection and separation checker.
- Lean/Relative.lean: multi-arc face moves, explicit braid attachments and context operations.
- Lean/Figure2Blowdown.lean: disk model, projected word, splice and seven-move certificate.
- Lean/Figure2Slide.lean: two signs of the sweep and symbolic layer transfer.
- code/check_disk_twist.py: independent Fraction-based projection and explicit-boundary rotation-system replay of both certificates.
- data/redraws/C-twisted.svg: independently generated drawing of the new word; no original source pixels enter the renderer.

The symbolic gluing of the old-box and new-box presentations to the exact closed families is now kernel checked in the named-word assembly; see [ASSEMBLY.md](ASSEMBLY.md). A single closed diagrammatic chain is proved for every integer m. More importantly the geometric interpretation of the candidate red disk and the ambient/topological soundness of the move and surgery rules remain P8. The general relative Lean calculus does not currently store the boundary cyclic order; this is supplied explicitly to the independent checker for these certificates. Do not treat arbitrary abstract Gauss data as realized tangles. P5's relative diagram certificate is now checked (see [DETOUR.md](DETOUR.md)); no complete machine-checked proof of Figure 2 or the full paper is claimed.

## Formal real-height model and turn identification (prompt 6)

[DiskTwistRealization.lean](../Geometry/KnotGeometry/DiskTwistRealization.lean) now verifies actual embeddings of the exact local base and twisted paths, including their original integer vertices and affine interpolation formulas. In complex transverse coordinates the central untwisted coefficient is B(z)=69+19(z−1)/4 for 1≤z≤5, while C(z) interpolates 69,81i,−71,−76i,88 at heights 1,2,3,4,5. Extend both coefficients constantly on the collars. The map (w,z)↦(C(z)w/B(z),z) is a homeomorphism of the full space, with explicit inverse, and carries the three original base paths to the exact twisted paths. [DiskTwistTurn.lean](../Geometry/KnotGeometry/DiskTwistTurn.lean) proves the multiplier homotopic to a full circular turn (positive in the x-right/y-down convention), through nonvanishing factors fixed outside [1,5]. In each of the four sectors, the rotated real-plus-imaginary linear functional is positive on both factors, so their convex combinations are nonzero. The [kernel audit](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47475335916) passed. This does not yet extend the multiplier over the red solid-torus exterior with its correct boundary coordinates or establish the framed surgery theorem; the actual graph-disk collars, real-parameter soundness of the projection algorithm, and numerical framing are outstanding.

## Prompt 11: actual supported exact multiplier

[CheckerExteriorTwist.lean](../Geometry/KnotGeometry/CheckerExteriorTwist.lean) extends the exact nonvanishing PL checker multiplier over a proper meridian arc of the genuine solid torus, using radial extension to its boundary. Its normalized angular phase has a continuous real correction of the +1 surgery phase, proved by the non-antipodal comparison with the full turn. The actual attaching equation and homeomorphism of surgery quotients with arbitrary other filling attachments are verified. Every fibre outside the chosen interval, including its endpoints, is fixed. The map carries the scaled exact central base paths to the scaled exact twisted checker paths at every real height. All thirteen declarations passed [47533672472](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47533672472). This is an exact checker model, not yet its identification with the source knot.
