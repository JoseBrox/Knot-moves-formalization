# Reciprocal degree on the actual panel-C red core

Prompt 14. This is the proof design for the remaining source-character
comparison, with its exact geometric signs. The accepted infrastructure and
the separately audited implementations are distinguished below. The entire
argument is **not yet an accepted Lean end theorem** at the time of writing.

## Geometric character, punctures and signs

Let K be the actual realized black polygon of panel C. Use the continuous
quaternion character F on its complement, as constructed in
[QuaternionCharacter.lean](../Geometry/KnotGeometry/QuaternionCharacter.lean),
and its actual compactification
[CompactBlackCharacter.lean](../Geometry/KnotGeometry/CompactBlackCharacter.lean).
The positive normal meridian exponent is 1 by the accepted
[BlackMeridianBoundary.lean](../Geometry/KnotGeometry/BlackMeridianBoundary.lean).
An integral reframe removes its longitudinal exponent. This does not depend
on the degree of the character on the red component.

The actual oriented graph disk has projected rectangle
[30,80] x [100,120]. The accepted
[RedPunctureGrid.lean](../Geometry/KnotGeometry/RedPunctureGrid.lean)
splits it at x=45,65; each of the three cells contains exactly one puncture.
In left-to-right order the punctures are (40,108), (55,110), (220/3,110),
on black edges 58, 33, 67 (the polygon indices, not crossing labels).
The character is defined everywhere on the grid edges and on each
punctured cell. The previously audited grid Stokes theorem expresses the
outer phase change as the sum of the three cell circulations.

## Local comparison

Write (X,Y) for projected coordinates centered at each puncture.
Use the actual black miter-tube normal coordinates (u,v), before the
positive normalization by the tube radius. The explicit local formulas
needed are:

| Puncture | u everywhere | v on u=0 | Model complex normal direction |
| --- | --- | --- | --- |
| 0 | -X | Y/4 | -X+iY |
| 1 | -Y | X/5 | -Y+iX |
| 2 | Y | -3X/10 | Y-iX |

These follow from the inverse edge miter maps and the certified affine
graph-height restrictions. In particular no derivative of the piecewise
bilinear graph at a grid crease is used. See candidate
[RedLocalNormal.lean](https://github.com/JoseBrox/Knot-moves-formalization/blob/review/red-local-normal/Geometry/KnotGeometry/RedLocalNormal.lean)
for the exact formulas and the open-neighborhood construction. The square
is chosen sufficiently small that it is in one edge's actual miter
chart, within the punctured cell and the embedded tube.

The accepted [RectangleShrink.lean](../Geometry/KnotGeometry/RectangleShrink.lean)
and [PerimeterHomotopy.lean](../Geometry/KnotGeometry/PerimeterHomotopy.lean)
identify the cell circulation with this small square's circulation.

On the square the longitudinal tube coordinate has a real lift: the
inverse edge-time function is continuous and its values lie in one
edge's parameter interval. By the accepted
[PuncturedTubeCharacter.lean](../Geometry/KnotGeometry/PuncturedTubeCharacter.lean),
the character on the square is therefore its actual normalized
meridian direction multiplied by a continuous real phase correction.
This uses the actual punctured solid torus, not merely a local formal
crossing sign. The longitudinal exponent of the original reference tube
does not contribute to this circulation.

Now compare the actual direction with the model direction in the table.
If u is nonzero, its real component has the same strict sign as the model
real component. If u=0, the other projected coordinate is nonzero on the
square; the displayed formula for v gives the same strict imaginary sign.
Consequently the two normalized unit complex numbers are never opposite.
The ratio has a continuous real argument, by the already verified
non-antipodal comparison. Their circulations agree because the change
of a globally single-valued continuous real correction around a closed
perimeter vanishes. This comparison avoids assuming differentiability
or degree of a general graph map.

The accepted [SquarePhaseDegree.lean](../Geometry/KnotGeometry/SquarePhaseDegree.lean)
computes the standard square direction's total phase change as 2π.
In the first row the model direction is minus complex conjugation
of the positive square direction; in the second and third it is a
constant quarter-turn multiple. Conjugation negates winding, and a
constant multiplier does not change it. Thus the intended three actual
cell circulations are -2π, +2π, +2π. Their sum is +2π.

The candidate
[RedCellDegree.lean](https://github.com/JoseBrox/Knot-moves-formalization/blob/review/red-cell-degree/Geometry/KnotGeometry/RedCellDegree.lean)
implements this entire comparison, including the actual tube inverse,
the character correction, the square sign comparison and summation.
The final declaration is actual_outer_change.

## Red core comparison

The graph flattening sends the perimeter to height zero. The affine
rescaling to the centered square, followed by radial rounding, sends
the perimeter to the complex unit direction w. The verified ambient
sphere chart sends this to the coordinate red core (w,0). The
horizontal grid edges are just three restrictions of each full
horizontal square-side parametrization. The change of one common real
phase lift telescopes across their shared endpoints. The vertical edges
are the original full vertical sides. Thus the outer grid circulation
is exactly the circulation of the compactified character along the
rounded square.

The character on the coordinate red core is continuous. Its integer
exponent and globally defined continuous real correction can be
obtained by applying the boundary-character existence theorem to
the pullback of that character under the second projection of the
boundary torus. Restrict its decomposition to (1,w). The phase change
on the rounded perimeter is then 2π times that integer exponent, by
the accepted square-degree and correction lemmas. Comparing with the
+2π calculated above yields exponent +1, without using linking
symmetry as a hypothesis.

The separate candidate
[RedPerimeterDegree.lean](https://github.com/JoseBrox/Knot-moves-formalization/blob/review/red-perimeter-degree/Geometry/KnotGeometry/RedPerimeterDegree.lean)
implements the actual perimeter-to-core comparison and concludes the
continuous phase formula given actual_outer_change.

## Framing transport and scope

The red exterior character on the actual black tube has exponent
-1 in the already fixed torus-coordinate convention. To use the equal
reciprocal signs in GlobalFraming, use the audited simultaneous inversion
of the compact black character and reversal of the black meridional
coordinate, and reframe by the integer that removes its original
longitudinal exponent. Under this convention the three source boundary
exponents are (0,-1), (1,0), (0,-1). This sign conversion must remain
explicit; it is not permission to change the paper's surgery labels
silently. A separate comparison with the oriented source framing
convention is still required.

[ActualSourceFraming.lean](https://github.com/JoseBrox/Knot-moves-formalization/blob/review/actual-source-framing/Geometry/KnotGeometry/ActualSourceFraming.lean)
is the candidate that chooses the reference tube inside the precise red
cap of the supported checker match, restricts the compactified character
to its cut exterior, extends over the whole disjoint red reference tube
to establish the red meridional-zero formula, and derives the three
normalized character inputs from the reciprocal red-core phase formula.
[RelativeFramingTransport.lean](https://github.com/JoseBrox/Knot-moves-formalization/blob/review/relative-framing-transport/Geometry/KnotGeometry/RelativeFramingTransport.lean)
is the candidate that applies the character transport to the actual
supported replacement, including the real seam reparametrization, not
just the uniform exterior rotation. The intended new black exponents
are (1,-1), since f-k²=0-(-1)²=-1.

This would settle the specific relative character calculation at m=0.
It does not on its own identify the full planar checker splice with the
independently realized target, prove the blue band cancellation, prove
an intrinsic preferred-longitude interpretation under the source
orientation convention, or realize the entire integer-parameter family
by smooth moves.
