# Candidate transcriptions of panels A, B and C

The panels are named as in [FIGURE2.md](FIGURE2.md): top A, middle B, bottom-left C, bottom-right D. The primary source is the [journal version, Figure 2, p. 2173](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n3-p18-p.pdf) and the [author's preprint, p. 4](https://www.selmanakbulut.com/papers/cs.pdf). The following are provisional oriented traces at m=0, not independent human-verified transcriptions. Signed visits encode over (+) or under (−); the separate positive label lists give handedness using the same convention as D. The exact words, framings and tests are in [Lean/Figure2Panels.lean](../Lean/Figure2Panels.lean).

## B: middle two-component diagram

The black component begins immediately after the top twist-slot passage, on the top long horizontal arc proceeding right. The red component starts at the leftmost crossing with that arc. The black component is 0-framed, the red component +1-framed.

Crossing landmarks below use coordinates in the supplied scan, transformed by x'=4(x−185), y'=4(y−328). They are approximate, especially at crossing 49 where the crossing is obscured by a gap. The source paper may have a different scale. Labels along each of the three long black arcs increase from left to right, except the bottom-left hairpin crossings.

| Labels | Approximate (x', y') in label order |
| --- | --- |
| 1–7 | (381,137), (430,127), (851,87), (888,87), (1191,110), (1230,116), (1424,198) |
| 8–17 | (237,298), (272,311), (375,347), (414,355), (480,367), (527,377), (594,384), (624,388), (715,394), (750,395) |
| 18–27 | (858,395), (895,395), (970,393), (997,391), (1068,386), (1102,382), (1197,374), (1233,367), (1431,315), (1474,300) |
| 28–36 | (218,571), (254,555), (391,523), (430,518), (129,649), (592,491), (622,493), (770,491), (798,491) |
| 37–48 | (862,488), (897,488), (959,489), (993,489), (1082,491), (1120,493), (1199,501), (1238,506), (1290,514), (1338,520), (1422,536), (1469,547) |
| 49 | Near (140,628), companion crossing to 32 at the lower-left return |

The three oriented twist slots are −8→1 (top), 8→11 (middle), 10→9 (bottom), with directions (+,+,−) relative to a left-to-right braid coordinate. The candidate signs and visit order for the obscured crossing 49 give a planar rotation system; the original provisional 48-crossing trace was nonplanar. Independent scrutiny of this location is especially important.

## A: top four-component diagram

Use B's labels 1–49 on the corresponding arcs. Split the black word at 27→48 and 47→26. The upper and lower black components have cap suffixes [−50,51] and [52,−53], respectively. Label 50 is the right crossing of the upper cap with the blue bridge, 51 the left crossing; 52 and 53 are the left and right crossings of the lower cap. The blue word is [50,53,−52,−51]. The red trace is unchanged. The component order in the data is upper black, lower black, blue, red; surgery coefficients are (0,0,0,1).

The candidate geometric explanation of A→B is to turn the blue 0-framed bridge into a dotted 1-handle by reverse interior surgery, slide the lower black component over the upper with the same orientation (their links with the blue bridge are opposite), then cancel the 1-handle against the upper 2-handle. In the local cap neighborhood the putative cancellation connects the two black traces, removing crossings 50–53. This is a geometric interpretation to justify, not a theorem proved by the word calculation.

The exact word splice, followed by cyclic rebasing of the joined component, produces the independently traced B word. The Lean theorem uniform_reconnection permits arbitrary words in all three unchanged twist slots; it does not assert that every such choice is a valid diagram. The checked matrix and framing arithmetic apply at zero twist. The separate one-block calculation gives zero upper/lower signed crossing contribution for both positive and negative full twists (the two lower strands have opposite orientations). The all-integer braid-slot encoding, additivity of mixed crossing sums and closed diagrammatic framed splice are now checked in [ASSEMBLY.md](ASSEMBLY.md); the actual geometric cancellation theorem remains open.

## C: bottom-left two-component diagram

Reuse labels 1–23 from D where the corresponding arc segments persist. In C the right-hand cap arrangement is changed and there are six additional red crossings 24–29. The black word begins at crossing 8. The red orientation follows the drawn circle with word [−24,−25,26,−27,28,29]. The framing is 0 on black and +1 on red.

For locating C's crossings, use x'=4(x−75), y'=4(y−650) in the supplied scan. The landmarks at left for 1–7 and 19–23 correspond to D's seven upper and five lower-left labels; at right, 8 and 9 are the crossings of the top long arc with the two cap legs. The following identify the central/right crossings.

| Labels | Landmark |
| --- | --- |
| 10, 11 | Outer arch over right and left cap legs, respectively |
| 12 | Far right outer arc crossing |
| 13 | Central diagonal / upper twist-return crossing |
| 14 | Right lower horizontal / large arch crossing |
| 15, 16 | Central middle and bottom twist-return crossings |
| 17, 18 | Descending diagonal across middle and bottom twist-return crossings |
| 24, 29 | Upper right and upper left crossings with the red circle |
| 25, 26 | Lower right and lower left crossings with the red circle |
| 27, 28 | Middle-left lower and middle-left upper crossings with the red circle |

The twist-slot edges are −13→−7 (top), −15→−6 (middle), −5→−16 (bottom). Their directions are (−,−,+). The adjacent mixed visit pairs at the red component are (24,−29), (−28,27), (−26,25). Its word has no self-crossings, and the signed mixed crossing sum is 2. Thus the arithmetic of the +1 blow-down changes 0 to 0−1²=−1.

**Do not replace the red component with a twist solely on the basis of these adjacent visit pairs.** Direct insertion of a three-strand full twist at these intervals, in the attempted orders and signs, did not yield planar words. A correct certificate must first straighten and identify the actual crossing disk, or give an equivalent sequence in another independently justified Kirby calculus. The framing computation by itself establishes neither the knot type nor the sign and location of the geometric twist. The explicit three-dimensional construction on the [review branch](BLOWDOWN.md) supersedes the unsuccessful direct insertions; independent computation passed and the Lean audit passed. The geometric interpretation is addressed on paper in [SOUNDNESS.md](SOUNDNESS.md); formal soundness remains a separate obligation.

## Consistency checks and remaining obligations

| Panel | Components | Crossings | Faces | Framing coefficients |
| --- | ---: | ---: | ---: | --- |
| A | 4 | 53 | 55 | 0, 0, 0, 1 |
| B | 2 | 49 | 51 | 0, 1 |
| C | 2 | 29 | 31 | 0, 1 |
| D | 1 | 23 | 25 | −1 (printed) |

All four candidate projections are connected and have Euler characteristic 2 at zero twist. The independent computation uses a rotation system, not a drawing reconstruction. The A matrix is recorded in Lean. B and C both have matrix [[0,1],[1,1]]; this is a necessary consistency check, emphatically not proof of isotopy.

A bounded search of elementary reducing moves and R3, including a search with twist-slot cut edges preserved, did not find a B→C certificate. This is an unsuccessful search, not evidence that the pictured move is impossible. This earlier search is superseded by the successful relative over/underpass certificate in [DETOUR.md](DETOUR.md), retaining all three twist slots.

The targeted B49 review corroborated the existing trace. B→C and the relative disk-twist/box-slide steps are now kernel checked. The geometric surgery arguments are in [SOUNDNESS.md](SOUNDNESS.md). Remaining priorities are independent review of the complete traces, formal geometric semantics. The all-integer closed-family assembly is now kernel checked.

The independent Spherogram control diagrams and round-trip checks are recorded in [CONTROL.md](CONTROL.md) and the [README](../README.md). The B49 underpass was corroborated on reinspection of the two published versions in prompt 4; see [the local source audit](CONTROL.md#prompt-4--b49).
