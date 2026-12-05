# Independent Gauss-code reconstruction control

## Procedure

Input: the exact zero-twist cyclic signed visit lists and positive-handedness lists extracted from the Lean source. Framings are displayed as metadata, since they are not part of an ordinary projection. No source pixels, crossing coordinates, source layout, simplification or knot-type lookup enter the reconstruction.

[code/redraw.py](../code/redraw.py) builds Spherogram Crossing objects using the over/under and rotation conventions, checks the oriented components and crossing signs, then computes an orthogonal grid layout via Spherogram's OrthogonalLinkDiagram (Tamassia's minimum-bend orthogonal representation and subsequent compaction). The software is used only as a control, never as a proof axiom. We use Spherogram 2.4.1, NetworkX 3.6.1 and CairoSVG 2.8.2 (preview only), pinned in [requirements-redraw.txt](../code/requirements-redraw.txt).

A second geometric check independently enumerates every pair of open axis-aligned segments. It rejects collinear overlaps, endpoint-on-interior intersections, unintended crossings, coincident bends and multiple crossings at one point. From crossing assignments and oriented segment order, it reconstructs the exact signed cyclic word of each component (up to cyclic rebasing, not reversal), and calculates crossing handedness by a two-dimensional determinant. The four recovered diagrams have the exact same words and positive-handedness lists as the input. Gaps in the under strands are produced only after this check. See [CI run 47454462482](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47454462482), job 145464277567. The SVGs in [data/redraws](../data/redraws/) are the emitted output of that run.

## Source comparison (prompt 3)

The comparison was performed against the supplied Figure 2 and its magnified panels, rather than against a simplified isotopy representative. The orthogonal layout changes the shapes and the choice of exterior face, so local numbered crossing neighborhoods and directed traversal are the useful visual controls.

| Panel | Features checked against source and redraw | Assessment |
| --- | --- | --- |
| A | Four components and the four blue bridge contacts 50–53 with the two black components; red component's repeated passages through the three long black arcs; correspondence to B away from the bridge | Consistent local structure; B49 is inherited, not independently resolved |
| B | Ordered upper contacts 1–7, paired red contacts along the central and lower arcs, right return 26–27 and 47–48, nested left and central returns | Red and black comb/return structure corroborated; crossing 49 in the crowded lower-left gap remains ambiguous |
| C | The red oval has the six visits 24–29 in cyclic order; adjacent black pairs (24,−29), (−28,27), (−26,25); cap and paired return arcs | Local over/under and cyclic structure corroborated, no new unambiguous discrepancy identified |
| D | The right cap/curl group 8–12 and its four-end connection to the rest; three box passages; the left paired return/curl structure | Local structure corroborated; full source-trace and sign review remains necessary |

No crossing data were silently changed. The redraw check proves realizability of the submitted signed rotation systems and detects encoding/rendering errors. It cannot distinguish two different planar codes both consistent with an ambiguous region of the image. This is not a second independent human transcription of every crossing, and the historical B49 issue is documented below. An external reviewer should compare the labeled source and redraw in detail before promoting the transcription to settled.

For new codes, regenerate and check the drawings before publishing; inspect the original, revise the code if the comparison exposes an error, then rerun the dependent Lean certificates. The pictures are independent geometric layouts of the code, not a basis for inferring equivalence of different panels.

## Derived intermediate control

The new disk-twisted C word (32 crossings, one component) is a derived intermediate, not a source panel. The exact geometric round trip also passed for it, in [run 47457166192](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47457166192), and the code and SVG are included in README. Its comparison is against the computed disk twist and relative D reduction; there is no corresponding fifth drawing in the paper. All four original controls were regenerated with identical SVG content in the earlier repeat run 47456730444. No transcription was altered. The fifth drawing's generator and exact data are now in main, following the successful kernel audit.

## Prompt 4 — B49

Reinspection of the original magnified scan and the higher-contrast [journal figure, p. 2173](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n3-p18-p.pdf), checked against the [preprint, p. 4](https://www.selmanakbulut.com/papers/cs.pdf), resolves the specific B49 ambiguity in the source reading. The long lower outer return approaches the two nested black hairpins from the lower right. It ends on the near side of the outer hairpin and resumes beyond the inner hairpin, before passing over the two vertical strands at B28/B29. Both hairpins are continuous across this interval. Hence the return passes **under both** hairpins in succession, giving the visits -32,-49,28,29. In the opposite branches the inner hairpin carries the over-visit 49 immediately after -1 and before -28. Following the prescribed orientations, the signed determinant of its over tangent and the under return tangent is negative in the image-coordinate convention, agreeing with the absence of 49 in positiveB. The same geometry occurs in panel A. Deleting 49 alone leaves a nonplanar rotation system (two fewer faces than required); this is a secondary consistency test, not the reason for the reading. No code change is necessary. The source gap spans two underpasses, not just one. This is a targeted AI reinspection, not external independent human review of all crossings.

## Prompt 4 — common relative diagram

The new common B/C diagram with 22 crossings and two components was reconstructed from the Lean data, with an exact geometric signed Gauss round trip in [run 47460811951](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47460811951), job 145485615707. All six diagrams passed. The common diagram is a derived control, not a fifth source panel. The BC-common SVG viewport is widened for the caption; no crossing coordinates or line segments are changed. See [DETOUR.md](DETOUR.md) and the [README](../README.md).
