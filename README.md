# Knot moves formalization

A public experiment motivated by [the challenge posted by @nihilunbounded on X](https://x.com/nihilunbounded/status/2128972850984038840), as identified by the project owner. The challenge here is to formalize **Figure 2** of Selman Akbulut, *Cappell–Shaneson homotopy spheres are standard*, Annals of Mathematics **171** (2010), 2171–2175, using as few human prompts as possible. After Figure 2, the goal is to formalize the entire paper, again minimizing prompts. The linked post is the motivation; the paper is the mathematical source.

The picture is a calculation with framed links and Kirby calculus, not just ordinary knot isotopy. The intended endpoint is a `−1`-framed unknot; the intermediate operations preserve the **surgery boundary**, not necessarily the four-dimensional handlebody.

## Challenge scorecard

| Target | Human prompts so far | Completion |
| --- | ---: | --- |
| First image — Figure 2 | **16** | In progress |
| Entire paper (cumulative, including Figure 2) | **16** | In progress; Figure 2 first |
| Additional prompts after completing Figure 2 | 0 | Paper phase not started |

Counts refer to all human task prompts in this project, not internal tool calls, AI messages, commits, or CI runs. A prompt asking for both milestones counts once in the cumulative total. See the [prompt ledger](results/PROMPTS.md) for the public counting convention and history.

**Latest checkpoint (prompt 16):** 32 additional audited declarations accepted, including actual reciprocal degree, the −1 transported black boundary character and intrinsic integer framing. Figure 2 is not complete.

**Prompt 16 — recovered geometric audits.** `RedCellDegree` ([audit 47591877427](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47591877427)) proves the three actual cell circulations and outer circulation +2π on the actual red graph disk; `IntrinsicLongitude` ([audit 47591882618](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47591882618)) proves uniqueness of the normalized longitude using restoration and lifting on the sphere. All 19 named declarations passed, with only the permitted axioms. The exact audited modules are integrated; the reciprocal core assembly and actual red replacement still await their repaired audits. No completion gate has been relaxed.

**Prompt 16 — actual reciprocal degree and framing change.** [`ActualReciprocalDegree.lean`](https://github.com/JoseBrox/Knot-moves-formalization/blob/ed187d340c7b0b738dc08cd2592bc29e78c0b4f0/Geometry/KnotGeometry/ActualReciprocalDegree.lean) passed all three named declarations in [audit 47593978491](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47593978491), job 145906581304. The actual red core character has exponent +1 with a continuous real correction; the normalized orientation makes the two reciprocal inputs −1. The source black tube can be normalized and its actual supported checker filling transports a meridian-normalized character of longitudinal exponent −1. This discharges the reciprocal degree input without assuming linking symmetry, but the complete source-to-target pair quotient comparison and intrinsic framing of the whole original and target sphere exteriors are separate review candidates.

## At a glance — what is formalized?

| Figure 2 obligation | Status |
| --- | --- |
| Final panel D, m = 0 | **Lean verified: combinatorial unknot reduction** (candidate transcription) |
| Final panel D, arbitrary integer m | **Lean verified: uniform combinatorial unknot reduction** (candidate transcription) |
| C → D: +1 blow-down | **Lean verified:** explicit disk-twist projection, framing −1, seven relative moves, and all-integer closed-family box transfer; geometric surgery soundness remains |
| B → C: isotopy | **Lean verified:** 23 + 21 relative moves to a common 22-crossing tangle, glued into the explicit closed family for every integer m |
| A → B: interior surgery / cancellation | **Lean verified:** uniform framed word splice, all-integer mixed crossing sum zero, blue disk pattern; standard Hopf-pair geometric filling proved; actual band-sum/context cancellation remains |
| Complete diagrammatic chain A → B → C → D → −1 circle, every integer m | **Lean verified:** `figure2_closed`, in the explicit closed-word surgery calculus |
| Actual geometric link realization, all four panels at m = 0 | **Lean verified:** embeddings of actual circles with exact prescribed signed projection crossings; also both derived diagrams |
| Concrete geometric R1/R2/R3 models | **Lean verified:** actual smooth ambient maps and exact projected crossing sets for canonical local models; matching arbitrary checked faces and marked contexts remains open |
| Actual A/C crossing disks at m=0 | **Lean verified:** embedded rectangle graphs, exact boundary and all real-parameter intersections, explicit closed product bicollars, exact affine formulas and crossing-pair identities for two blue / three red passages; actual product straightening and exact full-link relative decomposition including face endpoints; actual red core, tube exterior and meridian disk identified; a common actual meridian arc with exactly three explicit profiles verified; central relative checker replacement verified; full planar splice comparison open |
| Actual local C disk-twist paths | **Lean verified:** embeddings of the exact PL strands, ambient transport and a homotopy to one complete circular turn; exact checker multiplier extended to an actual supported surgery quotient map, preserving all other attachments; source-to-checker identification and framing open |
| Integer tube reparametrization and standard Hopf cancellation | **Lean verified:** actual reference framing twists with slope-loop formulas, smooth polynomial collar maps; actual zero-framed coordinate Hopf filling homeomorphic to S³; source-specific preferred-longitude and band-sum comparison open |
| Local winding change under a signed full disk twist | **Lean verified:** actual pair phase increment, independent of lift choice, and local signed sum −(algebraic passage count)² for a negative turn with parallel counts; explicit local product push-off gives −1; global character transport f−k² verified under initial normalized boundary-character hypotheses; actual standard exterior meridian has degree −1 along the full black source; reciprocal black character and normalized black framing open |
| Smooth local seam gluing | **Lean verified:** signed half-collar quotient and smooth product transport, standard smooth torus collar atlas and angular diffeomorphisms; global surgery atlas/application open |
| Actual ±1-framed standard unknot tubes | **Lean verified:** actual framed-tube fillings homeomorphic to S³, explicit spherical +1 tube with product longitude bounding an exterior disk and exact filling-piece reparametrization; source-specific and smooth comparison remain open |
| Geometric interpretation and boundary diffeomorphism | **Lean verified:** actual solid-torus twists, quotient gluing, and ±1 unknot filling homeomorphisms to S³; transport of other filling attachments, actual framed-tube filling invariance under ambient homeomorphism, isotopy of compatible height lifts, and actual smooth ambient cylinder twist diffeomorphisms also verified; diagram-to-manifold and smooth filling soundness open |
| Full paper theorem for every m | Open |

**The entire diagrammatic chain is now kernel checked for every integer m**, including both surgery templates. This is a formal theorem in an explicit combinatorial surgery calculus for the candidate transcriptions. It is not yet a formal theorem about the surgery manifolds or their diffeomorphism types: the unframed projections at m=0 are now geometrically realized, but the framed interpretation and geometric soundness remain open even at m=0. All four panel transcriptions and two derived diagrams have independent Spherogram redraws below. The geometric round trips passed; independent external review of the source crossing data remains necessary.

The integrated [geometry audit 47507935604](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47507935604) passed on commit [51e6fff](https://github.com/JoseBrox/Knot-moves-formalization/commit/51e6fff9c3ffc2f93f63d67b808ba549b3318af5). The subsequent source-passage, straightening and product-framing audits passed, as recorded below and in the [results ledger](results/STATUS.md).

**Prompt 9:** [SourcePassages.lean](Geometry/KnotGeometry/SourcePassages.lean) passed its full [14-declaration audit 47508753178](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47508753178) on 9d23b94. The actual five trimmed source paths have explicit affine formulas in graph-flattened height, valid at every real height in the slab, with complete parameter characterizations and exact ordered crossing-pair identities. The red pairs agree with the original blow-down checker. The second blue passage’s intervening vertices are 69 and 70 (68 is crossing 52); no polygon or Gauss data changed. The actual replacement, global preferred longitude and smooth surgery comparison still remain open.

[CollarStraightening.lean](Geometry/KnotGeometry/CollarStraightening.lean) constructs actual height-preserving homeomorphisms of three-space by explicit transverse warps, fixes the zero section and lateral rectangle exterior, and carries the five certified flattened source passages to vertical product strands over their exact punctures. All sixteen declarations passed [47509574592](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47509574592). This is an actual source-region straightening at m=0. The top and bottom endpoints are transported, not fixed, so matching complementary arcs, the standard replacements and framed tubes is still required.

[ProductFraming.lean](Geometry/KnotGeometry/ProductFraming.lean) constructs constant angle lifts for every pair of distinct product strands, proves both face endpoints are fixed by any integral common turn, and computes the exact local winding −1 for the red product configuration and an explicit disjoint small parallel translate. All eleven declarations passed [47509091409](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47509091409). The translate and sign must still be related to the actual transported preferred-longitude framing; no global framing theorem follows from this alone.

[GlobalFraming.lean](Geometry/KnotGeometry/GlobalFraming.lean) proves global transport of a continuous circle-valued character on the actual cut solid-torus complement through +1 filling. Given a black character with meridian/longitude exponents (1,f), red-boundary exponents (0,k), and the red angle with exponents (0,k) on the black tube, multiplication by the inverse kth power of the red angle cancels the filling meridian exponent. The real phase correction extends over the attached solid torus, and the corrected character descends through the actual quotient and is transported by the filling homeomorphism. Its black exponents are (1,f−k²), and its zero-degree longitude shifts by +k² meridians. The [13-declaration audit 47511238730](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47511238730) passed. This is a geometric conditional theorem, not yet an unconditional preferred-longitude transport theorem for the Figure 2 link: the initial normalized characters, reciprocal exponents and boundary parametrizations must be constructed for that link, and their intrinsic linking-number interpretation proved.

[StraightenedRegions.lean](Geometry/KnotGeometry/StraightenedRegions.lean) proves that the image of the entire other-component link inside each actual A/C crossing collar is exactly its certified union of vertical strands. The full transported link is the union of the marked strands and a retained remainder, whose intersection with the marked strands is exactly the marked face endpoints. No point of the complement is discarded. All eleven declarations passed [audit 47511630415](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47511630415) on [d227b12](https://github.com/JoseBrox/Knot-moves-formalization/commit/d227b126a1ec9dc6cce65acf6a0eae85044b3f9d). This verifies the actual relative source decomposition at m=0, not yet the matching to the checker replacement or a framed surgery equivalence.

The graph-meridian and smooth torus-seam modules below have both passed their complete audits and are integrated.

[GraphMeridian.lean](Geometry/KnotGeometry/GraphMeridian.lean) constructs an actual continuous circle-valued character on the complement of the red graph-disk boundary. Its support is a shrinking collar; it is identically one outside the certified slab. On the full black polygon it has an explicit continuous argument lift, with winding −1 in the chosen negative-increasing-height convention. This is a geometric computation on the whole actual black component at m=0, not just a crossing-sum identity. [Audit 47512034362](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47512034362) passed all 17 declarations, with exactly the permitted three axioms. The identification with the normalized exterior meridian and reciprocal black character remains open.

[TorusSeamAtlas.lean](Geometry/KnotGeometry/TorusSeamAtlas.lean) gives actual smooth angular rotations and the angular swap on the standard smooth boundary torus. It constructs a charted space on the signed quotient collar using the ordinary sphere-product atlas, independently of any proposed surgery diffeomorphism. The transition maps are exactly the standard product transitions. The +1 attaching angular map is identified with the swap followed by the positive rotation; the signed product rotation has the verified seam coordinates. [Audit 47514076628](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47514076628) passed all ten declarations. Full global smooth atlases of the actual source surgery quotients, and their compatibility with the actual surgery maps, remain open.

[StereographicExterior.lean](Geometry/KnotGeometry/StereographicExterior.lean) gives explicit mutually inverse stereographic homeomorphisms between complex-plane times the real line and the punctured Euclidean unit 3-sphere. The round unit circle in the central plane maps exactly to the coordinate unknot. For every exterior cap |a|≤r with 0<r<1, it constructs actual solid-torus coordinates with meridian equal to the normalized second complex coordinate. A compact subset avoiding the core is contained in some such cap, with positive room for the deleted tube. All eleven declarations passed [47515558413](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47515558413). The source rounding and comparison with the graph meridional phase are additional obligations.

The current resumed prompt remains **9**. The combined geometry audit [47516125114](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47516125114) passed after the aggregate dependency fix and the separate spherical red tube audit [47516524970](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47516524970) passed all 13 declarations. The resulting accepted total in prompt 9 is **116** new end declarations. The verified modules are integrated through [c2e9927](https://github.com/JoseBrox/Knot-moves-formalization/commit/c2e992737f91c83b5cc70d2cb9eb5a694bcdc99d); its aggregate audit [47517092296](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47517092296) was still running when this record was made. Source-specific rounding and exterior identification and localization of the exterior twist have not been accepted; the exact candidate revisions and separate CI runs are in the [status ledger](results/STATUS.md).

**Prompt 10:** [RedRoundCoordinates.lean](Geometry/KnotGeometry/RedRoundCoordinates.lean) gives an explicit ambient homeomorphism taking the actual red graph disk and its boundary onto the round unit disk and circle. It preserves the entire transported black remainder, identifies the three vertical product passages with their round-disk coordinates, and proves that all three punctures are strictly interior. [Audit 47516991180](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47516991180) passed all fifteen declarations.

[GraphPhaseComparison.lean](Geometry/KnotGeometry/GraphPhaseComparison.lean) proves the upper/lower half-plane signs and central-plane values of the actual graph character. Any continuous meridional map satisfying the stated signs and agreeing on the central plane differs by the exponential of a continuous real correction on the whole complement, not only along the source knot. Consequently its actual black-loop degree is −1. [Audit 47517174917](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47517174917) passed all eight declarations.

The preceding main integration [audit 47517092296](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47517092296) passed. The source-exterior and localized-surgery candidates each failed at one inferred subtype projection; both have been corrected and are under fresh audit. Counts advance to ten.

[LocalizedSurgeryTwist.lean](Geometry/KnotGeometry/LocalizedSurgeryTwist.lean) proves that a real angular correction of the standard exterior twist produces an actual homeomorphism of +1 surgery quotients, by extending the phase over the new filling disk and reparametrizing the longitude of the filling piece. Arbitrary other attachments are retained and transported. It gives a full-turn representative supported over any proper prescribed meridian interval, fixing every disk fibre outside it. All thirteen declarations passed [47527730322](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47527730322). The actual source-to-checker collar identification and smoothness still require proof.

[RedExteriorIdentification.lean](Geometry/KnotGeometry/RedExteriorIdentification.lean) proves that the actual red source maps precisely to the core of the spherical +1 tube, that the whole surviving black source embeds in a genuine solid-torus exterior with a nonzero tube radius, and that the truncated actual graph disk is the meridian disk of that exterior at phase −1. The actual canonical exterior meridian angle has winding −1 along the whole black component, in the chosen coordinate convention; the continuous real correction is established on the entire red complement. All thirteen declarations passed [47527726818](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47527726818). This completes the stated topological exterior identification at m=0, not the matching to the checker replacement or normalized black framed tube.

**Prompt 10 audit:** the [integrated geometry audit 47528761186](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47528761186) passed on [b9de8d7](https://github.com/JoseBrox/Knot-moves-formalization/commit/b9de8d7306d3a082c06fbe86b334614e7d81b878). The 49 newly accepted end declarations (including the recovered pending proofs) are integrated. The actual red exterior identification at m=0 is verified. Five further review candidates for the exact relative twist, disk point transport and core-to-boundary character reduction await their complete audits; see the [status ledger](https://github.com/JoseBrox/Knot-moves-formalization/blob/main/results/STATUS.md#prompt-10-verified-aggregate-audit-and-remaining-review-work). Neither Figure 2 nor the full-paper theorem is complete.

**Prompt 11.** [DiskPointTransport.lean](Geometry/KnotGeometry/DiskPointTransport.lean) proves that any two ordered triples of distinct interior disk points can be matched by an actual ambient homeomorphism fixing the disk boundary, using explicit contraction-based local bump translations and connectedness of a finitely punctured disk. All twelve declarations passed [47529907489](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47529907489). [RelativeExteriorConjugation.lean](Geometry/KnotGeometry/RelativeExteriorConjugation.lean) proves that a jointly continuous family of boundary-fixed disk maps gives a genuine torus homeomorphism and that conjugation preserves the +1 attaching equation, the other filling attachments, and the full complementary angular region. All eight declarations passed [47529862101](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47529862101). These are general geometric theorems; the jointly continuous family matching the actual moving source punctures to the checker is the next application.

[CheckerExteriorTwist.lean](Geometry/KnotGeometry/CheckerExteriorTwist.lean) extends the exact nonvanishing PL checker multiplier over a proper meridian arc of the genuine solid torus, using radial extension to its boundary. Its normalized angular phase has a continuous real correction of the +1 surgery phase, proved by the non-antipodal comparison with the full turn. The actual attaching equation and homeomorphism of surgery quotients with arbitrary other filling attachments are verified. Every fibre outside the chosen interval, including its endpoints, is fixed. The map carries the scaled exact central base paths to the scaled exact twisted checker paths at every real height. All thirteen declarations passed [47533672472](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47533672472). This is an exact checker model, not yet its identification with the source knot.

[RedMeridianArc.lean](Geometry/KnotGeometry/RedMeridianArc.lean) proves that a single sufficiently small common meridian arc of the actual red exterior meets the entire black source in exactly three transverse passages, with explicit continuous fibre profiles. The phase inversion uses height = t(1−|z|²)/(1+sqrt(1+t²(1−|z|²))) with t the imaginary-to-negative-real ratio. Compactness excludes all unmarked source arcs from the chosen neighbourhood, and the inverse phase formula holds at every height. All eleven declarations passed [47533668239](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47533668239).

[MovingPunctures.lean](Geometry/KnotGeometry/MovingPunctures.lean) constructs mutually separated support disks around any ordered triple of distinct interior punctures, and a jointly continuous, boundary-fixed torus homeomorphism transporting those three centers to any sufficiently small continuous motion. The angular coordinate is extended around the complementary circle by a continuous folded/clamped parameter, agreeing exactly with the given arc. All eleven declarations passed [47534015737](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47534015737). The actual source-to-checker assembly using these two results remains under audit.

[TubeBoundaryCharacter.lean](Geometry/KnotGeometry/TubeBoundaryCharacter.lean) proves that a homotopy of circle-valued maps on a compact metric parameter space changes its endpoints by a continuous real phase, using finitely many uniformly close comparisons. Shrinking a genuine disk-product tube to its core and lifting its core phase yields the complete boundary character with meridional exponent zero and longitudinal exponent equal to the core winding. Thus any continuous actual black source tube with the specified core has red-angle boundary character (0,-1). All six declarations passed [47535233114](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47535233114). This removes the red-on-black boundary-character assumption once an actual tube is supplied; the reciprocal black character and preferred longitude are still separate obligations.

[SourceCheckerMatch.lean](Geometry/KnotGeometry/SourceCheckerMatch.lean) proves the relative identification of the three actual panel-C meridional profiles with the central checker paths by a single jointly continuous boundary-fixed fibre coordinate change. Conjugating the checker multiplier gives a homeomorphism of the actual red exterior which is the identity outside the chosen arc, satisfies the +1 attaching equation, and replaces exactly the marked central paths while retaining the entire complementary source set, including end fibres. The surgery quotient map also retains arbitrary other attachments. All twelve declarations passed [47536274958](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47536274958). This establishes the central relative replacement on the actual m=0 source in its torus coordinates. It does not yet identify the complete planar checker splice, its outer collars and oriented endpoint data, or normalized framing.

[MiterEdge.lean](Geometry/KnotGeometry/MiterEdge.lean) proves local rational-inverse ambient charts for rectilinear polygonal tube edges with shared miter cross-sections, including positivity, injectivity, the common endpoint plane, separation of adjacent half-open edge patches, and genuine open neighborhoods at vertices. All ten declarations passed [47536507721](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47536507721) with the permitted axioms. The global cyclic tube assembly and the concrete black frame certificate are separate review candidates; this module is the local geometric foundation, not a normalized framed knot theorem.

[MiterTube.lean](Geometry/KnotGeometry/MiterTube.lean) assembles the actual rational-inverse miter edge charts into an embedded product tube for any embedded polygon with certified shared transverse sections. Compact separation handles all nonadjacent pairs, the common miter planes handle adjacent pairs, and the explicit inverse handles points on one edge. The tube interior is proved open, including at the vertices; its core has exactly the original polygon parameter. All twelve declarations passed [47538507461](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47538507461). This is a general reference-tube existence theorem in the topological category, not yet a preferred framing or a source-specific tube certificate.

[RectilinearFrames.lean](Geometry/KnotGeometry/RectilinearFrames.lean) certifies the actual panel-C black polygon's integer miter frames and instantiates the global reference-tube theorem. [BlackSourceTube.lean](Geometry/KnotGeometry/BlackSourceTube.lean) transports a sufficiently small such tube through the independently constructed red-exterior chart, proves its disjointness and open interior, and establishes the red character on its boundary. All 15 end declarations passed [frame audit 47541993442](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47541993442) and [actual black tube audit 47541997602](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47541997602), with only permitted axioms. This is the actual m=0 black reference tube, not yet its preferred-longitude normalization.

[BoundaryDegree.lean](Geometry/KnotGeometry/BoundaryDegree.lean) proves that every continuous circle-valued map on the boundary torus admits a unique pair of integer degrees and a continuous real phase correction. The proof lifts the map on the compact square, proves the seam increments are constant integers, and descends the periodic remainder. It also proves the longitude-reframing formula and the correction to degree zero when the meridian degree is one. All eleven declarations passed [47542347429](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47542347429) with permitted axioms. The construction does not assert that a normalized black meridian character already exists on the actual exterior.

Prompt 11 continuation checkpoint: 121 audited end declarations accepted in this prompt. The actual black reference tube and abstract longitude correction are verified. The independent black meridian character, dual-core cancellation model, and actual quotient-collar chart have revised review candidates awaiting their fresh audits; see the [checkpoint](results/STATUS.md#prompt-11-continuation-checkpoint). The actual preferred framing and full geometric Figure 2 remain open.

## Start here

- [Master proof plan](docs/PLAN.md) — scope, proof obligations and acceptance criteria.
- [Figure 2 transcription](docs/FIGURE2.md) — source, crossing labels, orientation convention, and outstanding ambiguities.
- [Earlier panel transcriptions and partial checks](docs/PANELS.md) — A, B, C, the local bridge pattern and the red component.
- [Disk-twist construction and box transfer](docs/BLOWDOWN.md) — checked projection and relative move certificates.
- [Relative B-to-C isotopy](docs/DETOUR.md) — the 44-move certificate and geometric detour lemma.
- [Geometric surgery arguments](docs/SOUNDNESS.md) — the boundary-preserving moves, their hypotheses and the remaining formal semantic bridge.
- [Uniform closed-family assembly](docs/ASSEMBLY.md) — the composed all-integer theorem, its precise meaning, and the independent controls.
- [Geometric realization of the signed diagrams](docs/REALIZATION.md) — exact polygon coordinates and the kernel-checked real-parameter embedding theorem.
- [Actual crossing-disk controls](docs/REALIZED_DISKS.md) — exact rational controls and kernel-checked disk boundary/intersection theorems on the realized m=0 polygons.
- [Geometric Lean module](Geometry/README.md) — actual topological fillings and audited smooth coordinate maps.
- [Maintenance and publication workflow](WORKFLOW.md) — required procedure for all updates.
- [Results ledger](results/STATUS.md) — what has actually been checked.
- [Lean certificate](Lean/KnotMoves.lean) and [parametric certificate](Lean/Figure2.lean) — kernel-checked combinatorial reductions of the lower-right panel for every integer m.

## Current milestone

A candidate signed Gauss word for the final panel with the twist box set to zero has 23 crossings. Its rotation system is planar (25 faces). A sequence of 43 local moves reduces it to the crossing-free circle: 5 type I, 9 type II, 29 type III. The independent computation checks the local face conditions, not just a sequence of alleged equivalent words. The diagram transcription still needs independent visual review. A 24-move open-tangle certificate removes one full twist; six additional R2 moves cancel a full twist against its inverse. The all-integer result follows by induction using the explicit pure-braid gluing operation. See [the twist proof](docs/TWIST.md). For the earlier panels, the local bridge word splice is certified, including arbitrary words in the twist slots; the candidate A, B, C linking matrices and the +1 blow-down coefficient are kernel checked at m=0. The local geometric arguments are written, and the closed-family diagrammatic assembly is now checked; the formal semantic bridge remains open.

**Kernel checked:** Lean 4.19.0 accepts `zeroTwist_certificate` with no axioms and `zeroTwist_reduces` with `propext` only. The independent Python replay and axiom whitelist also passed ([CI evidence](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47446597691)). The new theorem `final_panel_reduces (m : Int)` uses only `propext`, and the two finite twist certificates have no axioms ([CI evidence](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47449613622)). These results are about the explicitly defined combinatorial move calculus; no claim of a completed geometric formalization of Figure 2 is made.

**Prompt 4:** both the [disk-twist kernel audit](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47460811764) and the [relative-isotopy kernel audit](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47460811794) passed on Lean 4.19.0. The independent replays also passed. B49 was corroborated on targeted source reinspection, and the 22-crossing common diagram was independently reconstructed. B→C is certified in the relative diagram calculus for every integer twist exponent; C→D has a checked explicit PL twist projection, relative equivalence with a pure braid in the old box, and arbitrary-integer box transfer. The [geometric arguments](docs/SOUNDNESS.md) explain the two surgery operations, but are not yet formalized as diffeomorphisms of actual manifolds. No whole-figure or whole-paper completion is claimed.

The ten new Lean statements in [Figure2Panels.lean](Lean/Figure2Panels.lean) passed the [kernel and axiom audit](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47451351527): nine use no axioms and one uses only `propext`. See [the results ledger](results/STATUS.md) for precise limitations.

**Prompt 5 (geometry):** [Geometric filling audit 47465091579](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47465091579) passed. The pinned mathlib project under `Geometry/` proves actual homeomorphisms of the ±1 solid-torus fillings with the Euclidean unit sphere in ℂ², and smoothness of the disk-twist coordinate extensions. This is not yet a theorem about diffeomorphisms of the four panel surgery manifolds. The follow-up [audit 47467882781](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47467882781) also verifies actual complement and filling transport with other attachments, and an isotopy through embeddings for two compatible lifts of a fixed planar projection. The [framed-tube audit 47468666022](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47468666022) verifies an independent geometric definition of framed-link filling and homeomorphism under ambient transport of the parametrized tubes. The [ambient rotation audit 47469274005](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47469274005) additionally verifies a compactly supported smooth family of actual diffeomorphisms of ℂ × ℝ for every integer twist exponent, with explicit support and fixed-axis/core properties. The uniform closed-family composition has also passed its audit and is now on main. See [Geometry/README.md](Geometry/README.md) for precise statements and remaining hypotheses.

**Prompt 5 (uniform composition):** [audit 47469040695](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47469040695) passed. The theorem `KnotMoves.Figure2.Uniform.figure2_closed (m : Int)` proves a surgery chain from the explicit closed A family to the crossing-free circle with framing −1, for every integer m, using only `propext` and `Quot.sound`. The two non-isotopy rules are generic finite local templates: the capped bridge splice and a checked polygonal disk twist. The actual topological soundness of these rules remains to be formalized. All 77 finite diagnostic comparisons (11 closed presentations for m from −3 to 3) against independent slot insertion, signed Gauss-word normalization, planarity and framings passed. See [the assembly](docs/ASSEMBLY.md).

**Prompt 6 (local geometry):** [audit 47472051885](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47472051885) verified explicit ambient graph motions in an isolated slab and their effect on actual framed-tube fillings. A continuous vertical warp has an explicit inverse and fixes the slab exterior; a planar smooth motion lifts to an actual smooth three-dimensional diffeomorphism using a height cutoff. The local geometric hypotheses must still be established for the checked Gauss moves. See [the geometry module](Geometry/README.md).

**Prompt 6 (realization):** [audit 47472083381](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47472083381) verified six actual polygonal link realizations of the existing zero-parameter diagrams. The checker proves injectivity for every real segment parameter, identifies each parameter polygon with the ordinary circle, and proves that the distinct projected coincidences are exactly the opposite signed visits with the prescribed height order and transverse handedness. The actual words and sign sets are compared in Lean to the original source declarations, not just by Python. The coordinate data regenerated exactly in [run 47471423450](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47471423450). The integer framings are not yet realized by geometric tubes, and uniform marked-box realization and local-move soundness remain open.

**Prompt 6 (technical continuation):** [disk-geometry audit 47475335916](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47475335916) passed. The precise untwisted and twisted local PL strands of C are now verified embedded intervals, with exact original vertex and interpolation formulas. A fibrewise homeomorphism of ℂ × ℝ carries the former to the latter. Its multiplier is homotopic through nonvanishing complex factors to one circular full turn, fixed on the two outer height collars. The map acts on the whole transverse plane: the disk-preserving extension in the red unknot exterior, numerical framing theorem and global marked-context identification remain open. See [the geometry module](Geometry/README.md). Both counts remain six; the technical continuation is not a new task.

**Prompt 7:** [graph-disk audit](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47477566644) verified the actual blue and red graph-disk boundaries and complete real-parameter intersection lists on the previously checked polygons, not just algebraic intersection counts. The [solid-torus extension audit](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47477472099) verified an explicit radial homeomorphism extending any admissible nonzero complex factor to the unit disk, its core and boundary formulas, and descent of the full-turn homotopy to the genuine meridian circle, with normalized end map equal to the standard surgery twist. The actual collar/tube identification and linking/framing transport remain separate. Both audits use only the permitted axioms.

**Prompt 7 (framing and cancellation models):** [framing audit](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47478314785) proves the action of an arbitrary integer normal-disk twist on an actual reference tube, including its unchanged core/deleted region, exact attaching map, meridian/longitude slope loops and smooth polynomial collar coordinate maps. The [Hopf-pair audit](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47478279833) proves that surgery on two explicit product-framed coordinate Hopf tubes restores the ambient sphere by an actual exterior angle-exchange map and compatible gluing. The [relative Hopf extension](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47478793159) also proves this filling equivalence with further deleted regions and attaching maps, transported by the actual exterior involution. The latter is a standard geometric model, not yet the source A band-sum/cancellation theorem. The preferred longitude and blow-down framing-change comparison for the source black link, arbitrary marked Reidemeister/detour soundness and the smooth filled-manifold atlas still require proofs. No new axiom or transcription was introduced.


**Prompt 8 (marked collar recovery):** the [successful bicollar audit](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47479141238) accepts all ten declarations of [MarkedDiskCollars.lean](Geometry/KnotGeometry/MarkedDiskCollars.lean) with exactly the permitted three axioms. The actual closed graph bicollars and their complete real-parameter intersections with the other components are proved at m=0. This verifies the marked regions, not yet their identification with the source band-slide and full-twist replacements. The present prompt advances both counts to eight; no new transcription or completion is claimed.

**Prompt 12 — recovered verified developments.** The previous aggregate [audit 47543509808](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47543509808) passed on `8965a2c`. [QuaternionCharacter.lean](Geometry/KnotGeometry/QuaternionCharacter.lean) constructs an actual continuous circle-valued map on the complement of an embedded polygon, using non-antipodal radial quaternion transport, with no choice of spanning surface. Its 12 end declarations passed [47543309453](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47543309453) at `4d6265f` (job 145746233362). [CoreTubeFilling.lean](Geometry/KnotGeometry/CoreTubeFilling.lean) gives actual successive zero-core filling homeomorphisms of a solid torus whose composite fixes the outer boundary pointwise; its 13 end declarations passed [47543602604](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47543602604) at `86427a7` (job 145747150728). All 25 transitive axiom reports were inspected; only the permitted axioms occur. The exact audited sources are integrated. The polygon character is not yet a meridian-normalized character on the compactified source exterior, and the successive core model is not yet an identification of the actual blue bridge cancellation. The actual collar audit [47543553352](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47543553352) failed on a redundant tactic at the signed seam equality; the corrected source [ActualFillingCollar.lean](Geometry/KnotGeometry/ActualFillingCollar.lean) at `c2e84d9` passed [47562624293](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47562624293) (job 145807166933). All 12 end declarations were audited and use only the permitted axioms. The actual open quotient seam is homeomorphic to the signed open strip; the exterior rotation is the identity in its signed coordinates. The full smooth atlas remains open. Figure 2 and the paper remain open.

**Prompt 12 — additional verified geometry.** [Aggregate audit 47563399729](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47563399729) on `31a7907` passed, including all 37 previously integrated quaternion-character, core-filling and actual collar declarations. [ActualFillingInteriors.lean](Geometry/KnotGeometry/ActualFillingInteriors.lean) proves that the two actual open interior inclusions are disjoint open embeddings, together with the actual signed collar cover the entire filling quotient, and have explicit signed transition formulas. All 8 end declarations passed [47564027671](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47564027671) at `141f388` (job 145811594035). [RectangleContext.lean](Geometry/KnotGeometry/RectangleContext.lean) verifies all real half-open edge parameters in the complete projected A and C rectangles, not only the thin crossing slabs: A has edges 44 of black 1 and 68–70 of black 2 plus their final vertices; C has edges 32–34, 58, 66–67 of the black knot plus their final vertices. There are no additional non-boundary portions. All 6 declarations passed [47564229965](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47564229965) at `95c5fc8` (job 145812234396). The logs were inspected and contain only permitted transitive axioms. The exact accepted sources are integrated. The proof of smooth compatibility of this open cover and the relative planar/band replacement identifications remain open.

[PuncturedGridDegree.lean](Geometry/KnotGeometry/PuncturedGridDegree.lean) now passed [47563716444](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47563716444) on `9d09923` (job 145810617213). Its 8 end declarations have only permitted axioms. The real angle change of a continuous circle-valued path is independent of its lift, the circulation around a continuously filled cell is zero, and the total outer boundary circulation equals the sum over punctured cells. This is a genuine degree-additivity theorem for compatible continuous edge paths, not a linking symmetry assumption. The exact audited module is on main; the actual red graph-disk instantiation and oriented meridian comparison remain open.

The following proof candidates are isolated on review branches, **not accepted** until their full audits pass:

- [QuaternionMeridian.lean](https://github.com/JoseBrox/Knot-moves-formalization/blob/8cab06e4bc8841c6e4bffe80ffa95bc0e403b5aa/Geometry/KnotGeometry/QuaternionMeridian.lean) ([audit 47564023552](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47564023552)): exact local regularization and positive meridian degree criterion; the first audit failed on an ambiguous unfold and noncommutative reassociation.
- [PuncturedGridDegree.lean](https://github.com/JoseBrox/Knot-moves-formalization/blob/9d0992335812d5fb6f6bc45b589ba6a7cd1469c4/Geometry/KnotGeometry/PuncturedGridDegree.lean) ([audit 47563716444](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47563716444)): continuous path/square phase lifts and punctured-grid degree additivity.
- [QuaternionFarField.lean](https://github.com/JoseBrox/Knot-moves-formalization/blob/3f62e0a6467b8bf9aff5775c441edb6def77184f/Geometry/KnotGeometry/QuaternionFarField.lean) ([audit 47564457640](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47564457640)): uniform quantitative convergence at infinity; first audit found numeral-cast and name-resolution errors.
- [QuaternionMeridianFamily.lean](https://github.com/JoseBrox/Knot-moves-formalization/blob/d04f67eefd81e4660c3bb0f334dab6061e8c7c3f/Geometry/KnotGeometry/QuaternionMeridianFamily.lean) ([audit 47564572230](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47564572230)): cyclic invariance and full regularized meridian holonomy, stacked on corrected QuaternionMeridian.

The meridian criterion must still be instantiated on the actual polygon tubes and its oriented crossings. The far-field estimate must be connected to the compactification, and grid additivity must be instantiated on the actual red disk. Figure 2 is not complete.

**Prompt 13 — recovered verified meridian infrastructure.** [QuaternionMeridian.lean](Geometry/KnotGeometry/QuaternionMeridian.lean) proves the exact regularization of the singular edge transport: for perpendicular unit pure quaternions (e,w), the two radial directions (-Ae-Bw,Ae-Bw) give the normalized factor (B+Aew), including its continuous extension at (B=0). Its 12 audited declarations passed [47564023552](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47564023552) on `8cab06e` (job 145811580026). [QuaternionMeridianFamily.lean](Geometry/KnotGeometry/QuaternionMeridianFamily.lean) proves cyclic invariance of the complex holonomy coordinate and constructs an entire regularized family whose limiting map is multiplication by a fixed unit times the positive meridian coordinate. Its 10 audited declarations passed [47564572230](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47564572230) on `d04f67e` (job 145813303284). Both exact accepted modules are on main. All 22 end declarations were inspected and depend only on the permitted axioms. The family hypotheses are not yet instantiated on the source polygon meridians. The far-field candidate [47564457640](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47564457640) failed on two quaternion numeral rewrites, corrected on the review branch at [6ac07ac](https://github.com/JoseBrox/Knot-moves-formalization/commit/6ac07ac8d4302bef738cc0a41ca9eb00d1e3ba00); that revision subsequently passed its full audit. Both prompt counts advance to 13.

[QuaternionFarField.lean](Geometry/KnotGeometry/QuaternionFarField.lean) proves the uniform quantitative decay of the actual polygon-complement character to 1, bounded by (16N B/(‖p‖-B)), where (N) is the edge count and (B) bounds the sum of vertex norms in quaternion coordinates. The estimate uses explicit normalization and transport bounds and does not assume that the individual radial directions converge. All 9 end declarations passed [47565831323](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47565831323) on `6ac07ac` (job 145817247648). The exact audited module is on main. The extension to the specific spherical exterior remains the next step.

## The exact Gauss codes and recovered control diagrams

All four codes below are at **m = 0** (the twist boxes have no crossings). They are the actual words used by the Lean files, not simplified representations or inferred knot names. In each cyclic component word, `+i` (printed as `i`) denotes the **over** visit at crossing i, and `-i` the **under** visit. Separately, the list `positive` contains the positive-handed crossings, defined by the sign of det(tangent over, tangent under) in image coordinates (x right, y down); all other labels are negative-handed. The surgery coefficients are independent of writhe. For general m, the slots and full-twist convention are recorded in [the transcription](docs/FIGURE2.md), [earlier panels](docs/PANELS.md) and [the twist proof](docs/TWIST.md); the D family is explicitly evaluated in Lean.

These SVGs are **redraws recovered from the codes alone**, not copies or tracings of Akbulut's figure. Spherogram 2.4.1 computes an orthogonal grid embedding, using no source coordinates. A separate exact geometric round-trip check enumerates segment intersections, recovers the oriented cyclic words and handedness, and rejects unintended intersections or overlaps. The display has no twist-box marks at m=0. In panel A, the two black components are distinguished by dark gray/black, and the blue and red components retain their roles. Labels are the same crossing numbers as in the words. The source and recovered geometries can differ dramatically by planar deformation and choice of exterior face.

The local visual comparison is recorded in [docs/CONTROL.md](docs/CONTROL.md). **All four graphical round trips passed; visual fidelity is provisionally corroborated, not independently established for every source crossing.** Prompt 4 reinspection of both the journal and preprint corroborates B49 (also inherited by A): the long outer return passes under the outer and inner left hairpin strands consecutively. See the [local audit](docs/CONTROL.md#prompt-4--b49). The crossing data are unchanged. Independent human review is still welcome.

### Panel A — top

```text
Component 1 (upper black, framing 0):
[26, 7, -27, -26, -25, -24, 23, 22, -21, -20, -19, -18, 17, 16, -15, -14,
  -13, -12, -11, -10, -9, -8, 1, 2, 3, -4, -5, 6, -7, 27, -50, 51]

Component 2 (lower black, framing 0):
[48, -35, -16, 15, -34, 30, 10, 9, -29, 32, -2, 13, 33, 34, 35, 36,
  -37, -38, 39, 40, 41, 42, -43, -44, 45, -46, -47, -48, -32, -49, 28, 29,
  -30, -31, 12, -1, 49, -28, 8, 11, 31, -33, 14, -17, -36, 47, 52, -53]

Component 3 (blue, framing 0):
[50, 53, -52, -51]

Component 4 (red, framing +1):
[-3, 18, 37, -40, 21, -22, -41, 46, -45, 44, 25, -6, 5, 24, 43, -42,
  -23, 20, -39, 38, 19, 4]

positive = [2, 3, 4, 7, 9, 11, 13, 15, 16, 18, 20, 23, 24, 27, 29, 30,
  32, 34, 36, 38, 39, 41, 44, 45, 46, 47, 50, 51]
```

![Panel A: independent Gauss-code redraw, m=0](data/redraws/A.svg)

### Panel B — middle

```text
Component 1 (black, framing 0):
[1, 2, 3, -4, -5, 6, -7, 27, 48, -35, -16, 15, -34, 30, 10, 9,
  -29, 32, -2, 13, 33, 34, 35, 36, -37, -38, 39, 40, 41, 42, -43, -44,
  45, -46, -47, -48, -32, -49, 28, 29, -30, -31, 12, -1, 49, -28, 8, 11,
  31, -33, 14, -17, -36, 47, 26, 7, -27, -26, -25, -24, 23, 22, -21, -20,
  -19, -18, 17, 16, -15, -14, -13, -12, -11, -10, -9, -8]

Component 2 (red, framing +1):
[-3, 18, 37, -40, 21, -22, -41, 46, -45, 44, 25, -6, 5, 24, 43, -42,
  -23, 20, -39, 38, 19, 4]

positive = [2, 3, 4, 7, 9, 11, 13, 15, 16, 18, 20, 23, 24, 27, 29, 30,
  32, 34, 36, 38, 39, 41, 44, 45, 46, 47]
```

![Panel B: independent Gauss-code redraw, m=0](data/redraws/B.svg)

### Panel C — bottom-left

```text
Component 1 (black, framing 0):
[8, -9, 12, 17, -15, -6, 3, 19, -22, 23, -1, 2, -19, -20, 21, 22,
  -23, -18, -17, -26, 25, -14, 10, 11, 13, 15, 16, -21, 20, 4, -5, -16,
  18, -12, 14, 24, -29, -10, 9, -8, -11, -28, 27, -13, -7, 1, -2, -3,
  -4, 5, 6, 7]

Component 2 (red, framing +1):
[-24, -25, 26, -27, 28, 29]

positive = [4, 5, 8, 9, 10, 12, 13, 14, 15, 17, 20, 21, 25, 26, 27, 28]
```

![Panel C: independent Gauss-code redraw, m=0](data/redraws/C.svg)

### Panel D — bottom-right

```text
Component 1 (black, framing -1):
[8, -9, 12, 17, -15, -6, 3, 19, -22, 23, -1, 2, -19, -20, 21, 22,
  -23, -18, -17, -14, 13, 15, 16, -21, 20, 4, -5, -16, 18, -12, 11, -10,
  9, -8, 10, -11, 14, -13, -7, 1, -2, -3, -4, 5, 6, 7]

positive = [4, 5, 8, 9, 12, 13, 14, 15, 17, 20, 21]
```

![Panel D: independent Gauss-code redraw, m=0](data/redraws/D.svg)

Reproduce the controls with `python -m pip install -r code/requirements-redraw.txt` and `PYTHONHASHSEED=0 python code/redraw.py`. The [control job](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47454462482) produced the checked redraws. Spherogram is a visualization/checking dependency only, **not** a Lean proof dependency. Both derived controls are reproducible from the verified Lean files now in this repository. The [six-diagram control run](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47460811951) checked all signed Gauss round trips.

### Derived intermediate — disk-twisted C, before the relative reduction

This is **not a fifth source panel**. It is the new computational result of applying an explicit polygonal full twist to the three strands meeting the red disk, at m = 0. The framing is the separately calculated −1. Its signed code, including the nine new crossing labels 30–38, is:

```text
Component 1 (black, framing -1):
[8, -9, 12, 17, -15, -6, 3, 19, -22, 23, -1, 2, -19, -20, 21, 22,
  -23, -18, -17, -38, 37, -36, 31, -14, 10, 11, 13, 15, 16, -21, 20, 4,
  -5, -16, 18, -12, 14, 30, 36, 34, -35, -33, -32, -31, -30, -10,
  9, -8, -11, -37, -34, 32, 33, 35, 38, -13, -7, 1, -2, -3, -4, 5, 6, 7]

positive = [4, 5, 8, 9, 10, 12, 13, 14, 15, 17, 20, 21, 30, 33, 37, 38]
```

![Disk-twisted C: independent Gauss-code redraw, m=0](data/redraws/C-twisted.svg)

Spherogram independently reconstructed all 32 crossings and the exact code ([control run 47457166192](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47457166192)). There is no source drawing of this intermediate to compare directly; instead its construction from C and seven-move relative reduction to D are checked separately. See [disk-twist construction and limitations](docs/BLOWDOWN.md).

### Derived intermediate — common relative B/C tangle, closed at zero twist

This is **not another source panel**. It is the common endpoint of the 23-move and 21-move relative witnesses. At m=0 its three open black arcs are joined cyclically. The framing coefficients are transported.

```text
Component 1 (black, framing 0):
[1, 2, 3, -4, 5, 6, 7, -8, 9, -10, 11, -12, 13, -5, 14, -3,
  -15, -16, 17, 18, 10, -9, -19, -1, 16, -17, 20, 19, 8, -7, -21, -14,
  4, -22, 12, -11, -18, -20]
Component 2 (red, framing +1):
[-13, 22, 15, -2, 21, -6]
positive = [2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22]
```

![Common B/C diagram: independent Gauss-code redraw, m=0](data/redraws/BC-common.svg)

The [six-diagram control run](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47460811951) independently verified this exact signed code. The viewport was widened for the caption only; crossing geometry is unchanged. The actual three open words and all intermediate moves are in [Figure2Isotopy.lean](Lean/Figure2Isotopy.lean).

**Prompt 8 (local geometric framing and smooth seam):** [FramingWinding.lean](Geometry/KnotGeometry/FramingWinding.lean) proves local relative winding of the actual difference vectors of disjoint planar strands: one common signed full turn changes every lifted phase increment by its turn number, independently of lift choice. The finite signed double sum changes by n times the product of the two algebraic passage counts. For a push-off with the same signed passages, a negative turn contributes minus the square of that count. This is a geometric local framing calculation, conditional on continuous angle lifts; the global linking-number and preferred-longitude comparison remains open. [Audit 47507548850](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47507548850) passed all ten declarations.

[SmoothCollarGluing.lean](Geometry/KnotGeometry/SmoothCollarGluing.lean) proves that the actual topological quotient of two half-collars joined along their zero sections is homeomorphic to the ordinary signed collar, with inverse continuity by closed pasting. It constructs its singleton charted-space and smooth-manifold instances for a vector-space base and a mathlib diffeomorphism induced by smooth product-form half-collar maps. A separate chartwise criterion turns a homeomorphism of given charted spaces into an actual diffeomorphism when explicit coordinate maps and their inverses agree locally with smooth extensions. The global atlas of a filled link exterior and the application to each actual surgery map remain open. [Audit 47507594027](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47507594027) passed all ten declarations.

[SphericalRedTube.lean](Geometry/KnotGeometry/SphericalRedTube.lean) constructs an actual product-framed tube about the coordinate unknot in the unit 3-sphere, with its exterior identified with the spherical cap. The product longitude bounds an explicit injective exterior disk. The +1 reframe has natural attaching coordinates (v,v*u); the filling-piece homeomorphism extending (v,u)↦(v*u,u⁻¹) converts this to the canonical +1 attachment (v*u,v). The actual single-component +1 tube filling is homeomorphic to the sphere. All 13 declarations passed [audit 47516524970](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47516524970). The comparison with the actual red source and the surviving black tube is separate.

## Reproduce

From the repository root, with Python 3 and the Lean version specified in [lean-toolchain](lean-toolchain):

```sh
python3 code/check_certificate.py
python3 code/check_tangles.py
python3 code/check_panels.py
python3 code/check_disk_twist.py
python3 code/check_relative.py
export LEAN_PATH="$PWD/Lean"
lean -o Lean/KnotMoves.olean Lean/KnotMoves.lean
lean -o Lean/Tangles.olean Lean/Tangles.lean
lean -o Lean/Figure2.olean Lean/Figure2.lean
lean -o Lean/FramedLinks.olean Lean/FramedLinks.lean
lean -o Lean/Figure2Panels.olean Lean/Figure2Panels.lean
lean -o Lean/Relative.olean Lean/Relative.lean
lean -o Lean/DiskProjection.olean Lean/DiskProjection.lean
lean -o Lean/Figure2Blowdown.olean Lean/Figure2Blowdown.lean
lean -o Lean/Figure2Slide.olean Lean/Figure2Slide.lean
lean -o Lean/Detour.olean Lean/Detour.lean
lean -o Lean/Figure2Isotopy.olean Lean/Figure2Isotopy.lean
lean -o Lean/SurgeryAlgebra.olean Lean/SurgeryAlgebra.lean
lean -o Lean/NamedDiagrams.olean Lean/NamedDiagrams.lean
lean -o Lean/UniformFamilies.olean Lean/UniformFamilies.lean
lean -o Lean/UniformMoves.olean Lean/UniformMoves.lean
lean -o Lean/NamedSurgery.olean Lean/NamedSurgery.lean
lean -o Lean/UniformSurgery.olean Lean/UniformSurgery.lean
lean Lean/ExportUniform.lean > /tmp/uniform-words.txt
python3 code/check_uniform.py /tmp/uniform-words.txt
```

The diagrammatic Lean files use Lean's own libraries, no mathlib. For the separate actual geometry project, see [Geometry/README.md](Geometry/README.md). The checker uses only the Python standard library. The Lean files are the source of truth for the words, braids and certificates; Python independently reconstructs rotation systems and replays the finite certificates.

The published paper is linked rather than copied: [author's preprint, Figure 2 (p. 4)](https://www.selmanakbulut.com/papers/cs.pdf), [journal version, Figure 2 (p. 2173)](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n3-p18-p.pdf). The supplied scan is not redistributed.

## Repository layout

| Path | Purpose |
| --- | --- |
| `docs/` | Mathematical specification, source transcription and plan |
| `Lean/` | Auditable certificate checkers and uniform diagrammatic formal statements |
| `Geometry/` | Pinned mathlib project for actual geometric topology and smooth maps |
| `code/` | Independent reproducibility and drawing tools |
| `data/redraws/` | Generated control SVGs from the actual Gauss codes |
| `results/` | Evidence and status, including unresolved obligations |
| `.github/workflows/` | Automated verification, when enabled |

The project deliberately separates the original geometric statement, its human transcription, the combinatorial certificate, and the formal semantic bridge. See the [status ledger](results/STATUS.md) before citing any result.

[SmoothFillingTransitions.lean](Geometry/KnotGeometry/SmoothFillingTransitions.lean) proves smooth polar overlap maps and both inverse extensions for the actual independently defined signed seam and both solid-torus interiors. For every integer (n), the actual interior rotation is the restriction of a smooth diffeomorphism of `ℂ × Circle`, and the earlier signed seam identity applies. Its 17 declarations passed [47567442095](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47567442095) at `675d328` (job 145822308567); all reports contain only the allowed axioms. The independently defined full quotient atlas must still be assembled from these charts; arbitrary exterior/multi-component and smooth PL realization comparisons remain open.

**Prompt 13 — audited orientation transport.** [`FramingOrientation.lean`](https://github.com/JoseBrox/Knot-moves-formalization/blob/0ce2721189f4fdf286cfec1cab6f1a82e781a615/Geometry/KnotGeometry/FramingOrientation.lean) proves actual disk-coordinate reversal, invariance of the removed tube and its core, and the change of angular characters under inversion and reparametrization. The simultaneous reversal retains meridional exponent +1 and reverses the longitudinal exponent; it is a choice of convention, not a proof yet of the reciprocal source exponent. All 11 declarations passed the [geometric audit](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47567486707) with only the allowed axioms.

**Prompt 13 — actual compactified black complement.** [`CompactBlackCharacter.lean`](https://github.com/JoseBrox/Knot-moves-formalization/blob/22e130a4dd1286b3de9f072d67790a6350760e26/Geometry/KnotGeometry/CompactBlackCharacter.lean) constructs a continuous circle character on the actual spherical complement of the source black knot, extending the quaternion character with value 1 at the missing north point. It proves exact agreement on finite points and continuity at north using compact bounded images and the quantitative far-field estimate. All 10 audited declarations passed [run 47567782875](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47567782875), job 145823376618, with only the allowed axioms. The reciprocal red degree and normalized source boundary restriction remain separate obligations.

**Prompt 13 — geometric midpoint-meridian degree.** [`PolygonMeridian.lean`](https://github.com/JoseBrox/Knot-moves-formalization/blob/cc45fa48564fd3212334f0d20560d8fc34ce86d0/Geometry/KnotGeometry/PolygonMeridian.lean) derives the singular-factor regularization from actual radial directions on a perpendicular disk at the midpoint of any embedded polygon edge, given a disk of positive radius avoiding the polygon except at the center. It proves that the actual quaternion character on its oriented meridian has degree +1, with no linking-number assumption. All 12 audited declarations passed [run 47568312722](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47568312722), job 145825078762, with only the allowed axioms. The certified panel-C miter-tube instantiation is in the separate black-meridian-boundary review.

**Prompt 13 — homotopy invariance of puncture circulation.** [`PerimeterHomotopy.lean`](https://github.com/JoseBrox/Knot-moves-formalization/blob/9534ace4aa4f695e218806cfb626b019034f5998/Geometry/KnotGeometry/PerimeterHomotopy.lean) derives the exact phase-change rules for products, inverses, powers and continuous real corrections, and proves circulation invariance under a jointly continuous homotopy of the four oriented perimeter paths with matching corner paths. All 9 declarations passed [run 47568387567](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47568387567), job 145825319109, using only the allowed axioms. The reduction of each actual red puncture to a small oriented meridian is still required.

**Prompt 13 — shrink puncture perimeters.** [`RectangleShrink.lean`](https://github.com/JoseBrox/Knot-moves-formalization/blob/a39331394ad29cb70c2d0e0b26b2269c7cab61eb/Geometry/KnotGeometry/RectangleShrink.lean) gives an explicit homotopy from the oriented rectangular perimeter around a single interior puncture to the perimeter of an arbitrarily small centered square in that cell. Its four side maps are continuous, match at corners, avoid the puncture, and preserve character circulation. All 15 end declarations passed the [geometric audit](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47568397129), job 145825350516, with only the allowed axioms. Identifying the three resulting small square windings with the signed local meridians of the actual black tube is the next step.


## Prompt 13 — checkpoint and immediate dependencies

105 audited end declarations have been integrated into main during this prompt, comprising 22 recovered from the previous review and 83 new. All accepted end-declaration axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The integrated meridian/far-field aggregate audits [47565903480](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47565903480) and [47566650331](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47566650331) passed; more recent expanded aggregate audits were still running at this checkpoint. The individual module audits, rather than an unobserved latest aggregate result, are the evidence for the new modules. The all-integer combinatorial theorem is unchanged.

**Remaining review queue (not accepted as verified on main):**

| Module | Exact review revision | Evidence / remaining check |
| --- | --- | --- |
| BlackMeridianBoundary | [bac55da](https://github.com/JoseBrox/Knot-moves-formalization/commit/bac55dad82be5349f2fe3bafceb73abc6f6e9621) | All 10 end declarations, including the actual black meridian degree and preferred tube, had permitted axiom reports in [47568326506](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47568326506), but the file failed on a namespace-opening syntax diagnostic and redundant tactic. Corrected revision has [47569444827](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47569444827) pending. |
| RedPunctureGrid | [d88674b](https://github.com/JoseBrox/Knot-moves-formalization/commit/d88674b04a7e1524a72a059b8d7a0a60e9c90076) | [47568315797](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47568315797) failed on definitional reduction of the third puncture coordinate. Corrected; [47569691478](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47569691478) pending. |
| ActualSmoothPatches | [b8c7cd6](https://github.com/JoseBrox/Knot-moves-formalization/commit/b8c7cd625055b0553de48ba2b14fcd26a8e25442) | [47568936272](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47568936272) failed on six elaboration goals involving patch domains and inverse congruences. Corrected candidate requires a fresh clean audit. |
| PuncturedTubeCharacter | [5eae4c8](https://github.com/JoseBrox/Knot-moves-formalization/commit/5eae4c800dddfc74ea82b46787b135e97e4890a1) | Radial deformation to boundary characters on compact punctured-tube families; [47569155973](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47569155973) pending. |

**Next proof order.** (1) Audit the actual source black tube normalization, then use the compactified character and consistent simultaneous coordinate/character orientation reversal to obtain a normalized spherical boundary character. Complete the red puncture grid and use the accepted shrinking and circulation theorems to identify the three signed local meridians, compare the outer perimeter with the oriented red core, and prove the reciprocal degree (do not substitute an assumed linking symmetry). (2) Apply the resulting actual character formulas to the verified relative exterior twist and filling construction. Complete the blue bridge cancellation and checker-context identification with the source panels. (3) Audit the actual three-patch smooth overlap system, assemble a genuine charted smooth manifold, extend to the actual multi-component filling maps and smooth realizations of the all-integer source families, and prove uniform geometric soundness. Only after these and source fidelity are established may Figure 2 be declared complete and the paper phase begin.

Figure 2 and the full paper remain incomplete. Both prompt counts remain 13. No new assumptions about linking or smooth filling soundness have been promoted to axioms.

## Prompt 14 — recovered clean geometry audits

The three corrected review modules are now accepted and integrated: [BlackMeridianBoundary](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47569444827) (10 declarations, actual meridional degree +1 and integral preferred-longitude normalization of the panel-C reference tube), [RedPunctureGrid](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47569691478) (9 declarations, exact punctures and their three-cell grid), and [ActualSmoothPatches](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47569799049) (16 declarations, actual partial homeomorphisms covering the quotient, with smooth forward and inverse overlap maps). All 35 end-declaration axiom reports inspected; only propext, Classical.choice, Quot.sound. The previous checkpoint's review queue is historical. The punctured-tube candidate failed on a parser ambiguity and dependent rewriting; corrected on review/punctured-tube-character at 5a8a5a5, not yet accepted. Both counts advance to 14. Reciprocal degree, full source comparison and global smooth manifold construction remain open.

**Prompt 14 — punctured-tube phase.** [PuncturedTubeCharacter.lean](https://github.com/JoseBrox/Knot-moves-formalization/blob/5a8a5a5d8346bc84b00775318f7804ebe652a0e7/Geometry/KnotGeometry/PuncturedTubeCharacter.lean) proves radial inflation of the actual punctured solid torus, and the continuous real correction of a boundary character on any compact family. With meridional exponent 1 and a single-valued longitude angle, the character differs from the actual normal-coordinate phase by a continuous real correction. All 7 end declarations passed [47584527458](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47584527458), job 145876357371, with only the allowed axioms. The exact module is on main.

**Prompt 14 — actual global filling atlas.** [ActualFillingAtlas.lean](https://github.com/JoseBrox/Knot-moves-formalization/blob/ee4ea6184496a78538752aa00635bb83299a6b70/Geometry/KnotGeometry/ActualFillingAtlas.lean) constructs a ChartedSpace on the genuine quotient of two solid tori, using ordinary manifold charts on the verified interior and seam patches with a common three-dimensional real vector model. It proves all nine types of transitions smooth and establishes IsManifold for each smooth angular attaching diffeomorphism. All 7 end declarations passed [47587322184](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47587322184), job 145885300001, only propext, Classical.choice, Quot.sound. This is a global smooth atlas on the filling model, not yet a proof of all the source-specific surgery maps or the arbitrary-m realization of the diagram sequence.

**Prompt 14 — exact square winding.** [SquarePhaseDegree.lean](https://github.com/JoseBrox/Knot-moves-formalization/blob/4782305e7eba75e48fe5bf59cda71fc8d655a89f/Geometry/KnotGeometry/SquarePhaseDegree.lean) proves the phase-change rules for the entire four-sided square perimeter, including reversal, powers and globally defined continuous real corrections. Its square_degree theorem establishes the actual normalized complex phase winding 2π by computing a continuous real argument on the right half-plane and transporting the other three sides. All 13 end declarations passed [47587062267](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47587062267), job 145884462869, with only the allowed axioms. The exact audited module is integrated. It supplies the common phase-degree calculation for the red puncture and outer-perimeter comparisons.

### Prompt 14 — current checkpoint

**62 audited declarations integrated on main** in this prompt: 35 recovered from prompt 13, and 27 newly accepted (PuncturedTubeCharacter 7, ActualFillingAtlas 7, SquarePhaseDegree 13). Every accepted end declaration's transitive axiom report was inspected; only propext, Classical.choice and Quot.sound. The recovery aggregate [47584580429](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47584580429) passed. The entire two-solid-torus quotient has an independently constructed compatible smooth atlas; the global rotation diffeomorphism and general multi-component source fillings remain separate tasks.

The exact mathematical reciprocal-degree proof design is now recorded in [RECIPROCAL_DEGREE.md](docs/RECIPROCAL_DEGREE.md). It calculates the expected local signs (-,+,+) by actual miter normal coordinates and continuous phase comparison, hence outer circulation +2π, then transfers this to the actual red core and explicitly converts orientations for the normalized framing transport. This is not yet a kernel-accepted final source reciprocal-degree theorem.

Pending candidate revisions at this checkpoint (not accepted into main):

| Module | Exact revision | Latest geometric audit at checkpoint |
| --- | --- | --- |
| RedLocalNormal | [a33bbf19](https://github.com/JoseBrox/Knot-moves-formalization/commit/a33bbf19a6c6fedfa741327a9d7234fd54a6da6d) | [47587325988](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47587325988) — in_progress |
| RedCellDegree | [83cad517](https://github.com/JoseBrox/Knot-moves-formalization/commit/83cad517547655905db8ccf9fab27680a573e42b) | [47587638849](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47587638849) — in_progress |
| RedPerimeterDegree | [969d6b7c](https://github.com/JoseBrox/Knot-moves-formalization/commit/969d6b7c476f0a106db075e2dce0c07fda33e5c8) | [47587648807](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47587648807) — in_progress |
| RelativeFramingTransport | [71b470bb](https://github.com/JoseBrox/Knot-moves-formalization/commit/71b470bb4fd83c4463ab80d2bd1a0fafdf379f26) | [47587690280](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47587690280) — in_progress |
| ActualSourceFraming | [3f6dfaf5](https://github.com/JoseBrox/Knot-moves-formalization/commit/3f6dfaf5eafe498f08d88aa40c56ce20c2a4c874) | [47588217826](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47588217826) — in_progress |
| ActualFillingRotation | [91f28157](https://github.com/JoseBrox/Knot-moves-formalization/commit/91f28157fd3056761980e8e4eba16c89e2b9326e) | [47588108718](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47588108718) — in_progress |

The prior RedLocalNormal audit failed on complex-coordinate continuity, and the repaired revision explicitly supplies the imaginary unit constant. RedCellDegree and RedPerimeterDegree previously failed in their dependencies, not yet in a clean end-to-end audit. RelativeFramingTransport previously omitted the section continuity hypothesis for its seam correction; the revised statement includes it. ActualSourceFraming's first audit found four implementation errors in cap restriction and norm inequalities; the revised proofs address these diagnostics. ActualFillingRotation's first audit found namespace and smooth composition domain errors; the revised proof addresses them. No claim is made that the repaired candidates compile until a successful audit is inspected.

Next: recover the exact current review audits, finish the three actual cell circulations and the red-core comparison, then combine with the cut-exterior source-character package and the supported replacement character transport to establish the actual m=0 black framing change. Complete the outer checker context and source blue-band cancellation; verify uniform global rotation, extend the smooth atlas to the multi-component fillings and the actual integer-parameter source realizations, prove the remaining local diagram-move soundness and independently review the source. Figure 2 and the full paper remain incomplete. Both prompt counts remain 14.

## Prompt 15 — recovered source geometry audits

Accepted [RedLocalNormal](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47587325988) (14 end declarations, actual normal-coordinate formulas and local small squares in the embedded source tube) and [RelativeFramingTransport](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47587690280) (4 end declarations, actual supported checker filling map and conditional character transport). All 18 reports inspected and only propext, Classical.choice, Quot.sound occur. Both exact audited sources integrated. The cell/outer-perimeter comparison, the source framing package and global rotation had failed on Lean elaboration/namespace and elementary inequality goals; corrected revisions submitted to review, not yet accepted. Both counts advance to 15. Figure 2 and full paper remain incomplete.

**Prompt 15 — global smooth integer rotation.** [ActualFillingRotation.lean](https://github.com/JoseBrox/Knot-moves-formalization/blob/93cf7d86fb6f51f29d24c2d1023b2194e58e8e45/Geometry/KnotGeometry/ActualFillingRotation.lean) proves the actual quotient rotation and its inverse smooth in the independently constructed filling atlas, for every integer n. The three actual patch maps are smooth with smooth inverses, and the map is an interior polynomial rotation on the left, the identity on the right, and the identity in signed seam coordinates. All 11 end declarations passed [47590436704](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47590436704), with only propext, Classical.choice and Quot.sound. This uniform diffeomorphism theorem is accepted on main. It concerns a two-solid-torus filling with smooth angular gluing; the paper's all-integer embedded link family, its supported PL checker representative, general multi-component smooth fillings and their identification with standard smooth S³ are not inferred from it.

**Prompt 15 — reusable staged gluing.** [SequentialGluing.lean](https://github.com/JoseBrox/Knot-moves-formalization/blob/469fee58120bd4731ee774e5c04e964774c3f98b/Geometry/KnotGeometry/SequentialGluing.lean) proves actual homeomorphism of simultaneous and sequential quotient gluings for arbitrary attaching maps. Both inverse maps and all three piece maps are explicit. All 9 end declarations passed [47591006220](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47591006220), with only permitted axioms. This is general surgery infrastructure, not an identification of a particular link with the two successive core fillings. In particular it enables meridional restoration of the red piece before black filling, and is also relevant to the blue cancellation.

**Prompt 15: actual source framing.** [Audit 47591411521](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47591411521) passed all eight named declarations in `ActualSourceFraming.lean`, at 35d634e29af1f4ddebfb85718ea344e51350cda6. The actual surviving tube can be chosen in the strict cap of the checker match, and all three normalized boundary-character inputs follow from the sole reciprocal red-core phase formula. This closes the source normalization and restriction construction, not yet the independent reciprocal degree calculation.

**Prompt 15: perimeter-to-core degree.** [Audit 47591407827](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47591407827) passed all nine named declarations in `RedPerimeterDegree.lean`, at 55ee88eca170f3c3fe109ba891ddf71a3cda204c. The actual graph perimeter under the rounded compactification is the oriented red core, its three-part subdivisions have additive phase change, and an outer circulation of 2π forces the reciprocal red-core exponent +1. The proof assumes neither linking symmetry nor a reparametrization-degree theorem. The remaining audited input is the sum of the actual three local circulations.

**Prompt 15: cut meridional restoration.** [Audit 47591887762](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47591887762) passed all nine named declarations in `CutMeridionalFilling.lean`, at 4c573687293f77eceae50884dac67f6c74e8fabc. An open deleted region contained strictly in the exterior solid torus remains exactly its embedded image in the bidisk sphere after meridional filling. The quotient identification and restored surviving tube are constructed, with their actual piece maps, not postulated. This is general infrastructure for the relative surgery proof.

### Prompt 15 checkpoint — geometric infrastructure and red replacement

64 named declarations accepted during this prompt, across RedLocalNormal (14), RelativeFramingTransport (4), ActualFillingRotation (11), SequentialGluing (9), ActualSourceFraming (8), RedPerimeterDegree (9), and CutMeridionalFilling (9). All passed individual compilation and transitive axiom audits; the integrated main-branch audit has been submitted but its result was not yet observed at this checkpoint.

The reciprocal perimeter comparison is now audited. The remaining local-cell audit is separate, and the final assembly of the reciprocal phase with actual normalized source framing is submitted. The general intrinsic-longitude uniqueness proof uses extension over the deleted tube and a real lift of every circle-valued character on the restored sphere. The actual red pair and replacement constructions compare actual two-component and one-component tube surgeries, not only abstract framed words. These five review commits remain unaudited at this checkpoint and are not imported into main:

| Module | Review commit | Audit |
| --- | --- | --- |
| RedCellDegree | [91967b1f](https://github.com/JoseBrox/Knot-moves-formalization/commit/91967b1fcb677f101cda03bbe78d5d7766b686a1) | [47591877427](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47591877427) — result not yet observed |
| IntrinsicLongitude | [07a30849](https://github.com/JoseBrox/Knot-moves-formalization/commit/07a308498a3a3a113e0f82cc33fae1649af16b3d) | [47591882618](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47591882618) — result not yet observed |
| ActualRedPair | [7b42b4df](https://github.com/JoseBrox/Knot-moves-formalization/commit/7b42b4dfbf481c6919acdf3263a874a5ddbc7dfc) | [47591547414](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47591547414) — result not yet observed |
| ActualRedReplacement | [0a9541b4](https://github.com/JoseBrox/Knot-moves-formalization/commit/0a9541b4009c021286eb6013d8b6ab994f4199d3) | [47592535002](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47592535002) — result not yet observed |
| ActualReciprocalDegree | [3f041113](https://github.com/JoseBrox/Knot-moves-formalization/commit/3f041113cb81cb5ae44282446deb398ae4b978b7) | [47592488188](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47592488188) — result not yet observed |

**Remaining completion gates.** Complete the reciprocal and actual replacement audits; identify the checker replacement with the complete independently transcribed planar output and its orientation/framing conventions; prove actual blue-band/context cancellation (the two standard core fillings alone do not imply this); establish actual ambient R-move identifications in the marked contexts and extend the actual embeddings uniformly to all integer m; finish compatible smooth realization of the entire surgery chain and identification with standard smooth S³. Independent external source review also remains. The all-integer combinatorial theorem is unchanged. No change to completion criteria or extra trusted axioms. The whole-paper phase has not begun.

**Reuse and engineering.** The bottleneck is the missing formal geometric knot/surgery layer, not crossing computation alone. General winding, intrinsic boundary character methods, actual tubular and seam constructions, supported replacements, sequential gluing, and smooth integer rotations are intended as reusable infrastructure. The pinned Lean/mathlib dependency remains unchanged. This environment has no local Lean executable and direct dependency downloads fail, so review compilation relies on remote GitHub Actions; the current main audit is distinct from the successful individual audits.

**Prompt 16 — intrinsic integer framing.** [`IntrinsicFraming.lean`](https://github.com/JoseBrox/Knot-moves-formalization/blob/ff3012dc565b65ff90e5f2f938d5ff23f638b386/Geometry/KnotGeometry/IntrinsicFraming.lean) passed all ten named declarations in [audit 47594357770](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47594357770), job 145907761011, using only the permitted axioms. A normalized character on the whole exterior detects an intrinsic integer coefficient: reframing by n changes it by n, the preferred tube has coefficient zero and the same core/removed set, and surgery with the detected coefficient equals surgery on the reframed preferred tube. In particular a detected −1 coefficient gives actual −1 surgery. The generic result does not itself construct the normalized characters on the complete panel-specific sphere exteriors; those applications remain separately audited.
