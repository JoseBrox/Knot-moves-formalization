# Results ledger

## 2026-12-05 — initialization / first reduction

- Source confirmed: preprint p. 4 and Annals p. 2173, Figure 2; accompanying proof text inspected.
- Candidate final-panel m=0 transcription: 23 crossings, 46 visits; connected rotation system with 25 faces. No independent human transcription review yet.
- Exact Python search found a sequence of 43 reducing Reidemeister moves; each proposed move was checked for an appropriate face and local over/under and handedness conditions, with planarity checked after every nonempty step. The final word is empty (one crossing-free component). The retained certificate is replayable by the independent checker in `code/`.
- Lean source is a candidate: no local Lean binary was available, and external download was unavailable in the local environment. A successful CI run and axiom report are required before promotion to kernel-checked status.
- The all-integer parameter elimination has a promising sphere-twist argument, but no verified proof of its identification with the source or Lean implementation. The earlier panel transitions, framed-link semantics, Kirby moves, and the final geometric statement remain open.
- No proof of the complete paper is claimed. No original image or PDF is copied into the repository.

Next: independently review the D transcription and verify the Lean build/axiom report (P1–P2); then prove the symbolic twist removal (P3). See [master plan](../docs/PLAN.md).

## 2026-12-05 — kernel check and symbolic-twist lemma

[Commit ce64ea7](https://github.com/JoseBrox/Knot-moves-formalization/commit/ce64ea7f641f9016bbf5bbff27e5c1d3e26fd6d2) was checked by [GitHub Actions run 47446597691](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47446597691), job 145437517481, which completed successfully. The logs report:

```text
Initial: 23 crossings, 25 faces
Verified 43 moves: R1=5, R2=9, R3=29; final word empty.
Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
'KnotMoves.Figure2.zeroTwist_certificate' does not depend on any axioms
'KnotMoves.Figure2.zeroTwist_reduces' depends on axioms: [propext]
```

The CI proof audit passed. These two theorems are now **kernel checked** for the combinatorial model. The geometric soundness of the move calculus and transcription fidelity are not formalized. The Lean source and certificate are unchanged in the documentation update.

A [general geometric full-twist absorption lemma](../docs/TWIST.md) is proved on paper, conditional on its explicit cylinder/collar setup; its application to Figure 2 and its Lean formalization remain open. Next: independent visual review of P1 and P3, then formalize the parametric move and transcribe the preceding panels.

## 2026-12-05 — challenge tracking (prompt 2)

README now includes the originating challenge link, the two cumulative prompt counts, and an explicit per-panel status. See [PROMPTS.md](PROMPTS.md). Figure 2 remains the priority; no completion claim has been made.

## 2026-12-05 — prompt 2: all integer exponents for panel D

[Review commit ca26f00](https://github.com/JoseBrox/Knot-moves-formalization/commit/ca26f00ec42ac6cd1dcc2b7610ea68a06ee4465c) passed [Actions run 47449613622](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47449613622), job 145447748922, using Lean 4.19.0. The log reports:

```text
'KnotMoves.Figure2.plus_certificate' does not depend on any axioms
'KnotMoves.Figure2.cancellation_certificate' does not depend on any axioms
'KnotMoves.Figure2.arbitrary_twist' depends on axioms: [propext]
'KnotMoves.Figure2.final_panel_reduces' depends on axioms: [propext]
```

P3's **combinatorial** theorem is now kernel checked, with an explicit signed braid evaluation, local open-tangle face moves (including inverses), and induction over all integer exponents. The formal theorem reduces a closed signed Gauss diagram, not a smooth embedding. Its closure at zero agrees with the previous 23-crossing word. The independent Python checker for the new certificate was also verified by the successful follow-up [CI run 47450406418](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47450406418), job 145450414465. No mathlib or new axioms were added.

```text
Positive full twist: 24 local moves verified {('fwd', 1): 2, ('fwd', 2): 4, ('fwd', 3): 14, ('rev', 1): 4}
Inverse cancellation: 6 R2 moves verified
Zero-twist closure matches original signed word
Five representative closed diagrams are planar
```

The second CI run repeated the same Lean axiom audit successfully. The five planar examples are smoke tests only; the Lean induction is the proof for all integers.

## 2026-12-05 — prompt 2: earlier panel transcriptions and partial certificates

[Commit 6998537](https://github.com/JoseBrox/Knot-moves-formalization/commit/69985375ad154b6f53761bec5be5bdb22043d891) passed [Actions run 47451351527](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47451351527), job 145453638680, on Lean 4.19.0. All ten new statements passed the axiom audit. The exact results were:

```text
panel_words_valid      no axioms
matrix_A               no axioms
matrix_B               no axioms
matrix_C               no axioms
uniform_reconnection   [propext]
middle_zero_matches    no axioms
bridge_splice_matches  no axioms
bridge_block_sums      no axioms
red_pattern            no axioms
blowdown_coefficient   no axioms
```

[FramedLinks.lean](../Lean/FramedLinks.lean) defines explicit multi-component signed words, integer coefficients, local word operations and linking arithmetic. [Figure2Panels.lean](../Lean/Figure2Panels.lean) records the zero-twist A/B/C candidates and the local calculations. Independent Python rotation-system checks performed during transcription gave 53/55, 49/51, 29/31 crossings/faces respectively. The reproducible checker [check_panels.py](../code/check_panels.py) reconstructs these from the Lean data; its independent Python check step passed in [CI run 47451900472](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47451900472), job 145455529656. The audited Lean source is unchanged from the successful run 47451351527. The word splice matches B exactly, with a symbolic identity for arbitrary words inserted in the three unchanged slots. Both signs of one pure full twist contribute zero to the upper/lower crossing sum. The two remaining B/C components have the same linking matrix at zero twist; the red C visit pattern and the numerical blow-down coefficient −1 are kernel checked. None of these facts is a geometric soundness theorem.

The B→C search has not established isotopy. Direct trial insertion of a full twist in the apparent red intervals failed the planar test, so no C→D word equivalence is asserted. The A→B geometric cancellation is still a proposed local explanation. The detailed trace landmarks and limitations are in [PANELS.md](../docs/PANELS.md). Figure 2 and the full paper remain incomplete. Prompt count remains two.

## 2026-12-05 — prompt 3: independent control drawings

Local installation attempts for Spherogram, SnapPy and Regina were blocked by network/DNS access. The Spherogram installation and actual reconstruction then succeeded through the repository's read-only [control workflow run 47454462482](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47454462482), job 145464277567. It reports:

```text
Panel A: 53 crossings; 4 components; exact geometric Gauss round trip passed
Panel B: 49 crossings; 2 components; exact geometric Gauss round trip passed
Panel C: 29 crossings; 2 components; exact geometric Gauss round trip passed
Panel D: 23 crossings; 1 components; exact geometric Gauss round trip passed
```

All four SVG controls were generated from Lean data alone. The comparison with the source and remaining ambiguities are documented in [CONTROL.md](../docs/CONTROL.md). B49 and full independent visual review remain open; no crossing code was changed. The README now shows all four exact codes, each with its control redraw, and prompt counts of three for both goals. No change to proof semantics is claimed from the drawing software.

## 2026-12-05 — prompt 3: explicit disk-twist computation and relative certificates

The independent Python step of [run 47457166102](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47457166102) completed successfully for the new disk-twist model. Exact rational segment projection, relative rotation-system planarity, seven moves to D with the old box, and the 12-move transfer for each sign are checked by code/check_disk_twist.py on the [pinned review commit](https://github.com/JoseBrox/Knot-moves-formalization/tree/3a78de4206615c16dd3d7e58f66015d37f21314a). All five independent Spherogram controls passed in [run 47457166192](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47457166192). The new 32-crossing word is in the main README with its checked SVG. See [the detailed construction](https://github.com/JoseBrox/Knot-moves-formalization/blob/3a78de4206615c16dd3d7e58f66015d37f21314a/docs/BLOWDOWN.md). New Lean kernel verification had not completed at the time of this entry. No extra axiom or native_decide is used in the submitted source, but this is not yet a completed axiom audit; main retains the verified Lean baseline. The closure identification for arbitrary integer m and Kirby semantics remain open. Further bounded relative searches, allowing temporary R1/R2 insertions and R3 moves, did not find B→C; this is not an obstruction proof. Candidate transcriptions were not silently changed. P5, P7, P8 and P9 remain open.

## 2026-12-05 — prompt 4: targeted crossing audit

The missing B49 underpass is corroborated by the continuous inner hairpin and the gap in the long outer return in both published versions. The signed visit order and handedness agree with the recorded code; see [CONTROL.md](../docs/CONTROL.md#prompt-4--b49). No transcription was changed. The prompt counter is four. Independent external review of the complete transcription is still an outstanding obligation.

## 2026-12-05 — prompt 4: completed certificate audits and geometric arguments

Review commit [df4dae6](https://github.com/JoseBrox/Knot-moves-formalization/commit/df4dae68d4bd6bd157a3663cabe613cc94065208) passed both independent Python and kernel/axiom audits on Lean 4.19.0: [disk-twist run 47460811764](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47460811764), job 145485615177; [relative-isotopy run 47460811794](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47460811794), job 145485615122. The six [Spherogram control round trips](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47460811951), job 145485615707, passed. All previously verified Lean inputs are byte-identical to their main-branch versions. The audit's exact-name matcher was repaired after a prior substring collision between `plus_certificate` and `slide_plus_certificates`. Prior failed reductions and timeout runs were rejected; transparent structural recursion, explicit move checkpoints and kernel reduction (`decide +kernel`, not native_decide) repaired the proofs. No new trusted axiom was introduced.

```text
B: {'pass': 17, 'face': 6}; exact planar relative replay to common tangle
C: {'pass': 20, 'face': 1}; exact planar relative replay to common tangle
Both relative witnesses agree; common zero-twist closure: 22 crossings, 24 faces.
Exact rational disk twist: 9 new crossings, 32-crossing planar splice, pair sums +2.
C disk-twist output to D with left box: 7 relative moves checked.
Box slide (plus): 12 relative R3 moves checked.
Box slide (minus): 12 relative R3 moves checked.
```

Axiom report (new declarations, grouping identical reports):

| Declarations | Dependencies |
| --- | --- |
| disk_geometry_checks, base_projection, twist_projection, twist_pair_signs, disk_pattern, splice_projection, box_edges, blow_certificate | none |
| post_blown_relative, post_blown_any_pure | propext |
| slide_plus_certificates, slide_minus_certificates, sweep_matches | none |
| slide_integer | propext, Quot.sound |
| b_planar, c_planar, b_certificate, c_certificate, b_zero_matches, c_zero_matches, common_zero_matches | none |
| middle_to_bottom_relative, middle_to_bottom_any_pure, middle_to_bottom_integer | propext |
| twist_inverse, untwist_inverse, integer_braid_pure | propext |
| plus_one_to_meridian, longitude_fixed, bridge_disk_pattern | none |

P5 now has an explicit relative certificate with the actual boundary order and both zero-twist closures checked, and a theorem for every integer full-twist exponent. P6 has the exact PL projection, the relative blow-down output-to-D move sequence with any pure braid in the original box, and an integer-layer transfer proof across the sweep; the fully composed closed-family statement remains open. P7's blue disk pattern and algebra are also checked. The ordinary mathematical geometric detour proof, explicit solid-torus diffeomorphism for the +1 surgery, framing calculation, and local handle-slide/cancellation argument are in [DETOUR.md](../docs/DETOUR.md) and [SOUNDNESS.md](../docs/SOUNDNESS.md). They use standard topological theorems and the candidate diagram identifications, and are not themselves Lean soundness theorems. No extra axioms stand in for these theorems. All verified code is promoted to main, together with the common diagram's exact code and SVG. The common SVG has caption-only extra width to prevent clipping. Figure 2 still has open P8/P9 obligations; the full-paper phase is not yet started. Prompt count remains four.

## 2026-12-05 — prompt 5: actual geometric filling theorems

[Review commit 85ba912](https://github.com/JoseBrox/Knot-moves-formalization/commit/85ba9123b5bad3477f59c613d164dfad9ef51711) passed [geometric filling audit 47465091579](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47465091579), job 145499784404. The standalone mathlib project pins Lean 4.19.0 and mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. All thirteen audited end declarations have exactly `[propext, Classical.choice, Quot.sound]`: `twist`, `twist_smooth_extension`, `untwist_smooth_extension`, `changeGluing`, `plus_coordinates`, `minus_coordinates`, `plusOneFillingHomeo`, `minusOneFillingHomeo`, `meridionalBidisk`, `radialHomeo`, `meridionalSphere`, `plusOneSphere`, `minusOneSphere`. No new axiom or native_decide. Earlier build failures in quotient-congruence elaboration were fixed by explicit maps and rejected by CI until repaired.

These are actual topological spaces with metric subspace and quotient topologies, and actual continuous equivalences, not word-reduction predicates. The ±1 gluing slopes are given in boundary coordinates; a compact-to-Hausdorff argument identifies the meridional filling with the bidisk boundary, followed by a radial homeomorphism to the Euclidean unit sphere. Both solid-torus twist maps extend to C^∞ maps of the ambient complex coordinate space. A smooth atlas on the quotient and the formal realization of surgery presentations and soundness of moves remain open. See [Geometry/README.md](../Geometry/README.md). Prompt count five; neither Figure 2 nor the full paper is complete.

### Prompt 5 continuation: complement transport and compatible lifts

[Commit c8c3964](https://github.com/JoseBrox/Knot-moves-formalization/commit/c8c3964c128dc2d6cb4cb1a3e9dcd956633011fa) passed [geometric filling audit 47467882781](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47467882781). The prior failed import of an unavailable mathlib module was corrected. The new declarations `changeGluingBetween`, `cutHomeo`, `plusOneWithOthers`, `heightLerp_lt`, `liftAt_injective`, `continuous_liftJoint`, and `liftImageHomeo` use the three permitted axioms; `movedSet_eq_image` uses only propext and Quot.sound. All earlier audited geometric theorems passed again. These results concern actual topological complements and fillings, and actual continuous lifts with compatible crossing-height orders. They do not prove ambient isotopy extension or identify the diagram calculus with these spaces. The count remains five because the follow-up message only resumed an interrupted answer.

### Prompt 5 continuation: independently defined framed-link surgery spaces

[Commit 2f229c9](https://github.com/JoseBrox/Knot-moves-formalization/commit/2f229c90846e8a6a03c4d00ad682144c90545cf5) passed [geometric filling audit 47468666022](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47468666022). The new file [FramedFilling.lean](../Geometry/KnotGeometry/FramedFilling.lean) defines disjoint parametrized tubes in an actual topological space, their exterior and the actual quotient surgery filling. Its four end declarations `boundary_avoids`, `filledPush`, `restoreMap_injective` and `restoredHomeo` all use exactly the three permitted axioms. The latter establishes meridional restoration (the original attaching maps) by a compact-to-Hausdorff homeomorphism, not by defining the filled space to be the original space. The former establishes filling invariance under ambient homeomorphism transporting the parametrized tubes. All earlier geometric results were also audited. Diagram realization, ambient isotopy of the local moves, integer framing changes, and smooth gluing remain separate. No additional human prompt has been counted.

### Prompt 5 continuation: actual smooth ambient cylinder diffeomorphisms

[Commit f53044d](https://github.com/JoseBrox/Knot-moves-formalization/commit/f53044d6f0b041680dd54c2c523b1129c81d1c8c) passed [geometric filling audit 47469274005](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47469274005). The eight new audited declarations `rotationDiffeomorph`, `cylinderTwist`, `cylinderTwist_joint`, `cylinderTwist_start`, `cylinderTwist_fixed_axis`, `cylinderTwist_fixed_outside`, `cylinderTwist_core`, and `cylinderTwist_strand` all use exactly the three permitted axioms. The standard smooth vector-space structure on ℂ × ℝ is used. This is a family of actual smooth ambient diffeomorphisms with explicit inverse, not merely a continuous map on an abstract word. The cutoff and height profile are explicit; the time-one map fixes the core for every integer exponent. Its application to the exact Gauss diagrams, geometric Reidemeister/detour soundness, and smooth surgery filling semantics remain open. No extra prompt counted.

### Prompt 5 continuation: complete uniform closed-word surgery certificate

[Commit 447c376](https://github.com/JoseBrox/Knot-moves-formalization/commit/447c3762c0a652c09adec9cebf69c5adf377f069) passed [uniform closed-family audit 47469040695](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47469040695), job 145512856175, with Lean 4.19.0. Earlier failed candidate audits were rejected; strict-implicit label injectivity, record-update syntax, and literal connector/reversal identities were repaired before acceptance. The independent export controls ran successfully after compilation. The accepted axiom reports are:

| Declarations | Dependencies |
| --- | --- |
| b_key, c_key, blown_key, left_key, sweep_keys, right_block_key, disk_checked | none |
| blown_to_old | propext |
| bc, one_slide, slide_all, old_to_layers, layers_to_printed, absorb_all, blown_to_unknot, block_mixed_zero, bundle_mixed_zero, bridge_mixed_zero, A_to_B, C_to_blown, figure2_closed | propext, Quot.sound |

```text
m=-3 through m=3: eleven exported closed words and signed rotation systems agree (each m)
77 closed-family controls passed (finite diagnostic checks, not the uniform proof).
```

The theorem `KnotMoves.Figure2.Uniform.figure2_closed (m : Int)` composes the explicit closed framed families and the two independently defined local surgery templates. The input is the full A word with evaluated braid slots; the target is the empty component word with framing −1. Every integer is covered by the block induction. See [ASSEMBLY.md](../docs/ASSEMBLY.md) for precise scope and limitations. All verified uniform files are promoted to main. No new source transcription is claimed, and the previously checked six redraws remain unchanged. Actual geometric surgery spaces and ambient maps are now defined in the separate mathlib project, but the soundness theorem connecting the word calculus with these geometric objects is still open, as is the smooth filling comparison and independent source review. The challenge counts remain five, not six. Figure 2's geometric acceptance criterion is not met; the full-paper phase is not started.

## 2026-12-05 — prompt 6: geometric realization and local soundness

The full merged uniform diagrammatic audit passed again on `main` ([run 47469791503](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47469791503)). The next milestone is the independent geometric realization and local-move semantics, not an additional diagram-equivalence axiom. The prompt counter is six. Review-branch work will be promoted only after its kernel and axiom audits pass.

### Prompt 6: ambient slab maps

[Commit 96d1ab7](https://github.com/JoseBrox/Knot-moves-formalization/commit/96d1ab7ccdd7d6c4e6354ec6db116764854e2090) passed [geometric filling audit 47472051885](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47472051885), job 145522699863. All ten new audited declarations in [SlabMoves.lean](../Geometry/KnotGeometry/SlabMoves.lean) use exactly propext, Classical.choice and Quot.sound: warp_inverse, vertical, vertical_graph, vertical_fixed, horizontal, horizontal_joint, horizontal_fixed, graphMotion_graph, graphMotion_fixed and graphMotion_filling. They construct actual ambient homeomorphisms and smooth horizontal diffeomorphisms, with explicit inverses and fixed exterior properties; the framed-tube filling invariance under the composed map is proved. The input hypotheses (continuous graph heights in an isolated slab and a specified smooth planar motion) are not yet derived for the finite Gauss-word move certificates. The vertical warp is not claimed to be smooth. The count remains six.

### Prompt 6: actual PL link realization and signed crossing theorem

[Commit f735443](https://github.com/JoseBrox/Knot-moves-formalization/commit/f735443052f3fcdb718b862beb40e51297c00ee7) passed [geometric filling audit 47472083381](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47472083381), job 145522806650. All sixteen new audited declarations passed the allowed-axiom whitelist. The generic `check_good` uses propext and Quot.sound; all the other new audited declarations use propext, Classical.choice and Quot.sound. In particular `linkHomeo`, `signed_crossings`, `crossing_straight` and `crossing_height_sign` establish actual real-parameter embedding and crossing properties, and `panelA_realized`, `panelB_realized`, `panelC_realized`, `panelD_realized`, `twistedC_realized`, and `commonBC_realized` use the exact finite coordinates and exact Lean equalities to the original source words. The source coordinate generator ran successfully in [run 47470700253](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47470700253), and the independent deterministic regeneration of the six coordinate lists passed [run 47471423450](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47471423450). See [REALIZATION.md](../docs/REALIZATION.md). The earlier candidate audits failed on import, arithmetic and coercion errors and were repaired before acceptance. The finite coordinate checks use ordinary kernel decision reduction, not a native decision procedure. The signed crossing and spatial embedding claims are proved for every real parameter, not finite sampling. No source transcription changed, no new fixed Gauss code was introduced, and no new axiom was used. The existing six control redraws remain valid for these words. The framing-to-tube and marked local/all-integer realization theorems remain open. The count remains six.

### Prompt 6: canonical geometric R1/R2/R3 models

[Commit f18e9bc](https://github.com/JoseBrox/Knot-moves-formalization/commit/f18e9bc7cea0d42917c954a5e4da600b856b5370) passed [geometric filling audit 47473529832](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47473529832), job 145527519664. [ReidemeisterModels.lean](../Geometry/KnotGeometry/ReidemeisterModels.lean) adds explicit smooth ambient maps of real three-space for canonical R1, R2 and R3 local models, their exact projected double-point sets and fixed-end conditions. The sixteen audited end declarations (`r1Move`, `r1_moves`, `r1_fixed`, `r1_before_double`, `r1_after_projection_injective`, `highMove`, `r2_moves`, `r2_before_crossings`, `r2_after_no_crossings`, `r3_moves`, `r3_top_before_middle`, `r3_top_before_bottom`, `r3_top_after_middle`, `r3_top_after_bottom`, `r3_middle_bottom`, `r2_r3_endpoints`) have exactly propext, Classical.choice and Quot.sound. The previous R1 proof failure was fixed and a subsequent successful Lean compilation exposed a separate multiline formatting problem in the axiom-report parser; the repaired parser passed the complete whitelist audit. The merged polygon/slab geometry audit on main also passed ([run 47472968351](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47472968351)). These models are not yet a proof of the face-checker's soundness: the needed local coordinate identifications, sign/orientation variants and localization away from the external link are open, as are framed tube construction and surgery equivalence. Prompt count six.

### Prompt 6: source-specific rectangle crossing-disk controls (not a kernel theorem)

[REALIZED_DISKS.md](../docs/REALIZED_DISKS.md) records explicit graph disks on the actual checked polygon coordinates at m=0. An exact independent rational computation checked every subdivided boundary edge and the entire list of segment roots: A has 10 boundary grid pieces and two intersections (one with each black component, opposite signs); C has 14 boundary grid pieces and three intersections (sign sum +1 in the upward graph convention). The reproducible Python fraction checker is [check_realized_disks.py](../code/check_realized_disks.py). This is a computational control and paper-level graph-disk argument; not a new Lean proof of disk transversality, marked bicollars, or the two surgery replacements. The mathematical method gives a concrete finite source-specific target for P8. Count six.

The Python fraction control step passed in [run 47474418505](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47474418505). The combined polygon/slab/Reidemeister audit on the preceding main commit passed in [run 47473861060](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47473861060).

### Prompt 6: actual negative-framed standard unknot tube filling

[Commit aff5784](https://github.com/JoseBrox/Knot-moves-formalization/commit/aff5784f3f49ee5c2aab3033c34451aa8b3681ec) passed [geometric filling audit 47474497887](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47474497887), job 145530632404. [FramedUnknot.lean](../Geometry/KnotGeometry/FramedUnknot.lean) proves six audited end declarations (`changeGluingBoth`, `minusTube`, `minusTube_coordinates`, `exteriorHomeo`, `minusTubeFilling`, `minusUnknotSphere`), each with exactly propext, Classical.choice and Quot.sound. The initial candidate was rejected on reflection-inverse and dependent boundary-map elaboration; the corrected candidate passed without proof placeholders. The new single-component tube in the bidisk boundary has explicit normal coordinates (w, conj(w) z), one negative disk rotation relative to product framing. Its image under the radial homeomorphism is an actual parametrized tube in the unit sphere. The theorem `minusUnknotSphere` concerns the independently defined `FramedTubes.Filled` quotient of that tube. Two-sided compatible reparametrizations are explicitly descended through the quotient, giving a homeomorphism to the earlier meridional filling and hence S³. This is not yet a general degree/linking-number theorem, the geometric interpretation of the Figure 2 closed word, or a smooth quotient diffeomorphism. The source disk controls and canonical local Reidemeister models are still not the complete soundness theorem. Neither Figure 2 nor the full paper is complete. Prompt count six.

### Prompt 6 continuation: actual local PL disk paths and full-turn homotopy

[Commit 8d1e71e](https://github.com/JoseBrox/Knot-moves-formalization/commit/8d1e71e0bbcb05ed48b49d1ba1266c7d83b7c417) passed [disk-geometry audit 47475335916](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47475335916), job 145533318542. All twenty new audited declarations have exactly propext, Classical.choice and Quot.sound. In DiskTwistRealization.lean: coeff_nonzero, diskMultiplier, diskMultiplier_fixed, arcs_transport, base_vertices, twist_vertices, left_segment, right_segment, base_middle_segment, twist_middle_segments, baseSystem_injective, twistSystem_injective, baseEmbedding, twistEmbedding. In DiskTwistTurn.lean: homFactor_nonzero, turnHomotopy, turnHomotopy_joint, turnHomotopy_fixed, turnHomotopy_start, turnHomotopy_end. Earlier continuity, coordinate simplification, and trigonometric-bound failures were repaired before acceptance. The actual original PL local strands are embedded and carried to the twisted strands by the explicit plane multiplier; a nonvanishing-factor homotopy identifies its one-full-turn rotation. The radial boundary, actual red graph-disk/solid-torus collar identification, projection-algorithm real-parameter soundness, and framing/tube transport are not proved here. The newer main-branch graph-disk controls and framed-unknot results are preserved. No new fixed Gauss code was introduced. Both cumulative counts remain six; the technical resumption is excluded. Figure 2 and the full paper are not complete.

## 2026-12-05 — prompt 7: source-specific geometric disk and surgery soundness

Priority is the actual graph disks of the previously verified polygon realizations, extension of the local full-turn model to a genuine solid-torus map and framing transport, and local bridge cancellation/smooth gluing. The seventh mathematical task advances both prompt counts to seven. Unchecked work is isolated on review branches.

### Prompt 7: actual A/C graph disks and solid-torus extension

[Commit 4466bd9](https://github.com/JoseBrox/Knot-moves-formalization/commit/4466bd9de4723f447cbc4cfa9c7440c4944357b0) passed [graph disk audit 47477566644](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47477566644), job 145540562603. Thirteen audited declarations (`graphHomeo`, `graph_range`, `flatten`, `flatten_graph`, `height_affine`, `Piece.sound`, `edge_sound`, both panel disk checks, both panel intersection theorems, and both perimeter equalities) use exactly propext, Classical.choice and Quot.sound. The rational subdivisions are checked, not trusted. For every real parameter on every other-component edge, the graph intersection is equivalent to membership of its explicit root list. For every real point of the graph perimeter the converse membership in the designated actual polygon component is also proved. The earlier continuity, induction, and projection elaboration failures were repaired. The graph disks and their flattening are actual topological objects.

[Commit 10f6995](https://github.com/JoseBrox/Knot-moves-formalization/commit/10f699594700874578c114d7f74d81a05f3c96ba) passed [solid torus audit 47477472099](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47477472099), job 145540252425. The thirteen end declarations `radial_inverse`, `radialTorus`, `extend`, `extend_core`, `extend_boundary`, `meridianParam_coord`, `circleFactor_value`, `continuous_circleFactor`, `circleFactor_nonzero`, `circleFactor_start`, `circleFactor_end`, `torusTurn`, `torusTurn_end` use exactly the permitted three axioms. The initial dependency-clone failure was retried and the radial inverse and continuity elaboration failures were repaired. The actual unit-disk map preserves the radial boundary, agrees with the similarity on its admissible inner disk, and the normalized meridian family ends at the actual standard surgery twist. No theorem identifying the source-specific red collar or transported numerical framings has yet been obtained. The two accepted modules are promoted together; the unverified framing and bridge work remains separate. Prompt count seven.

### Prompt 7: integer framing coordinates and actual standard Hopf-pair filling

[Commit 1f82a8f](https://github.com/JoseBrox/Knot-moves-formalization/commit/1f82a8f35f6dbc62a730ae1e5ec68722aa0b0dd6) passed [framing audit 47478314785](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47478314785). Its ten audited declarations are `rotation_add`, `rotation_minus_one`, `reframe`, `reframe_removed`, `reframe_core`, `reframe_attach`, `polynomialFactor_value`, `collarMap_smooth`, `collar_inverse`, and `rotation_slope`. The chosen reference tube is reparametrized by an actual integer normal rotation, and the core, removed set, and exact attaching-map change are proved. The pointwise slope-loop identity and smooth coordinate extensions are geometric results, not just integer label arithmetic. The failed candidate set-equality and redundant-tactic errors were repaired. All declarations use only the permitted axioms. Absolute preferred-longitude/framing-change soundness remains open.

[Commit 047c1e5](https://github.com/JoseBrox/Knot-moves-formalization/commit/047c1e54fdaaea51527afc1e8ec364ad2b054cec) passed [Hopf cancellation audit 47478279833](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47478279833). The seven audited declarations are `hopf`, `hopf_removed`, `hopfExteriorHomeo`, `hopf_seams`, `hopf_cancel`, `hopfSphere`, `roundHopfSphere`. The explicit product-framed tubes are disjoint, and the exterior phase exchange is an actual involution carrying the full attaching maps to the originals. The filling restores the actual sphere. Earlier namespace, compactness and product-coordinate elaboration errors were corrected. The axiom report passed the whitelist. This is standard Hopf-pair cancellation at the filling level, not a proof of the actual band sum and relative cancellation in panel A. No extra prompt, new axiom, or new diagram transcription. Figure 2 remains open.

[Commit b877bb3](https://github.com/JoseBrox/Knot-moves-formalization/commit/b877bb3c8f56565d84ec8d47962d67bca93978c2) passed [relative Hopf audit 47478793159](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47478793159), including the new `hopfWithOthers` theorem. The actual complement and all further attaching maps are transported by the restricted exterior involution; no other component is silently dropped. The theorem uses only propext, Classical.choice and Quot.sound. Source-specific band-slide and framing identification remain open.

### Prompt 7: marked disk collar work

The [earlier audit](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47478871712) compiled all eight interval-check and real-parameter intersection declarations with exactly the permitted axioms, but the file failed on the separate bicollar homeomorphism proof. The corrected candidate [commit 69ff268](https://github.com/JoseBrox/Knot-moves-formalization/commit/69ff26864cf1f026bb3f54b868674d94db8d18bf) remains on the review branch: [audit 47479141238](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47479141238) had not passed at the time of this update. No unchecked module is promoted. The exact m=0 intervals for the complete two blue and three red passages at half-width 1/10 are recorded in [REALIZED_DISKS.md](../docs/REALIZED_DISKS.md). This is progress toward a comparison with the local geometric models, not the comparison itself. The merged graph-disk and solid-torus audit on main also passed ([run 47478029571](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47478029571)). Count seven; Figure 2 open.

## Prompt 8: recover and integrate the verified marked bicollars

The formerly pending [audit 47479141238](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47479141238), job 145545643657, on commit 69ff26864cf1f026bb3f54b868674d94db8d18bf succeeded. All ten audited declarations (bicollar, bicollar_zero, piece_slab, slab_intersections, panelA_slab_check, panelC_slab_check, marksA_check, marksC_check, panelA_collar, panelC_collar) depend on exactly propext, Classical.choice and Quot.sound. The log was inspected. The module is integrated into the main geometry build and whitelist. The product bicollar is an actual homeomorphism with zero section equal to the graph, and its intersection theorems identify every real parameter of every other edge in the slab. The precise trimmed passages are established for m=0, but not their boundary-relative equivalence to the prescribed replacements or tube framing. Both counts eight; Figure 2 and the paper remain open.

### Prompt 8: local framing and smooth gluing

[FramingWinding.lean](../Geometry/KnotGeometry/FramingWinding.lean) proves local relative winding of the actual difference vectors of disjoint planar strands: one common signed full turn changes every lifted phase increment by its turn number, independently of lift choice. The finite signed double sum changes by n times the product of the two algebraic passage counts. For a push-off with the same signed passages, a negative turn contributes minus the square of that count. This is a geometric local framing calculation, conditional on continuous angle lifts; the global linking-number and preferred-longitude comparison remains open. [Audit 47507548850](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47507548850) passed all ten declarations.

[SmoothCollarGluing.lean](../Geometry/KnotGeometry/SmoothCollarGluing.lean) proves that the actual topological quotient of two half-collars joined along their zero sections is homeomorphic to the ordinary signed collar, with inverse continuity by closed pasting. It constructs its singleton charted-space and smooth-manifold instances for a vector-space base and a mathlib diffeomorphism induced by smooth product-form half-collar maps. A separate chartwise criterion turns a homeomorphism of given charted spaces into an actual diffeomorphism when explicit coordinate maps and their inverses agree locally with smooth extensions. The global atlas of a filled link exterior and the application to each actual surgery map remain open. [Audit 47507594027](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47507594027) passed all ten declarations.

The exact successful candidate commits are [`b0bdfd5`](https://github.com/JoseBrox/Knot-moves-formalization/commit/b0bdfd58431db251c535ba63695f0a70126efd1c) and [`36c8e1b`](https://github.com/JoseBrox/Knot-moves-formalization/commit/36c8e1b837cd19be629f1d4fc162b042f7ec976d). Both logs were inspected; all twenty end declarations have exactly propext, Classical.choice and Quot.sound. Failed intermediate elaboration attempts were corrected before promotion. The aggregate geometry workflow builds and audits both modules. This is still prompt eight, and neither Figure 2 nor the paper is complete.

### Prompt 8: integration audit and source-specific candidates

The aggregate [geometry audit 47507935604](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47507935604) passed on [51e6fff](https://github.com/JoseBrox/Knot-moves-formalization/commit/51e6fff9c3ffc2f93f63d67b808ba549b3318af5), including the marked bicollar, local winding and smooth seam declarations. The following developments remain on review branches, rather than being promoted on the strength of a partially passing or uncompleted audit:

- [SourcePassages.lean](https://github.com/JoseBrox/Knot-moves-formalization/blob/9d23b94d402973a82aeb46869969ee01ee16ca40/Geometry/KnotGeometry/SourcePassages.lean): all ten exact flattened-path and full-interval statements, the red crossing-pair and intermediate-vertex statements, and the blue crossing-pair statement passed in [47508251400](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47508251400). The remaining blue intermediate-vertex statement incorrectly included crossing 52 at vertex 68; only vertices 69 and 70 intervene between 52 and −53. Corrected in the linked candidate; [fresh audit 47508753178](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47508753178) was still running when recorded.
- [CollarStraightening.lean](https://github.com/JoseBrox/Knot-moves-formalization/blob/5316ee016c1ed074c4d8fefd15030cf472b1320d/Geometry/KnotGeometry/CollarStraightening.lean): candidate explicit height-preserving transverse warps taking the five actual flattened passages to vertical product strands, preserving the zero section and fixing the lateral rectangle boundary. The first audit was blocked by the source dependency above. The corrected dependency is included in the [new audit 47508756832](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47508756832); no straightening theorem is claimed verified yet. The maps move the top/bottom endpoints, so comparison with complementary arcs still has to be proved.
- [ProductFraming.lean](https://github.com/JoseBrox/Knot-moves-formalization/blob/ca26d5a8e7d44e6b0de09f5cee6fd338720b1a6b/Geometry/KnotGeometry/ProductFraming.lean): candidate constant-strand angle lifts and the local negative-turn winding −1 for the red product configuration and its small parallel translate. [Audit 47508524435](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47508524435) was still running. Even if accepted, the translate must be connected to an actual preferred-longitude push-off, and the oriented exterior twist must be matched to the chosen sign; this is not yet a global framing theorem.

No new source transcription or prompt count. No assertion of completion. The next steps are the source/collar audits, complementary-arc and tube transport for the actual A/C replacements, global linking and preferred-longitude transport, smooth exterior and filling atlases, and the uniform box/local-move soundness and review obligations (P3/P8/P9).

## Prompt 9: relative collar, global framing and smooth surgery semantics

The ninth substantive task advances both counts to nine. The first actions are to recover the pending source and straightening audits and repair the product-framing candidate: [audit 47508524435](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47508524435) failed because the unqualified name `phase` resolved to the ambient-rotation phase instead of the normalized displacement. The corrected [candidate 61cc82f](https://github.com/JoseBrox/Knot-moves-formalization/commit/61cc82f69d60c412cabfe192a60f1a8f76010b36) uses the explicit namespace. No failed module is accepted. Prioritize a genuine global linking-character construction on the actual filling quotient (with explicit meridian-normalization and boundary phase hypotheses), not just an arithmetic re-labeling of the framing. Complete source identification and audit smooth collars separately. The paper remains gated on Figure 2 acceptance.

### Prompt 9: source-passage audit completed

[SourcePassages.lean](../Geometry/KnotGeometry/SourcePassages.lean) passed its full [14-declaration audit 47508753178](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47508753178) on 9d23b94. The actual five trimmed source paths have explicit affine formulas in graph-flattened height, valid at every real height in the slab, with complete parameter characterizations and exact ordered crossing-pair identities. The red pairs agree with the original blow-down checker. The second blue passage’s intervening vertices are 69 and 70 (68 is crossing 52); no polygon or Gauss data changed. The actual replacement, global preferred longitude and smooth surgery comparison still remain open. All ten affine/interval declarations depend on exactly propext, Classical.choice and Quot.sound; the four crossing and intervening-vertex comparisons use only propext. The job log (145638938866) was inspected. The exact accepted blob is integrated into the aggregate geometry audit. The separate straightening audit 47508756832 compiled the corrected source dependency, but failed on positivity proofs and rational absolute-value simplification in the warp construction. The revised straightening candidate is [a18bcd5](https://github.com/JoseBrox/Knot-moves-formalization/commit/a18bcd51d3ca57d72c341dcb794b6f8a3c601491); no straightening theorem is promoted yet. Count nine.

### Prompt 9: verified collar straightening and local product framing

[CollarStraightening.lean](../Geometry/KnotGeometry/CollarStraightening.lean) constructs actual height-preserving homeomorphisms of three-space by explicit transverse warps, fixes the zero section and lateral rectangle exterior, and carries the five certified flattened source passages to vertical product strands over their exact punctures. All sixteen declarations passed [47509574592](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47509574592). This is an actual source-region straightening at m=0. The top and bottom endpoints are transported, not fixed, so matching complementary arcs, the standard replacements and framed tubes is still required.

[ProductFraming.lean](../Geometry/KnotGeometry/ProductFraming.lean) constructs constant angle lifts for every pair of distinct product strands, proves both face endpoints are fixed by any integral common turn, and computes the exact local winding −1 for the red product configuration and an explicit disjoint small parallel translate. All eleven declarations passed [47509091409](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47509091409). The translate and sign must still be related to the actual transported preferred-longitude framing; no global framing theorem follows from this alone.

The exact accepted commits are [`a18bcd5`](https://github.com/JoseBrox/Knot-moves-formalization/commit/a18bcd51d3ca57d72c341dcb794b6f8a3c601491) and [`61cc82f`](https://github.com/JoseBrox/Knot-moves-formalization/commit/61cc82f69d60c412cabfe192a60f1a8f76010b36). Both job logs (145641549835, 145639975141) were inspected; all 27 declarations use exactly propext, Classical.choice and Quot.sound. The previous collar error was repaired by explicit real absolute-value and positivity proofs; the product framing error was repaired by disambiguating the phase. The modules are integrated with the aggregate build and whitelist. Count nine.

### Prompt 9: verified global linking-character transport under explicit initial boundary hypotheses

[GlobalFraming.lean](../Geometry/KnotGeometry/GlobalFraming.lean) proves global transport of a continuous circle-valued character on the actual cut solid-torus complement through +1 filling. Given a black character with meridian/longitude exponents (1,f), red-boundary exponents (0,k), and the red angle with exponents (0,k) on the black tube, multiplication by the inverse kth power of the red angle cancels the filling meridian exponent. The real phase correction extends over the attached solid torus, and the corrected character descends through the actual quotient and is transported by the filling homeomorphism. Its black exponents are (1,f−k²), and its zero-degree longitude shifts by +k² meridians. The [13-declaration audit 47511238730](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47511238730) passed. This is a geometric conditional theorem, not yet an unconditional preferred-longitude transport theorem for the Figure 2 link: the initial normalized characters, reciprocal exponents and boundary parametrizations must be constructed for that link, and their intrinsic linking-number interpretation proved.

Exact accepted commit [698580c](https://github.com/JoseBrox/Knot-moves-formalization/commit/698580cc23dffb6df869c91290633be56f85c0cd), job 145646744338. All thirteen declarations use exactly propext, Classical.choice and Quot.sound, and the complete log was inspected. Earlier failed candidates were repaired by qualifying the circle phase and slope, resolving elaboration, and explicitly proving the commutative-group power cancellation and shuffle. The preceding aggregate main geometry audit [47510515523](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47510515523) also passed. No source-specific initial-character hypothesis is silently assumed, and no completion claim is made. Count nine.

### Prompt 9: exact relative collar decomposition verified

[StraightenedRegions.lean](../Geometry/KnotGeometry/StraightenedRegions.lean) proves that the image of the entire other-component link inside each actual A/C crossing collar is exactly its certified union of vertical strands. The full transported link is the union of the marked strands and a retained remainder, whose intersection with the marked strands is exactly the marked face endpoints. No point of the complement is discarded. All eleven declarations passed [audit 47511630415](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47511630415) on [d227b12](https://github.com/JoseBrox/Knot-moves-formalization/commit/d227b126a1ec9dc6cce65acf6a0eae85044b3f9d). This verifies the actual relative source decomposition at m=0, not yet the matching to the checker replacement or a framed surgery equivalence.

Job 145647995967 was inspected. Every one of the eleven named declarations depends only on propext, Classical.choice and Quot.sound. Together with the source-passage (14), collar-straightening (16), product-framing (11) and global-character transport (13) audits, this gives 65 newly audited declarations accepted during prompt 9. They are integrated into the main module and aggregate whitelist. The preceding full geometry audit 47510515523 passed; later combined audits must be checked separately.

### Remaining review work

The remaining review candidates are [GraphMeridian.lean](https://github.com/JoseBrox/Knot-moves-formalization/blob/c176ca973a8653a228b748b107449818bc99b245/Geometry/KnotGeometry/GraphMeridian.lean) and [TorusSeamAtlas.lean](https://github.com/JoseBrox/Knot-moves-formalization/blob/0a0a63c3b799c6c8caf0b856e7afab73daa7ea34/Geometry/KnotGeometry/TorusSeamAtlas.lean). The former constructs a localized circle-valued map on the complement of the actual red graph boundary and a proposed exact degree −1 along the whole black component, in its explicitly chosen negative-height convention. Its previous audit [47511177555](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47511177555) checked the continuous map and each passage, but failed at six off-passage phase identities due to rational-expression normalization. The corrected candidate matches the progress hypotheses before simplifying the circle phases. The latter constructs an angular torus diffeomorphism and an atlas on the actual signed quotient collar via standard circle charts. Its previous audit [47511581233](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47511581233) failed on sphere-dimension inference, smooth-multiplication typeclasses and product chart models. The corrected candidate specifies the dimension and product model and uses ambient complex multiplication. Neither revised candidate is promoted without a completed successful audit; neither establishes the missing global surgery-manifold atlas or source preferred-longitude normalization.

The next source-specific steps are to compare the red collar to the standard red exterior in oriented meridional coordinates and match the actual twist and retained exterior arcs to the checker replacement; identify the blue band-sum/cancellation and its surviving arcs; establish reciprocal normalized linking characters on the actual black/red boundary tori. For the circular red model one concrete route is to flatten and round the rectangle, then use tubular coordinates ((2+Re u)w, Im u), with normal coordinate u=(|z|−2)+is, to compare its meridional phase with the localized graph phase and fix the orientation sign. The actual compactified exterior and smooth atlas comparison remain to be proved. After the specific geometric identifications, prove uniform geometric box/local-move soundness and audit the assembled theorem against the independently checked original source. Prompt count remains nine; Figure 2 open, paper phase not started.
