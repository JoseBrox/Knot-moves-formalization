# Active handoff — Figure 2, prompt 21

Read this alongside [WORKFLOW.md](../WORKFLOW.md), the first 45 lines of [PLAN.md](PLAN.md) and the scorecard in [README.md](../README.md). Historical detail: [STATUS.md](../results/STATUS.md), [PROMPTS.md](../results/PROMPTS.md), [Geometry README](../Geometry/README.md). Do not load those large append-only documents wholesale into a model context. Verify current main and review head SHAs before use.

**Status:** Figure 2 not complete. Human task prompts: 21 (whole-paper cumulative 21). Technical interruption resumptions are not counted. No source transcription changed. Acceptance: every integer m, faithful independently reviewed source diagrams, actual geometric move soundness, framing transport, independently defined compatible smooth surgery manifolds, audited final theorem; no placeholders, extra axioms, native decision procedures or assumptions equivalent to the target.

## Accepted since prompt 20

Last completed aggregate main geometric run: [47691861031](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47691861031) (success, first prompt-21 integration). Prompt 21 integrated 61 named declarations with exact review evidence, permitted axioms only. Aggregate checks of the new main are separate; [47694040726](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47694040726) was in progress at checkpoint.

| Module | Named | Exact verified revision | Audit |
|---|---:|---|---|
| BlueDetourArc | 15 | `0b06bbd81ae580936d1b2e18a891b2e4453c3612` | [47666387391](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47666387391) |
| StagedTubeSystem | 16 | `6077f820caf1608e4781cd8afebd1473d9a37718` | [47666392037](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47666392037) |
| FilledTubeCollar | 11 | `fe52e1c1bb70fbd5e70e265496827f416323fb2c` | [47691911859](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47691911859) |
| AmbientDetour | 11 | `c7a8fe96e875d86cd504feeab233635b9280a039` | [47692608214](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47692608214) |
| BlueEnlargedUpper | 8 | `a208d0d2dbf5c69a402989be4c3d271cd3fc49de` | [47691907979](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47691907979) |

## Outstanding review branches

- `review/p21-blue-band-chart` at `dd4676e0c40e811a4ed33079ee65ef8c36faec58`: actual three-dimensional exterior band chart (positive band parameter), exact lower source line and open embedding in upper filling. Initial run [47692558326](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47692558326) failed on product extensionality, continuous-map types and ambiguous source namespace; corrected candidate, recheck [47693718315](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47693718315).
- `review/p21-blue-filled-collar` at `174d71d6d1748c1eb5223f9da12efdc4e3a6e956`: specialize the actual enlarged filled collar; entire original meridian disk in its open interior, full closed retained-tube avoidance, annular coordinate and radial formula. initial [47692965329](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47692965329) had one remaining product equality; corrected [47694257418](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47694257418), pending when recorded.
- `review/p21-blue-staged-transport` at `401f956d2fb4edf77d9e959ed966f9bd9f130722`: relabel the actual preferred A tube system, actual first-upper filling and retained tube equality, surgery transport under ambient homeomorphism. [47693661044](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47693661044), pending when recorded.

- `review/p21-blue-seam-affine` at `af45d8ace5e5350f159ad34a2b104faa6ad10c3b`: explicit globally invertible affine cross-section interpolation, exact physical upper normal-sector and lower attaching coordinates. [47694436222](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47694436222), pending. The new radialized band must be proved admissible; see the latest status entry and exact symbolic check.

## Next dependency order

1. Recover exact review logs, correct errors, promote only passing exact blobs with unchanged dependencies. The *entire* detour disk still needs a compatible three-dimensional chart at its attaching seam. Existing exterior chart and filled collar cannot simply be glued by agreement of their central surfaces: check normal coordinates and an actual open neighborhood. Extend outside the free boundary, match the lower core and its complement, apply the supported ambient motion, push actual framed tubes, identify the resulting pair with the verified embedded core–meridian cancellation model and all remaining components with B.
2. Actual C-to-D: central checker fibres and exterior tracked by `RedCheckerChartIsotopy`; compare the actual red replacement with the independently realized checker-spliced polygon, then the seven marked moves to D, retaining all framing and box markings.
3. Uniform P8: match verified supported smooth R2 model to actual marked moves; construct source charts for R1/R2/R3 and rerouting, glue fixed-collar all-integer braid into every panel, prove preferred framing transport, build independent compatible global smooth surgery atlases and verify smoothness both ways. P9 must succeed before freezing Figure 2 score or beginning whole-paper phase.

Backend limit at this checkpoint: no local Lean/lake/elan; container cannot resolve github.com. GitHub CI supplies kernel evidence. Symbolic local checks of the exterior band chart inverse and upper seam affine longitude are algebra checks only. The four append-only docs total about 656k characters; repeated full retrieval, large proof source and CI logs are likely context-pressure contributors, but the prior technical failures cannot be diagnosed from this session. Keep emitted tool output bounded; operate on full text only in backend where needed.
