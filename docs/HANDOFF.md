# Active handoff — Figure 2, prompt 22

Read this alongside [WORKFLOW.md](../WORKFLOW.md), the first 45 lines of [PLAN.md](PLAN.md) and the scorecard in [README.md](../README.md). Historical detail: [STATUS.md](../results/STATUS.md), [PROMPTS.md](../results/PROMPTS.md), [Geometry README](../Geometry/README.md). Do not load those large append-only documents wholesale into a model context. Verify current main and review head SHAs before use.

**Status:** Figure 2 not complete. Human task prompts: 22 (whole-paper cumulative 22). Technical interruption resumptions are not counted. No source transcription changed. Acceptance: every integer m, faithful independently reviewed source diagrams, actual geometric move soundness, framing transport, independently defined compatible smooth surgery manifolds, audited final theorem; no placeholders, extra axioms, native decision procedures or assumptions equivalent to the target.

## Accepted since prompt 20

Last completed aggregate main geometric run recovered: [47694040726](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47694040726) (success, later prompt-21 integration). Prompt 21 integrated 61 named declarations with exact review evidence, permitted axioms only. Prompt-22 aggregate runs: [47695433457](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47695433457) and [47697171344](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47697171344); verify their completion separately.

| Module | Named | Exact verified revision | Audit |
|---|---:|---|---|
| BlueDetourArc | 15 | `0b06bbd81ae580936d1b2e18a891b2e4453c3612` | [47666387391](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47666387391) |
| StagedTubeSystem | 16 | `6077f820caf1608e4781cd8afebd1473d9a37718` | [47666392037](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47666392037) |
| FilledTubeCollar | 11 | `fe52e1c1bb70fbd5e70e265496827f416323fb2c` | [47691911859](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47691911859) |
| AmbientDetour | 11 | `c7a8fe96e875d86cd504feeab233635b9280a039` | [47692608214](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47692608214) |
| BlueEnlargedUpper | 8 | `a208d0d2dbf5c69a402989be4c3d271cd3fc49de` | [47691907979](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47691907979) |

## Prompt 22 recovered audits

- BlueStagedTransport: 11 declarations, exact `401f956d2fb4edf77d9e959ed966f9bd9f130722`, [audit 47693661044](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47693661044).
- BlueFilledCollar: 19 declarations, exact `174d71d6d1748c1eb5223f9da12efdc4e3a6e956`, [audit 47694257418](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47694257418).

- BlueBandChart: 14 declarations, exact `426b27a2fa4cd699b6e9cc3fde11de8ed9295b86`, [audit 47695202024](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47695202024).

Prompt 22 accepted total: 44 named declarations.

## Outstanding review branches

| Module | Review branch | Exact revision | Audit (checkpoint observation) | Scope |
|---|---|---|---|---|
| BlueSeamAffine | `review/p21-blue-seam-affine` | `43c78891ef9fba7c55c8cbd530adcf84409d217f` | [47697016475](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47697016475) (in_progress) | 12 named; corrected denominator and fully typed lower-coordinate equality |
| BlueRadialBand | `review/p22-blue-radial-band` | `558d075188d29ce07a665de0e39317299b2b2c67` | [47697210550](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47697210550) (in_progress) | 12 named; radialized actual band, endpoints, height and footprint, zero-radius intersections |
| BlueRadialAdmissible | `review/p22-blue-radial-admissible` | `4e6982c1bb1c37056b3f2a950d84eb814ebcc2e4` | [47696702897](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47696702897) (completed/failure) | 13 named; common-radius and actual upper/doubled-upper avoidance; older dependency snapshot, refresh from passing radial-band revision |
| CompactDetourMotion | `review/p22-compact-detour-motion` | `73662c029ece996a2b866a0bbcf919b9c9ccbae9` | [47697627160](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47697627160) (in_progress) | 11 named; arbitrary-neighborhood compact support, endpoint; corrected last endpoint beta-reduction from run 47696763395 |
| DetourProtectedRays | `review/p22-detour-protected-rays` | `af4430941f420d536e3612eeb87e486e9178add4` | [47697640689](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47697640689) (in_progress) | 4 named; pointwise fixed lower continuation and outward corner rays, corrected compact-motion dependency |
| BlueRadialCollarChart | `review/p22-radial-collar-chart` | `62d54da4c6b7ab17b0cab39d60ec50b01c0e35fc` | [47696964571](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47696964571) (in_progress) | 15 named; scaled disk chart and transverse semicircle; actual open collar embedding |
| BlueRadialExteriorChart | `review/p22-radial-exterior-chart` | `027c0efacf47ab301a3f3076f20f02de674a60eb` | [47697393847](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47697393847) (in_progress) | 8 named; actual exterior chart and annular overlap; includes corrected seam/radial-band snapshots |

These are exact review snapshots, not accepted declarations. Check actual run results and dependency SHA compatibility before promoting. Do not retry the superseded dependency snapshot as if current.

## Next dependency order

1. Recover exact review logs in dependency order: seam → radial band → admissible → exterior; separately compact motion → protected rays and collar chart. Correct and refresh exact dependency blobs, promote passing exact revisions only. Two-stage alternative to a global seam chart: first move the actual lower attaching arc along the admissible radialized exterior rectangle q∈[3ρ/2,Q] to the radius-3/4 meridian arc of the enlarged collar, then across the radius-3/4 disk in the collar chart. Prove the exact overlap and preserved outgoing legs. The protected-ray lemma handles lower continuation and the outward diagonal corner rays; collar avoidance handles the original retained tubes and the outer part of the legs. Compose actual ambient maps, push the full parametrized framed tubes using BlueStagedTransport, identify the resulting framed pair with the verified embedded core–meridian cancellation model and all remaining components with B. Neither the central-surface agreement alone nor an abstract surgery identity suffices.
2. Actual C-to-D: central checker fibres and exterior tracked by `RedCheckerChartIsotopy`; compare the actual red replacement with the independently realized checker-spliced polygon, then the seven marked moves to D, retaining all framing and box markings.
3. Uniform P8: match verified supported smooth R2 model to actual marked moves; construct source charts for R1/R2/R3 and rerouting, glue fixed-collar all-integer braid into every panel, prove preferred framing transport, build independent compatible global smooth surgery atlases and verify smoothness both ways. P9 must succeed before freezing Figure 2 score or beginning whole-paper phase.

Backend limit at this checkpoint: no local Lean/lake/elan; container cannot resolve github.com. GitHub CI supplies kernel evidence. Symbolic local checks of the affine interpolation, radialized central band identities and squared normal-sector radius (SymPy 1.14.0, code/check_blue_seam_affine.py) are algebra checks only. The four append-only docs total about 656k characters; repeated full retrieval, large proof source and CI logs are likely context-pressure contributors, but the prior technical failures cannot be diagnosed from this session. Keep emitted tool output bounded; operate on full text only in backend where needed.
