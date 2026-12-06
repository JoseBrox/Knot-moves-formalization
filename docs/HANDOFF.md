# Active handoff — Figure 2, prompt 23

Read this alongside [WORKFLOW.md](../WORKFLOW.md), the first 45 lines of [PLAN.md](PLAN.md) and the scorecard in [README.md](../README.md). Historical detail: [STATUS.md](../results/STATUS.md), [PROMPTS.md](../results/PROMPTS.md), [Geometry README](../Geometry/README.md). Do not load those large append-only documents wholesale into a model context. Verify current main and review head SHAs before use.

**Status:** Figure 2 not complete. Human task prompts: 23 (whole-paper cumulative 23). Technical interruption resumptions are not counted. No source transcription changed. Acceptance: every integer m, faithful independently reviewed source diagrams, actual geometric move soundness, framing transport, independently defined compatible smooth surgery manifolds, audited final theorem; no placeholders, extra axioms, native decision procedures or assumptions equivalent to the target.

## Accepted since prompt 20

Last completed aggregate main geometric run recovered: [47694040726](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47694040726) (success, later prompt-21 integration). Prompt 21 integrated 61 named declarations with exact review evidence, permitted axioms only. Prompt-22 aggregate runs: [47695433457](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47695433457) and [47697171344](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47697171344); both passed.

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

## Prompt 23 recovered audits

- BlueSeamAffine: 12 declarations, exact `43c78891ef9fba7c55c8cbd530adcf84409d217f`, [47697016475](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47697016475).
- CompactDetourMotion: 11 declarations, exact `73662c029ece996a2b866a0bbcf919b9c9ccbae9`, [47697627160](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47697627160).

- DetourProtectedRays: 4 declarations, exact `9fce930e57045a25d10d6d4bec512f86346cd3a7`, [47710051985](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47710051985).
- TwoStageDetour: 11 declarations, exact `bc03e0afc582a993d0ade33df45b45f8790ef51e`, [47710408209](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47710408209).
- BlueRadialCollarChart: 15 declarations, exact `f748e98b0c244b78ec0bc4bfece37897c95a5fd2`, [47710055432](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47710055432).
- BlueRadialBand: 12 declarations, exact `f498e260be2d10c30f250fae27e865deb3437ade`, [47710059516](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47710059516).

Prompt 23 accepted total: **65 named declarations**. Exact module audits passed with permitted axioms; source blobs and shared dependencies were matched to main. Aggregate geometry audit [47711660139](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47711660139) for `ef835c46c39e9588618ac00a9496ce4de455fe1e` remained pending; the certificate, relative-isotopy and uniform closed-family audits passed.

## Outstanding review branches

| Module | Review branch | Exact revision | Audit (checkpoint observation) | Scope |
|---|---|---|---|---|
| BlueRadialAdmissible | `review/p22-blue-radial-admissible` | `48a68c91c3c16f58493610873c7739bd37958b1d` | [47712192308](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47712192308) (pending at checkpoint) | 13 named; corrected actual common positive radius and upper/doubled-upper tube avoidance |
| BlueRadialExteriorChart | `review/p22-radial-exterior-chart` | `b44d43cf4116abb5ae6e875c6ddb2b48f0b99854` | [47712296184](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47712296184) (pending at checkpoint) | 8 named; exterior open embedding, lower line and exact annular overlap; refreshed admissibility dependency |
| BlueTwoStageMotion | `review/p23-blue-two-stage-motion` | `398c6a0cae67241375b3d90eed4a7ac20f210fdf` | [47712305704](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47712305704) (pending at checkpoint) | 19 named; actual common-side matching, entire blue/red tubes fixed, lower remainder and legs fixed, transported core and tube-system filling; refreshed admissibility dependency |
| RedCheckerOpenChart | `review/p23-red-checker-open-chart` | `f3b2a292c3d7dc3273727a771a91ce36a35938de` | [47712403028](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47712403028) (pending at checkpoint) | 11 named; actual real angular-lift chart of central checker paths, complete fibres including attaching levels; does not identify independent D |
| SupportedReidemeister | `review/p23-supported-reidemeister` | `8f4f936c2470b0874a6b84d60971199e6bec4648` | [47712263022](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47712263022) (pending at checkpoint) | 19 named; smooth compactly supported local R1/R2/R3 models, fixed lower strands and joint continuity; does not discharge actual marked regions |

These are exact review snapshots, not accepted declarations. Check actual run results and dependency SHA compatibility before promoting. Do not retry superseded snapshots as if current. In particular the admissibility failure [47710214418](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47710214418) involved elaboration timeout at the continuous old band and a missing qualified `Admissible.D` projection; downstream errors were largely cascading. The revised branch uses the verified zero-band identity and explicit projection. The first smooth-model run [47711147887](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47711147887) failed on division nonzero side conditions in `fun_prop`, definitional unfolding of smooth charts, composition elaboration, and a square-bound rewrite. Corrections are submitted, not yet checked. The old exterior/composition snapshots depend on the failing admissibility snapshot. The refreshed exterior and composition runs must be inspected after the admissibility run; if needed copy the exact corrected dependencies to their review trees.

## Next dependency order

1. Recover exact review logs in dependency order: admissible → exterior → actual two-stage motion. The compact support, protected rays, general composition, radial band and actual collar chart are now accepted. The source-specific composition candidate matches the actual first and second charts at radius 3/4, proves pointwise fixedness of the entire retained blue/red tubes, lower complementary core and exterior legs, and transports every parameter of the lower tube through the composed ambient motion. Check that all of these are kernel proved, then promote exact passing revisions only. Next prove that the slid core lies in the open exterior of the original upper filling (the collar boundary arc has radius 3/4, outside the original radius-1/2 filling piece); uniformly shrink its parametrized tube to that exterior, justify shrink invariance relative to the other components, and pull it back to the original ambient space. Identify the core–meridian pair with the verified embedded cancellation model, including the transported framing, and identify the complete surviving link with independent B. None of these cancellation comparisons is implicit in a staged filling homeomorphism.
2. Actual C-to-D: recover the red open-chart candidate separately. It upgrades the exact central checker fibres and tracked exterior from `RedCheckerChartIsotopy` to an actual ambient coordinate chart. It is not the independent D identification. The independently generated polygon realizations use different geometric drawings, so pointwise equality of the complementary arcs cannot simply be assumed. Construct marked ambient comparisons of the complementary planar graph/transition collars, then match the seven moves to independent D. Preserve the box and framing data.
3. Uniform P8: recover smooth supported local Reidemeister models, then prove their actual marked-region charts and fixed complementary strands, and rerouting soundness. Glue fixed-collar all-integer braid into every panel, prove preferred framing transport, independently build compatible global smooth surgery atlases and verify both directions of smoothness. The topological tube transports proved here are not automatically smooth. P9 must succeed before freezing the Figure 2 score or beginning the whole-paper phase.

Backend limit at this checkpoint: no local Lean/lake/elan; container cannot resolve github.com. GitHub CI supplies kernel evidence. Symbolic local checks of the affine interpolation, radialized central band identities and squared normal-sector radius (SymPy 1.14.0, code/check_blue_seam_affine.py) are algebra checks only. The four append-only docs total about 656k characters; repeated full retrieval, large proof source and CI logs are likely context-pressure contributors, but the prior technical failures cannot be diagnosed from this session. Keep emitted tool output bounded; operate on full text only in backend where needed.
