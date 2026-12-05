# Knot moves formalization

A public experiment motivated by [the challenge posted by @nihilunbounded on X](https://x.com/nihilunbounded/status/2128972850984038840), as identified by the project owner. The challenge here is to formalize **Figure 2** of Selman Akbulut, *Cappell–Shaneson homotopy spheres are standard*, Annals of Mathematics **171** (2010), 2171–2175, using as few human prompts as possible. After Figure 2, the goal is to formalize the entire paper, again minimizing prompts. The linked post is the motivation; the paper is the mathematical source.

The picture is a calculation with framed links and Kirby calculus, not just ordinary knot isotopy. The intended endpoint is a `−1`-framed unknot; the intermediate operations preserve the **surgery boundary**, not necessarily the four-dimensional handlebody.

## Challenge scorecard

| Target | Human prompts so far | Completion |
| --- | ---: | --- |
| First image — Figure 2 | **4** | In progress |
| Entire paper (cumulative, including Figure 2) | **4** | In progress; Figure 2 first |
| Additional prompts after completing Figure 2 | 0 | Paper phase not started |

Counts refer to all human task prompts in this project, not internal tool calls, AI messages, commits, or CI runs. A prompt asking for both milestones counts once in the cumulative total. See the [prompt ledger](results/PROMPTS.md) for the public counting convention and history.

## At a glance — what is formalized?

| Figure 2 obligation | Status |
| --- | --- |
| Final panel D, m = 0 | **Lean verified: combinatorial unknot reduction** (candidate transcription) |
| Final panel D, arbitrary integer m | **Lean verified: uniform combinatorial unknot reduction** (candidate transcription) |
| C → D: +1 blow-down | **Lean verified:** red visit pattern and framing arithmetic; **new exact computational certificate:** PL disk twist, 7 relative moves, and 12 R3 per sign for box transfer; [review branch]( https://github.com/JoseBrox/Knot-moves-formalization/tree/3a78de4206615c16dd3d7e58f66015d37f21314a) kernel audit pending; surgery semantics open |
| B → C: isotopy | Both candidate words transcribed; planar, with matching linking matrices; isotopy certificate open |
| A → B: interior surgery / cancellation | **Lean verified: local word reconnection for arbitrary twist-slot words**; zero-twist framed word output checked; geometric cancellation open |
| Geometric interpretation and boundary diffeomorphism | Open |
| Full paper theorem for every m | Open |

The whole picture is **not yet formalized**, even for m = 0. The verified uniform reduction of D concerns a candidate signed Gauss diagram, not all the arrows or the topological semantics. All four panel transcriptions and independent Spherogram redraws are now available below. The geometric round trips passed; further independent review of the source crossing data remains necessary.

## Start here

- [Master proof plan](docs/PLAN.md) — scope, proof obligations and acceptance criteria.
- [Figure 2 transcription](docs/FIGURE2.md) — source, crossing labels, orientation convention, and outstanding ambiguities.
- [Earlier panel transcriptions and partial checks](docs/PANELS.md) — A, B, C, the local bridge pattern and the red component.
- [Prompt 3 disk-twist work (review branch)](https://github.com/JoseBrox/Knot-moves-formalization/blob/3a78de4206615c16dd3d7e58f66015d37f21314a/docs/BLOWDOWN.md) — exact projection, relative move certificates, symbolic box transfer, and their limits.
- [Maintenance and publication workflow](WORKFLOW.md) — required procedure for all updates.
- [Results ledger](results/STATUS.md) — what has actually been checked.
- [Lean certificate](Lean/KnotMoves.lean) and [parametric certificate](Lean/Figure2.lean) — kernel-checked combinatorial reductions of the lower-right panel for every integer m.

## Current milestone

A candidate signed Gauss word for the final panel with the twist box set to zero has 23 crossings. Its rotation system is planar (25 faces). A sequence of 43 local moves reduces it to the crossing-free circle: 5 type I, 9 type II, 29 type III. The independent computation checks the local face conditions, not just a sequence of alleged equivalent words. The diagram transcription still needs independent visual review. A 24-move open-tangle certificate removes one full twist; six additional R2 moves cancel a full twist against its inverse. The all-integer result follows by induction using the explicit pure-braid gluing operation. See [the twist proof](docs/TWIST.md). For the earlier panels, the local bridge word splice is certified, including arbitrary words in the twist slots; the candidate A, B, C linking matrices and the +1 blow-down coefficient are kernel checked at m=0. The remaining geometric moves and semantic bridge are open.

**Kernel checked:** Lean 4.19.0 accepts `zeroTwist_certificate` with no axioms and `zeroTwist_reduces` with `propext` only. The independent Python replay and axiom whitelist also passed ([CI evidence](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47446597691)). The new theorem `final_panel_reduces (m : Int)` uses only `propext`, and the two finite twist certificates have no axioms ([CI evidence](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47449613622)). These results are about the explicitly defined combinatorial move calculus; no claim of a completed geometric formalization of Figure 2 is made.

**Prompt 3 review work:** the independent rational-projection and relative-move checker passed, including the 32-crossing intermediate, seven-move reduction and both 12-R3 box transfers. The new Lean files remain on the [review branch](https://github.com/JoseBrox/Knot-moves-formalization/tree/3a78de4206615c16dd3d7e58f66015d37f21314a) pending a completed kernel/axiom audit; the main branch retains the previously verified Lean baseline. See the [detailed construction](https://github.com/JoseBrox/Knot-moves-formalization/blob/3a78de4206615c16dd3d7e58f66015d37f21314a/docs/BLOWDOWN.md).

The ten new Lean statements in [Figure2Panels.lean](Lean/Figure2Panels.lean) passed the [kernel and axiom audit](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47451351527): nine use no axioms and one uses only `propext`. See [the results ledger](results/STATUS.md) for precise limitations.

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

Reproduce the controls with `python -m pip install -r code/requirements-redraw.txt` and `PYTHONHASHSEED=0 python code/redraw.py`. The [control job](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47454462482) produced the checked redraws. Spherogram is a visualization/checking dependency only, **not** a Lean proof dependency. The fifth, derived control is reproducible with the same command on the pinned [disk-twist review commit](https://github.com/JoseBrox/Knot-moves-formalization/tree/3a78de4206615c16dd3d7e58f66015d37f21314a); its generating Lean data and checker are kept there until audit.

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

Spherogram independently reconstructed all 32 crossings and the exact code ([control run 47457166192](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47457166192)). There is no source drawing of this intermediate to compare directly; instead its construction from C and seven-move relative reduction to D are checked separately. See [disk-twist construction and limitations](https://github.com/JoseBrox/Knot-moves-formalization/blob/3a78de4206615c16dd3d7e58f66015d37f21314a/docs/BLOWDOWN.md).

## Reproduce

From the repository root, with Python 3 and the Lean version specified in [lean-toolchain](lean-toolchain):

```sh
python3 code/check_certificate.py
python3 code/check_tangles.py
python3 code/check_panels.py
export LEAN_PATH="$PWD/Lean"
lean -o Lean/KnotMoves.olean Lean/KnotMoves.lean
lean -o Lean/Tangles.olean Lean/Tangles.lean
lean -o Lean/Figure2.olean Lean/Figure2.lean
lean -o Lean/FramedLinks.olean Lean/FramedLinks.lean
lean Lean/Figure2Panels.lean
```

The Lean file uses Lean's own libraries, no mathlib. The checker uses only the Python standard library. The Lean files are the source of truth for the words, braids and certificates; Python independently reconstructs rotation systems and replays the finite certificates.

The published paper is linked rather than copied: [author's preprint, Figure 2 (p. 4)](https://www.selmanakbulut.com/papers/cs.pdf), [journal version, Figure 2 (p. 2173)](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n3-p18-p.pdf). The supplied scan is not redistributed.

## Repository layout

| Path | Purpose |
| --- | --- |
| `docs/` | Mathematical specification, source transcription and plan |
| `Lean/` | Small, auditable certificate checker and formal statements |
| `code/` | Independent reproducibility and drawing tools |
| `data/redraws/` | Generated control SVGs from the actual Gauss codes |
| `results/` | Evidence and status, including unresolved obligations |
| `.github/workflows/` | Automated verification, when enabled |

The project deliberately separates the original geometric statement, its human transcription, the combinatorial certificate, and the formal semantic bridge. See the [status ledger](results/STATUS.md) before citing any result.
