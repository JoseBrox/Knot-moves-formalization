# Knot moves formalization

A public experiment motivated by [the challenge posted by @nihilunbounded on X](https://x.com/nihilunbounded/status/2128972850984038840), as identified by the project owner. The challenge here is to formalize **Figure 2** of Selman Akbulut, *Cappell–Shaneson homotopy spheres are standard*, Annals of Mathematics **171** (2010), 2171–2175, using as few human prompts as possible. After Figure 2, the goal is to formalize the entire paper, again minimizing prompts. The linked post is the motivation; the paper is the mathematical source.

The picture is a calculation with framed links and Kirby calculus, not just ordinary knot isotopy. The intended endpoint is a `−1`-framed unknot; the intermediate operations preserve the **surgery boundary**, not necessarily the four-dimensional handlebody.

## Challenge scorecard

| Target | Human prompts so far | Completion |
| --- | ---: | --- |
| First image — Figure 2 | **2** | In progress |
| Entire paper (cumulative, including Figure 2) | **2** | In progress; Figure 2 first |
| Additional prompts after completing Figure 2 | 0 | Paper phase not started |

Counts refer to all human task prompts in this project, not internal tool calls, AI messages, commits, or CI runs. A prompt asking for both milestones counts once in the cumulative total. See the [prompt ledger](results/PROMPTS.md) for the public counting convention and history.

## At a glance — what is formalized?

| Figure 2 obligation | Status |
| --- | --- |
| Final panel D, m = 0 | **Lean verified: combinatorial unknot reduction** (candidate transcription) |
| Final panel D, arbitrary integer m | **Lean verified: uniform combinatorial unknot reduction** (candidate transcription) |
| C → D: +1 blow-down | **Lean verified: red visit pattern and framing change 0→−1** at m=0; geometric twist / knot equivalence open |
| B → C: isotopy | Both candidate words transcribed; planar, with matching linking matrices; isotopy certificate open |
| A → B: interior surgery / cancellation | **Lean verified: local word reconnection for arbitrary twist-slot words**; zero-twist framed word output checked; geometric cancellation open |
| Geometric interpretation and boundary diffeomorphism | Open |
| Full paper theorem for every m | Open |

The whole picture is **not yet formalized**, even for m = 0. The verified uniform reduction of D concerns a candidate signed Gauss diagram, not all the arrows or the topological semantics. All four panel transcriptions are now available; they need independent visual review.

## Start here

- [Master proof plan](docs/PLAN.md) — scope, proof obligations and acceptance criteria.
- [Figure 2 transcription](docs/FIGURE2.md) — source, crossing labels, orientation convention, and outstanding ambiguities.
- [Earlier panel transcriptions and partial checks](docs/PANELS.md) — A, B, C, the local bridge pattern and the red component.
- [Maintenance and publication workflow](WORKFLOW.md) — required procedure for all updates.
- [Results ledger](results/STATUS.md) — what has actually been checked.
- [Lean certificate](Lean/KnotMoves.lean) and [parametric certificate](Lean/Figure2.lean) — kernel-checked combinatorial reductions of the lower-right panel for every integer m.

## Current milestone

A candidate signed Gauss word for the final panel with the twist box set to zero has 23 crossings. Its rotation system is planar (25 faces). A sequence of 43 local moves reduces it to the crossing-free circle: 5 type I, 9 type II, 29 type III. The independent computation checks the local face conditions, not just a sequence of alleged equivalent words. The diagram transcription still needs independent visual review. A 24-move open-tangle certificate removes one full twist; six additional R2 moves cancel a full twist against its inverse. The all-integer result follows by induction using the explicit pure-braid gluing operation. See [the twist proof](docs/TWIST.md). For the earlier panels, the local bridge word splice is certified, including arbitrary words in the twist slots; the candidate A, B, C linking matrices and the +1 blow-down coefficient are kernel checked at m=0. The remaining geometric moves and semantic bridge are open.

**Kernel checked:** Lean 4.19.0 accepts `zeroTwist_certificate` with no axioms and `zeroTwist_reduces` with `propext` only. The independent Python replay and axiom whitelist also passed ([CI evidence](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47446597691)). The new theorem `final_panel_reduces (m : Int)` uses only `propext`, and the two finite twist certificates have no axioms ([CI evidence](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47449613622)). These results are about the explicitly defined combinatorial move calculus; no claim of a completed geometric formalization of Figure 2 is made.

The ten new Lean statements in [Figure2Panels.lean](Lean/Figure2Panels.lean) passed the [kernel and axiom audit](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47451351527): nine use no axioms and one uses only `propext`. See [the results ledger](results/STATUS.md) for precise limitations.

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
| `code/` | Independent reproducibility tools |
| `results/` | Evidence and status, including unresolved obligations |
| `.github/workflows/` | Automated verification, when enabled |

The project deliberately separates the original geometric statement, its human transcription, the combinatorial certificate, and the formal semantic bridge. See the [status ledger](results/STATUS.md) before citing any result.
