# Knot moves formalization

A public, incremental experiment in formalizing **Figure 2** of Selman Akbulut, *Cappell–Shaneson homotopy spheres are standard*, Annals of Mathematics **171** (2010), 2171–2175.

The picture is a calculation with framed links and Kirby calculus, not just ordinary knot isotopy. The intended endpoint is a `−1`-framed unknot; the intermediate operations preserve the **surgery boundary**, not necessarily the four-dimensional handlebody.

## Start here

- [Master proof plan](docs/PLAN.md) — scope, proof obligations and acceptance criteria.
- [Figure 2 transcription](docs/FIGURE2.md) — source, crossing labels, orientation convention, and outstanding ambiguities.
- [Maintenance and publication workflow](WORKFLOW.md) — required procedure for all updates.
- [Results ledger](results/STATUS.md) — what has actually been checked.
- [Lean certificate](Lean/KnotMoves.lean) and [independent Python checker](code/check_certificate.py) — the kernel-checked combinatorial verification of the lower-right panel at zero twist.

## Current milestone

A candidate signed Gauss word for the final panel with the twist box set to zero has 23 crossings. Its rotation system is planar (25 faces). A sequence of 43 local moves reduces it to the crossing-free circle: 5 type I, 9 type II, 29 type III. The independent computation checks the local face conditions, not just a sequence of alleged equivalent words. The diagram transcription still needs independent visual review. A [uniform twist-removal lemma](docs/TWIST.md) has a direct geometric proof; its identification with the source box and formalization remain open, as do the earlier panel moves and the semantic bridge.

**Kernel checked:** Lean 4.19.0 accepts `zeroTwist_certificate` with no axioms and `zeroTwist_reduces` with `propext` only. The independent Python replay and axiom whitelist also passed ([CI evidence](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47446597691)). This is a result about the explicitly defined combinatorial move calculus; no claim of a completed geometric formalization of Figure 2 is made.

## Reproduce

From the repository root, with Python 3 and the Lean version specified in [lean-toolchain](lean-toolchain):

```sh
python3 code/check_certificate.py
lean Lean/KnotMoves.lean
```

The Lean file uses Lean's own libraries, no mathlib. The checker uses only the Python standard library. The source of truth for the word and certificate is the Lean file.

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
