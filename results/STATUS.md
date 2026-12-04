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
