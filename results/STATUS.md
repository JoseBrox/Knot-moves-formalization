# Results ledger

## 2026-12-05 — initialization / first reduction

- Source confirmed: preprint p. 4 and Annals p. 2173, Figure 2; accompanying proof text inspected.
- Candidate final-panel m=0 transcription: 23 crossings, 46 visits; connected rotation system with 25 faces. No independent human transcription review yet.
- Exact Python search found a sequence of 43 reducing Reidemeister moves; each proposed move was checked for an appropriate face and local over/under and handedness conditions, with planarity checked after every nonempty step. The final word is empty (one crossing-free component). The retained certificate is replayable by the independent checker in `code/`.
- Lean source is a candidate: no local Lean binary was available, and external download was unavailable in the local environment. A successful CI run and axiom report are required before promotion to kernel-checked status.
- The all-integer parameter elimination has a promising sphere-twist argument, but no verified proof of its identification with the source or Lean implementation. The earlier panel transitions, framed-link semantics, Kirby moves, and the final geometric statement remain open.
- No proof of the complete paper is claimed. No original image or PDF is copied into the repository.

Next: independently review the D transcription and verify the Lean build/axiom report (P1–P2); then prove the symbolic twist removal (P3). See [master plan](../docs/PLAN.md).
