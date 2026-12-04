# Master proof plan — Figure 2

## Scope

Input: the four panels of Akbulut's Figure 2, for every integer m, with the printed framings and twist conventions. The target is a faithful certificate of the displayed moves and the assertion that the final component is the unknot, with framing −1. With geometric soundness established this identifies the relevant boundary as S³. Formalizing the whole Cappell–Shaneson theorem, Figure 1's identification with the mapping-torus construction, and Figures 3–4 is out of scope unless explicitly added.

Use three layers: **visual specification**, **combinatorial calculus**, and **geometric semantics**. A theorem about a signed Gauss word is not, without a verified transcription and soundness theorem, a theorem about the original picture.

## Milestones (dependency order)

| ID | Deliverable | Status |
| --- | --- | --- |
| P0 | Locate the original source; state the correct category and scope; initialize repository | Complete |
| P1 | Transcribe final panel at m=0 with signs, rotation system and auditable coordinates | Candidate; planarity checked |
| P2 | Certify m=0 reduction by elementary moves in a small Lean checker | Python checked; Lean candidate |
| P3 | Establish the twist-box convention and eliminate the parameter uniformly in m, not by finite testing | Open; geometric approach below |
| P4 | Transcribe bottom-left and middle panels as oriented framed links, including red component | Open |
| P5 | Give explicit isotopy certificate middle to bottom-left; track framing | Open |
| P6 | Give explicit +1 blow-down certificate bottom-left to final; verify unknot of the removed component, twist sign, linking and framing change | Open |
| P7 | Transcribe top panel and justify surgery/handle cancellation that yields the middle panel, with the boundary identification and all hypotheses | Open |
| P8 | Formalize geometric soundness of the combinatorial rules (or reuse audited library results), Dehn surgery and boundary preservation; assemble the Figure 2 theorem | Open |
| P9 | Independent review, reproducible build and allowed-axiom audit of final statement | Open |

P1 and P2 can iterate; no claim about the photo becomes final until P1's independent transcription review. P4–P7 may be attacked independently after P2; P8 can be developed concurrently.

## Representation and strategy

Use oriented signed Gauss words for connected diagrams: labels with over/under visits, crossing handedness, a cyclic order at each vertex, and a face permutation. For links, generalize to a list of cyclic component words, plus integer surgery coefficients. Include split components and crossing-free circles explicitly. A Gauss word without crossing signs or component data is insufficient.

For Reidemeister I/II/III, specify actual disk faces in the rotation system, not just matching substrings. The checker currently uses a one-component word with fixed signs; it removes crossings or reverses the order of the three local pairs at a triangle. The geometric soundness of these rules is a separate theorem. For general framed isotopy, track framing under R1 (surgery coefficient is preserved as the transported framing, not necessarily blackboard writhe).

For symbolic twists, identify a ball meeting the final diagram in four ends (the three strands of the twist box and the horizontal return strand). If the box means full twists on those three ends, the circle enclosing them also encloses the complementary single marked point on the sphere from the other side. Its Dehn twist is isotopic to the identity relative to marked points. This suggests an unframed tangle isotopy absorbing arbitrary full twists, with framing transported separately. Prove the exact collar/ball isotopy, verify the identification of the twist box, and formalize it or supply an explicit parametric Reidemeister sequence. Do not infer this from m=0.

For blow-down, use an explicit crossing-disk or surgery description. If the removed component has framing +1, the other coefficient changes from f to f − lk². This arithmetic is necessary, not sufficient; the knot type and sign of the inserted full twist must also be verified.

## Acceptance

The final statement should quantify over every integer m and relate explicitly encoded source and target panels by independently defined, geometrically sound moves. Ideally prove an actual boundary diffeomorphism to S³ with audited semantic infrastructure; if only combinatorial calculus is formalized, state that scope explicitly. No source-specific move constructors that simply assert the desired transitions; no assumptions equivalent to the target, no proof placeholders or extra axioms.

The present implementation is intentionally a small starting point, not a full framework for four-dimensional topology. First finish P1/P2 verification; then P3, P4–P7, and the semantic bridge.
