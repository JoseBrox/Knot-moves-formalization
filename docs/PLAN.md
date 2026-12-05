# Master proof plan — Figure 2

## Scope

Input: the four panels of Akbulut's Figure 2, for every integer m, with the printed framings and twist conventions. The target is a faithful certificate of the displayed moves and the assertion that the final component is the unknot, with framing −1. With geometric soundness established this identifies the relevant boundary as S³. The challenge is to complete Figure 2 with as few human prompts as possible, then extend the effort to the whole paper (Theorem 1 for the specific matrix family). Figure 1's identification with the mapping-torus construction and Figures 3–4 are subsequent obligations; Figure 2 retains priority. The prompt ledger records both phase and cumulative counts. The paper's Remark 1 does not claim the result for all Cappell–Shaneson matrices; do not strengthen the target silently.

Use three layers: **visual specification**, **combinatorial calculus**, and **geometric semantics**. A theorem about a signed Gauss word is not, without a verified transcription and soundness theorem, a theorem about the original picture.

## Milestones (dependency order)

| ID | Deliverable | Status |
| --- | --- | --- |
| P0 | Locate the original source; state the correct category and scope; initialize repository | Complete |
| P1 | Transcribe final panel at m=0 with signs, rotation system and auditable coordinates | Candidate source trace; actual signed PL projection kernel checked; independent source review open |
| P2 | Certify m=0 reduction by elementary moves in a small Lean checker | Kernel checked; Python cross-check passed |
| P3 | Establish the twist-box convention and eliminate the parameter uniformly in m, not by finite testing | All-integer combinatorial theorem kernel checked; visual box identification / geometric semantics open |
| P4 | Transcribe bottom-left and middle panels as oriented framed links, including red component | Candidate traces and actual signed PL projections kernel checked; external visual review open |
| P5 | Give explicit isotopy certificate middle to bottom-left; track framing | **Kernel checked:** relative witnesses and full closed-family composition for every integer m; geometric detour lemma on paper |
| P6 | Give explicit +1 blow-down certificate bottom-left to final; verify unknot of the removed component, twist sign, linking and framing change | **Kernel checked:** PL projection, 7 relative moves, both 12-R3 transfers, uniform closed-family assembly and checked disk template; geometric surgery soundness open |
| P7 | Transcribe top panel and justify surgery/handle cancellation that yields the middle panel, with the boundary identification and all hypotheses | **Kernel checked:** all-integer framed bridge splice, closed-family output and mixed crossing sum; geometric cancellation soundness open |
| P8 | Formalize geometric soundness of the combinatorial rules (or reuse audited library results), Dehn surgery and boundary preservation; assemble the Figure 2 theorem | Closed-word chain and six m=0 unframed PL realizations kernel checked; actual framed-tube filling infrastructure, ambient cylinder and slab maps checked; all-m marked realizations, framing, local move soundness and smooth filling open |
| P9 | Independent review, reproducible build and allowed-axiom audit of final statement | Open |

P1 and P2 can iterate; the [visual control workflow](CONTROL.md) is mandatory whenever a code is added or changed. No claim about the photo becomes final until P1's independent transcription review. P3 now has a kernel-checked uniform certificate based on a 24-move local tangle reduction, inverse cancellation and braid-context induction. P4–P7 may be attacked independently after P2; P8 can be developed concurrently.

## Representation and strategy

Use oriented signed Gauss words for connected diagrams: labels with over/under visits, crossing handedness, a cyclic order at each vertex, and a face permutation. For links, generalize to a list of cyclic component words, plus integer surgery coefficients. Include split components and crossing-free circles explicitly. A Gauss word without crossing signs or component data is insufficient.

For Reidemeister I/II/III, specify actual disk faces in the rotation system, not just matching substrings. The checker currently uses a one-component word with fixed signs; it removes crossings or reverses the order of the three local pairs at a triangle. The geometric soundness of these rules is a separate theorem. For general framed isotopy, track framing under R1 (surgery coefficient is preserved as the transported framing, not necessarily blackboard writhe).

For symbolic twists, identify a ball meeting the final diagram in four ends (the three strands of the twist box and the horizontal return strand). [TWIST.md](TWIST.md) proves a general geometric lemma by an explicit compactly supported rotation of a cylinder. If the box means full twists on those three ends, this lemma removes every integer exponent uniformly, with framing transported separately. Verify the identification of the twist box and the collar hypotheses. The alternative explicit parametric Reidemeister certificate is now implemented and kernel checked in Lean/Figure2.lean; the geometric validity of the face and gluing rules remains P8. Do not infer the result from finite testing.

For blow-down, use an explicit crossing-disk or surgery description. If the removed component has framing +1, the other coefficient changes from f to f − lk². This arithmetic is necessary, not sufficient; the knot type and sign of the inserted full twist must also be verified.

## Acceptance

The final statement should quantify over every integer m and relate explicitly encoded source and target panels by independently defined, geometrically sound moves. Ideally prove an actual boundary diffeomorphism to S³ with audited semantic infrastructure; if only combinatorial calculus is formalized, state that scope explicitly. No source-specific move constructors that simply assert the desired transitions; no assumptions equivalent to the target, no proof placeholders or extra axioms.

The present implementation is intentionally a small starting point, not a full framework for four-dimensional topology. First obtain independent P1 transcription review; P2 is kernel checked for that candidate. Then finish the P3 visual/semantic checks. Candidate traces and partial certificates for P4–P7 are in [PANELS.md](PANELS.md). Prioritize the relative isotopy P5, kernel audit and closure identification of the explicit crossing-disk model P6 and geometric cancellation P7; finish the semantic bridge P8 and review P9.

## Prompt 4 handoff

The targeted B49 ambiguity is resolved on source reinspection; full independent transcription review remains. P5 is now checked for arbitrary integer powers in the diagram calculus, and P6's disk projection, relative moves and layer transfer are checked. The next steps in dependency order are: (i) explicitly evaluate and compare the old-box/new-box closed D families for all m, connecting the different relative context representations; (ii) complete the all-m framed A surgery presentation and composition with B; (iii) formalize the geometric realization, ambient isotopy and surgery/handle-cancellation lemmas in [SOUNDNESS.md](SOUNDNESS.md), not as unproved axioms; (iv) audit the assembled theorem and transcription. The paper phase remains gated on Figure 2 acceptance.

## Prompt 5: geometric infrastructure

The independent `Geometry/` mathlib project now establishes actual solid-torus and filling homeomorphisms, with the three permitted axioms. See [its scope and audit](../Geometry/README.md). This discharges the topological ±1 unknot endpoint once the diagram-to-filling identification is supplied, not the soundness of any diagram move. Remaining: realize signed diagrams as framed link embeddings with marked contexts, prove the allowed local moves preserve the filling (including the surgery framing convention and cancellation), and equip the quotients with compatible smooth structures or prove an appropriate smoothing theorem. Do not equate smooth ambient polynomial maps with a diffeomorphism theorem for a glued manifold.

The continuation of prompt 5 (a technical interruption, not an additional challenge prompt) verifies the general gluing theorem between different exterior types, complement transport by an actual homeomorphism, +1 filling with other attachments present, and height interpolation through embeddings of a fixed compact projected curve. The remaining geometric issues include ambient extension, distinct projection diagrams and the numerical identification of transported framings.

The second continuation milestone defines actual framed tube systems and their filled spaces. `FramedTubes.filledPush` proves surgery invariance under ambient homeomorphism transporting the parametrized tubes; `restoredHomeo` proves restoration by the original gluing for compact Hausdorff ambient space and a finite collection of tubes. These are geometric theorems, not a diagram-to-tube construction. The outstanding semantic bridge is to build the tubes from the signed Gauss diagrams, identify the integer coefficients with their preferred longitude framings, and prove that the local word moves induce the required ambient transformations or surgery replacements.

The ambient cylinder-rotation lemma in [TWIST.md](TWIST.md) now has an actual smooth-coordinate formalization: `rotationDiffeomorph` and `cylinderTwist` use the ordinary mathlib real vector-space smooth structure, explicit cutoff profiles, and a jointly continuous time parameter. Their support, axis, core, and straight-strand formulas are proved. The remaining P3/P8 obligation is the formal identification of the marked diagram tangle and its tube parametrizations with this geometric setup; the ambient diffeomorphisms alone do not certify every diagram move.

## Prompt 5: uniform closed assembly and next dependency

The full candidate Figure 2 closed-word chain is now a theorem `figure2_closed (m : Int)` with the permitted axiom set [propext, Quot.sound]. See [ASSEMBLY.md](ASSEMBLY.md). The source is not an alias for the target: the four initial component words are explicit, distinct crossing names identify each twist-block copy, both surgical replacements have local data checks, and all relative/closed compositions are proved. The independent exported-word controls are diagnostic only. This completes the algebraic assembly milestones, **not** the geometric acceptance criterion.

Prioritize the following P8 sub-obligations in this order: (1) specify realized signed diagrams, their marked local disks and external context embeddings; prove realization of the finite cores and braid insertion preserves these realizations for all m; (2) establish geometric soundness of R1/R2/R3 and the detour rule with boundary fixed (including planar embedding uniqueness and ambient extension), and prove their compatibility with framed tubes; (3) prove the actual +1 surgery framing-change formula and identify the calculated polygonal twist with the transported tube system; (4) prove the local blue-bridge cancellation by a geometric handle/surgery theorem; (5) prove compatible smooth gluing and identify the final framed unknot filling with the standard smooth S³. The quotient-space homeomorphism infrastructure and smooth ambient rotations are already available. None of these missing soundness results may be replaced by an axiom or by defining the surgery manifold as a diagram-equivalence class. Finally audit source fidelity, theorem types and axiom dependencies (P9). The full paper remains gated on Figure 2 completion.

## Prompt 6: local geometric extension

The new verified `SlabMoves` module supplies an explicit fiberwise vertical homeomorphism with prescribed graph heights and an explicit smooth horizontal extension of a given smooth planar motion. Their composition moves the selected graph in an isolated slab while fixing its exterior. The induced actual framed-tube quotient homeomorphism is checked. These are geometric soundness lemmas with explicit local geometric hypotheses; they do not prove that the detour and Reidemeister word checkers meet those hypotheses. The projection realization work is pursued separately.

### Prompt 6: actual signed projection realization

The integer coordinate checker is proved sound for all real parameters; its parameter polygon is independently homeomorphic to the ordinary unit circle. Each of the four original zero-twist diagrams and the two derived ones has a checked witness `RealizedProjection`, with exact words and sign sets tied to the original Lean declarations. See [REALIZATION.md](REALIZATION.md). This discharges the finite unframed projection existence part of P8(1), not the all-integer marked context or framed realization. The next steps are marked relative tangles with actual disk/box embeddings, geometric realization of every parameter braid, local geometric move witnesses (including the detour and Reidemeister face hypotheses), framing and tube construction, and actual surgery soundness. The algebraic chain must not be interpreted by defining a manifold as its diagram-equivalence class.

### Prompt 6: canonical local Reidemeister models

The new [ReidemeisterModels.lean](../Geometry/KnotGeometry/ReidemeisterModels.lean) supplies explicit smooth ambient maps for R1, R2 and R3 in concrete coordinates. Their exact projected double points before and after the maps and their fixed-end conditions are checked. These are canonical models, not the soundness theorem of the Gauss checker. In particular, proving the planar/local-ball identifications (or constructing them by compatible PL triangulations), all required oriented variants, crossing-sign correspondence and localization away from the unchanged strands remains essential. One possible certificate route is to realize the finite relative cores and the marked disk faces with rational planar subdivisions, certify matching planar triangulations on the complements, and then use the verified slab maps/local models; the arbitrary integer braid must be placed in a common untouched collar. This avoids needing a blanket axiom of uniqueness for a signed Gauss word.

### Prompt 6: exact controls of the actual crossing disks

For the previously realized m=0 polygons, [REALIZED_DISKS.md](REALIZED_DISKS.md) now records explicit continuous bilinear graph disks for the blue and red components, including all boundary segments and all intersections with the other components. An exact independent rational calculation gives two opposite passages in A (one per black component) and three in C (two positive, one negative in the graph convention). The next source-specific geometric proof can use this data: formalize grid clipping and affine restrictions in Lean, give the disks marked collars and identify the actual local replacements. These disk controls are not yet a kernel-checked disk theorem, and do not discharge the surgery soundness obligations.
