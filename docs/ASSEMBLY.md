# Uniform closed-family assembly (prompt 5)

## Status and theorem

The entire candidate Figure 2 chain has now been checked in the explicit **diagrammatic** surgery calculus, using Lean 4.19.0 without mathlib. The geometric soundness of the calculus is not yet a kernel theorem. The exact declaration is in [Lean/UniformSurgery.lean](../Lean/UniformSurgery.lean):

```lean
theorem figure2_closed (m : Int) :
    Surgery (A (blockFor (decide ((-m)<0))) (List.range m.natAbs)) unknot
```

Here `A` is the actual four-component framed word with the three slots filled by the explicitly evaluated full twist, and `unknot` is the one-component empty word with coefficient −1. The input and output are not defined in terms of reachability. The proof composes A→B, B→C, C→the explicitly projected blow-down output, that output→D with the old box, uniform box transfer, and absorption of the printed box followed by the original 43-move reduction. It proves every integer parameter by induction, not by a bound on |m|. The sign convention uses exponent −m as in the source; both twist signs are covered.

[CI audit 47469040695](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47469040695), job 145512856175, completed successfully on [commit 447c376](https://github.com/JoseBrox/Knot-moves-formalization/commit/447c3762c0a652c09adec9cebf69c5adf377f069). The theorem depends only on propext and Quot.sound. No native decision procedure, proof placeholder, or added axiom is used in the accepted proof.

## Representation and composition

[NamedDiagrams.lean](../Lean/NamedDiagrams.lean) gives each crossing an explicit name: a fixed original label, or a pair (block copy, crossing within that block). Every visit carries its over/under status and handedness. Local names are instantiated with a fresh block index; crossing renaming is computed by first occurrence, and outside connector chunks are rendered to actual visit lists. A context explicitly specifies the cyclic sequence of local arcs, the outside connectors between them, the relative boundary port order, and framing coefficients. The static checks enforce local word consistency, arity, the boundary permutation, framing count, and disjointness of fixed local/exterior crossing labels; an active block must have a fresh index.

[UniformFamilies.lean](../Lean/UniformFamilies.lean) identifies the two different oriented cuts of C, by simultaneous reversal of both components and cyclic rebasing of the black component. It checks the keys against the earlier B/C detour and post-blow-down relative certificates, and glues those into the actual closed families.

[UniformMoves.lean](../Lean/UniformMoves.lean) proves that inserting a single active block in the left or right sweep core produces the respective complete closed word, with the correct connector order and cyclic base point. The 12-R3 witnesses for both signs are lifted into these contexts. The induction moves the last left-hand block to the front of the right-hand list; fresh indices prevent a crossing-name collision. It identifies the old-box D, the left/right sweep presentations, and the printed-box D by literal connector identities and cyclic rebasing. A second induction applies the previously checked absorption of a single twist at the right four-ended tangle. At zero remaining blocks the closed word equals the original 23-crossing D word; the 43 Reidemeister moves give the −1-framed circle.

[NamedSurgery.lean](../Lean/NamedSurgery.lean) defines the two local surgery templates separately from these isotopy relations:

- A bridge has two capped components and a 0-framed bridge with four prescribed visits. The actual output is the splice of the two uncapped words. The labels of the four contacts must be fresh in the outside words. The rule tests that the mixed signed crossing count of the two outside components is zero, so the band-sum coefficient is zero. `UniformSurgery.lean` proves that this count is zero for all twist-block powers: distinct block namespaces contribute no mixed terms, and each individual positive or negative pure full-twist block contributes zero. The initial fixed contribution is also zero.
- A disk model specifies the red word, each oriented pair of mixed contacts, the strictly convex polygon, its ordered endpoints, a common quarter-turn rotation path, and the fresh starting crossing label. Its checker verifies the disk visit pattern, matching endpoint order, geometric path constraints, exact crossing-free base projection and exact twisted projection. The orientation changes are computed from the reversed strands. The new framing is calculated as f−lk². The outside connector words and old parameter slots are the same in input and output; the theorem identifies these glued words with C and the explicit blow-down output by cyclic rebasing.

These are independently specified syntactic rules with finite local checks, not source-specific constructors named after the desired transitions.

## Independent finite controls

[ExportUniform.lean](../Lean/ExportUniform.lean) evaluates 11 closed presentations for each of the seven integers −3 through 3. It exports the actual generated signed words and framings with numeric labels. No proof depends on this diagnostic evaluation. [check_uniform.py](../code/check_uniform.py) independently evaluates the entire pure braid and inserts its three strands into the original panel word slots. It checks equality up to crossing relabeling, with the appropriate explicit cyclic base point and simultaneous orientation reversal, verifies the complete signed rotation system and Euler characteristic, and checks the framed linking matrices for A, B and C. All 77 comparisons passed. These are controls of the implementation, not a proof of the universally quantified theorem. No new fixed source diagram was transcribed; the six existing Spherogram redraws still correspond to the same zero-parameter words.

## Geometric meaning and limitations

The relation `Named.Surgery` is a certificate-composition relation. In particular its constructors `bridge` and `disk` do **not** prove that arbitrary input words denote links or that their actual surgery boundaries are homeomorphic. The static context checks alone do not establish that an arbitrary abstract context is a realized planar complementary tangle with the required boundary order, nor do they handle arbitrary split components. The semantic theorem must restrict to actual compatible geometric realizations, prove the existence of the required realizations for these families, and justify the local move rules (with their disk hypotheses), including preservation of framing. The independent planar controls and the paper-level arguments in [SOUNDNESS.md](SOUNDNESS.md) supply useful evidence, not formal replacement for those obligations. The `relative` face rules used here have no closed local components; the B/C detour rule uses its separate connected rotation-system test. A future general soundness theorem must either strengthen the syntactic guards or explicitly carry these realization and connectivity hypotheses.

The independent [Geometry project](../Geometry/README.md) already defines actual framed-tube surgery spaces, proves their homeomorphism under ambient transport, proves a gluing homeomorphism for the actual solid-torus disk twist with other attachments, proves the ±1 endpoint fillings homeomorphic to S³, and constructs smooth ambient cylinder twist diffeomorphisms. None of those results currently identifies every word in this chain with a framed tube system or proves smooth gluing. The remaining P8 and P9 work is stated in the master plan. No whole-paper or unconditional geometric Figure 2 theorem is claimed.
