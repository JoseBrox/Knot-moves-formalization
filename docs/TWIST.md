# Absorbing full twists at a three-to-one tangle

**Status:** general geometric lemma proved below on paper. In addition, the candidate panel D has a separate, kernel-checked all-integer combinatorial proof. No geometric lemma is assumed as an axiom in the Lean code.

## Lemma (unframed link isotopy)

Let a smooth link in a three-manifold meet an embedded solid cylinder with coordinates (x,z) in D²_R × [−2,2], where x is a two-dimensional vector. Suppose:

- The part of the link in the cylinder is contained in |x| < r < R, away from the lateral boundary.
- In the left collar −2 ≤ z ≤ −1 it consists of k disjoint straight strands {(p_i,z)}, with distinct constant p_i in D²_r.
- In the right collar 1 ≤ z ≤ 2 it consists of exactly one straight strand {(0,z)}.
- In the core −1 ≤ z ≤ 1 the tangle is arbitrary, subject to these endpoint conditions.

Then inserting any integer number n of full twists on the k left strands produces a link ambient isotopic to the original, by an isotopy supported in the interior of the cylinder.

## Proof

Choose smooth functions ρ and θ with the following properties. Let ρ(|x|²) equal 1 on |x| ≤ r and 0 in a neighborhood of |x| = R. Let θ(z) vanish near ±2, equal 2πn on [−1,1], increase from 0 to 2πn through the left collar (decrease if n is negative), and return to 0 through the right collar. The functions can be chosen constant in neighborhoods of the seams.

Write R_a for the ordinary planar rotation through angle a. For 0 ≤ t ≤ 1 define

```text
F_t(x,z) = (R_{t ρ(|x|²) θ(z)} x, z).
```

This is smooth even at x=0 because the cutoff depends on |x|². Each F_t is a diffeomorphism: the radius and z coordinate are invariant, and the inverse is obtained by negating the rotation angle. It is the identity near the cylinder boundary, hence extends by the identity to the ambient three-manifold. Also F_0 is the identity.

At t=1, on the part of the link in the core, the rotation is through 2πn, so that part is fixed pointwise. The central strand on the right is fixed pointwise at all times. On the left collar the images are precisely the paths z ↦ (R_{θ(z)} p_i,z). These constitute n full twists on the k strands, including negative n and n=0. Outside the cylinder the link is unchanged. Therefore F_t is the required ambient isotopy. □

The lemma is about unframed links; if the link carries a framing, the isotopy transports that framing. It does not assert equality with an independently specified blackboard framing. The surgery framing is an integer measured relative to the preferred longitude, not simply the number of positive minus negative crossings in a projection.

## Candidate application to Figure 2, panel D

In the lower-right drawing, a cut just to the left of the −m box and to the right of the diagonal crossings appears to meet exactly four arcs: the upper horizontal return strand and the three strands of the box. In the zero-twist diagram, enclose the right-hand tangle in a ball. Its four boundary points may be arranged as three on one end of a cylinder and one on the opposite end; after straightening transverse collar arcs and choosing the single point as the rotation center, the lemma applies with k=3 and n=−m (or n=m under the opposite full-twist sign convention).

Thus, **if** the box is indeed an integer full twist of exactly these three strands and the stated cut is correct, the underlying knot type in panel D is independent of m. The 43-move zero-twist certificate would then address the entire family at the unframed level, once the transcription and Reidemeister soundness are established.

The remaining tasks are independent confirmation of the box convention and drawing/collar identification, and geometric soundness. This lemma by itself proves neither the blow-down framing nor any earlier transition of Figure 2.


## Explicit uniform combinatorial certificate (prompt 2)

The cut is through the four directed edges G-over→H-over, L-over→Q-over, R-over→L-under and K-under→N-over in the transcription of D. The cyclic order of ends is A-start, B-end, A-end, B-start, where A is oriented from the upper horizontal to the middle box strand, and B from the bottom box strand to the top box strand. The three box strands are oriented (−,−,+) in top-to-bottom order relative to the left-to-right braid coordinate.

Restrict to crossings H,I,J,K,L and canonically relabel H=1,I=2,L=3,K=4,J=5. The open oriented arcs are

```text
A = [1, -2, 3]
B = [-3, 4, -5, 2, -1, 5, -4]
positive handedness = [1, 2, 3]
```

[Lean/Tangles.lean](../Lean/Tangles.lean) implements the open face permutation: an internal edge pairs an outgoing signed visit with the next incoming visit on its arc. Boundary darts have no mate, so no certificate face crosses the cut. In R1 and R2 the deleted labels are erased; in R3 the three adjacent pairs are exchanged. Every step canonically renames surviving crossings by first appearance. Inverse moves are checked by replaying the forward deletion from the supplied target. The Python checker separately constructs an exterior vertex with the stated cyclic end order, verifies planarity, and checks each move in the full face permutation.

The braid generators s1,s2 cross adjacent positions with the upper-left strand over; inverses reverse over/under. The positive full twist is (s1 s2)^3, its actual inverse (s2⁻¹ s1⁻¹)^3. Evaluation follows strand identities and records signed visits and handedness, taking orientations into account. Both words are checked pure. Gluing a pure braid on the three selected ends is defined by concatenating its three evaluated strand words with A and B and renaming disjoint crossing labels. The equivalence is generated by elementary local moves, symmetry, transitivity, and general pure-braid gluing; gluing is not a twist-removal axiom.

In [Lean/Figure2.lean](../Lean/Figure2.lean):

- `plus_certificate`: a 24-move replay of one positive full twist to the original right tangle. It includes four temporary R1 insertions, two R1 deletions, four R2 deletions, and fourteen R3 moves.
- `cancellation_certificate`: six R2 deletions cancel the inverse braid attached to the full twist.
- `minus_absorbed`: attach the inverse braid to the positive-twist equivalence, reverse that equivalence, and use the cancellation certificate.
- `arbitrary_twist (n : Int)`: induction on the natural absolute value of n, using pure-braid context closure and the positive or negative one-twist lemma.
- `zero_closure_matches`: rejoin the right tangle and the two outside connectors, recovering the exact original zero-twist signed word up to crossing renaming.
- `final_panel_reduces (m : Int)`: glue the arbitrary-twist equivalence into the closed diagram with exponent −m, then use the existing 43-move zero-twist reduction.

The two finite certificates are kernel checked without axioms; the universal theorems use only propext ([CI run](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47449613622)). This is a genuine induction over every integer, but is a theorem in the explicit combinatorial calculus, not a fully formalized ambient isotopy or Dehn surgery theorem. The framing and earlier panel moves are separate obligations.

## Formal smooth ambient rotation (prompt 5)

[AmbientRotation.lean](../Geometry/KnotGeometry/AmbientRotation.lean) now constructs an actual mathlib `Diffeomorph` of the standard real vector space ℂ × ℝ, with inverse obtained by negating the angle function of squared radius and height. It supplies explicit C^∞ transition functions and an all-integer family with compact cylindrical support, jointly continuous in time. The start, fixed axis, fixed outside, fixed integer-turn core, and straight-strand formulas are kernel checked ([audit 47469274005](https://github.com/JoseBrox/Knot-moves-formalization/actions/runs/47469274005)). The choice of normalized radii/height is immaterial under rescaling; that rescaling and the identification of the marked panel-D tangle with the cylinder hypotheses still have to be formalized. This is a genuine ambient diffeomorphism theorem, not yet a theorem about the surgery manifold of D or a substitute for the relative word certificates.
