# Absorbing full twists at a three-to-one tangle

**Status:** general geometric lemma, proved below on paper; application to the printed twist box is a candidate, and Lean formalization is open. This is not a finite-exponent search or an additional axiom in the formal code.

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

The next tasks are to verify the box convention from the source or an authoritative reference, provide an independently reviewed drawing/collar identification, and formalize the geometric lemma or an equivalent parametrized combinatorial certificate. This lemma by itself proves neither the blow-down framing nor any earlier transition of Figure 2.
