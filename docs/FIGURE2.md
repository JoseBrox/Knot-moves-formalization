# Figure 2: source and provisional transcription

## Source and reading

Selman Akbulut, *Cappell–Shaneson homotopy spheres are standard*, Annals of Mathematics 171 (2010), 2171–2175. See the [author's preprint](https://www.selmanakbulut.com/papers/cs.pdf), p. 2 (proof text and Figure 1), p. 4 (Figure 2), and the [journal version](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n3-p18-p.pdf), pp. 2172–2173. The submitted scan matches the preprint's Figure 2. The two versions were visually compared. Kirby's cited calculus: R. Kirby, *A calculus for framed links in S³*, Invent. Math. 45 (1978), 35–56.

Name the panels A (top), B (middle), C (bottom left), D (bottom right). According to the proof text, the initial dotted-circle replacement is interior surgery; the top-to-middle transition follows reverse surgery on a zero-framed handle. B→C is labeled isotopy. C→D is blow-down of the red +1-framed unknot. D is described as a −1-framed unknot. These are source-confirmed claims, not yet independently verified geometric moves. In particular A→B must not be encoded as arbitrary deletion of zero-framed circles.

The number −m is a twist parameter, not another surgery coefficient. Its exact full-twist convention and the identity of the strands must be confirmed. At m=0 the box contains no crossings.

## Candidate tracing of D, m=0

Coordinates are approximate pixels in the original 791×900 supplied image (origin top-left). Use the linked preprint to cross-check. The lower-right panel occupies roughly x=435–700, y=658–837. The image is not redistributed. The letters below name **crossings**, not panels. The orientation begins on the long upper horizontal strand going right, just before H. At each crossing, `o` means over (unbroken arc), `u` means under (interrupted arc). The handedness convention is the sign of det(tangent over, tangent under) in image coordinates (y down); do not confuse this with the over/under visit encoding.

| Label | Approx. (x,y) | Handedness | Landmark |
| --- | --- | --- | --- |
| A | 464,681 | − | Leftmost upper crossing |
| B | 483,695 | − | Horizontal / left descending arc |
| C | 504,693 | − | Horizontal / first tall hairpin |
| D | 513,693 | + | Horizontal / second tall hairpin |
| E | 537,692 | + | Horizontal / inner hairpin return |
| F | 545,692 | − | Horizontal / outer hairpin return |
| G | 569,690 | − | Horizontal / large top arch return |
| H | 630,688 | + | Horizontal / right cap left leg |
| I | 651,688 | + | Horizontal / right cap right leg |
| J | 649,700 | − | Right cap / upper small curl |
| K | 667,718 | − | Right cap / lower small curl |
| L | 687,721 | + | Right outer arc / lower cap |
| M | 598,723 | + | Top of twist bundle / rising diagonal |
| N | 613,730 | + | Top of twist bundle / descending diagonal |
| O | 590,743 | + | Middle of twist bundle / rising diagonal |
| P | 585,752 | − | Bottom of twist bundle / rising diagonal |
| Q | 611,750 | + | Middle of twist bundle / descending diagonal |
| R | 608,755 | − | Bottom of twist bundle / descending diagonal |
| S | 494,750 | − | Left descending arc / outer hairpin |
| T | 497,762 | + | Left descending arc / inner hairpin |
| U | 486,797 | + | Lower left / inner return |
| V | 475,803 | − | Lower left / outer return |
| W | 473,819 | − | Lower left curl / descending arc |

The single oriented cyclic traversal is:

```text
Ho Iu Lo Qo Ou Fu Co So Vu Wo Au Bo Su Tu Uo Vo Wu
Ru Qu Nu Mo Oo Po Uu To Do Eu Pu Ro Lu Ko Ju Io Hu
Jo Ku No Mu Gu Ao Bu Cu Du Eo Fo Go
```

The machine-readable canonical form in [Lean/KnotMoves.lean](../Lean/KnotMoves.lean) uses integer labels A=1,…,W=23, positive for over visits, negative for under visits, and a separate list of positive handedness labels. All 23 labels occur exactly once over and once under. The three twist-box positions are between Lo/Qo (middle, right to left), Ro/Lu (bottom, left to right), and Ku/No (top, right to left). These positions and the orientation of the strands are candidates for independent review.

## Rotation system

Number visits i from 0. Darts 2i and 2i+1 are incoming and outgoing. Pair each outgoing dart with the next incoming dart cyclically. For a positive-handed crossing the clockwise vertex rotation is (over-out, under-out, over-in, under-in); for negative handedness reverse that cyclic order. The face successor is vertex rotation after edge pairing.

The candidate has V=23, E=46, F=25, so the connected orientable ribbon graph has Euler characteristic 2. This is a useful exact consistency check but does not prove that the visual transcription is correct. The independent checker also verifies planarity after each nonempty intermediate word.

A monogon permits type I; a bigon with opposite handedness and consistent over/under levels permits type II; a triangle with three distinct crossings, six different visits and one each of the top/top, bottom/bottom, and mixed edges permits type III. A certificate lists the number of face edges and a starting dart. The remaining face darts are reconstructed by the successor permutation. These are the combinatorial rules being checked; formal geometric soundness is still outstanding.

## Parameter approach (combinatorial certificate verified)

The three box strands and the single upper horizontal strand cross a prospective separating sphere. A general explicit ambient-isotopy lemma is proved in [TWIST.md](TWIST.md). Independently of that lemma, [Lean/Figure2.lean](../Lean/Figure2.lean) now gives a kernel-checked combinatorial reduction for every integer exponent. Its right tangle uses precisely the crossings H,I,J,K,L, with the three box endpoints and the upper horizontal endpoint. The published journal figure was reinspected and corroborates the four-end cut; external independent visual review and the formal geometric soundness of the calculus remain open. Framing is transported, not identified with writhe.

## Reconstructed control diagrams

All four codes are displayed with their independent Spherogram redraws in the [README](../README.md); see [CONTROL.md](CONTROL.md) for the exact graphical round trip and source comparison.

## Remaining visual work

Independently retrace D, including the crowded crossings at left and the exact box boundary. Candidate traces of all three earlier panels, including their component framings, twist slots, signs, and the disappearing blue bridge, are now recorded in [PANELS.md](PANELS.md). Independently review their crossings and the proposed surgery hypotheses before claiming full transitions. An unknot label or determinant calculation cannot replace a Reidemeister certificate.
