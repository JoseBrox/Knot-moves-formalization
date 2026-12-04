import Tangles

/-!
Bottom-right panel of Figure 2, all integer twist exponents, in the
open/closed signed-Gauss-diagram calculus. Transcription and geometric
interpretation are documented separately.
-/
namespace KnotMoves.Figure2

open Tangles

def right : Tangle :=
  ⟨[1, -2, 3], [-3, 4, -5, 2, -1, 5, -4], [1, 2, 3]⟩

def outside : Tangle :=
  ⟨[17, -15, -6, 3, 19, -22, 23, -1, 2, -19, -20, 21, 22, -23, -18, -17,
    -14, 13, 15, 16, -21, 20, 4, -5, -16, 18],
   [14, -13, -7, 1, -2, -3, -4, 5, 6, 7],
   [4, 5, 13, 14, 15, 17, 20, 21]⟩

def fullPlus : Braid := [.s1, .s2, .s1, .s2, .s1, .s2]
def fullMinus : Braid := [.s2Inv, .s1Inv, .s2Inv, .s1Inv, .s2Inv, .s1Inv]

theorem plus_pure : isPure fullPlus = true := by decide
theorem minus_pure : isPure fullMinus = true := by decide

/-- Four temporary R1 insertions are checked by the inverse deletion. -/
def plusCertificate : List Move :=
  [.fwd 3 (-9, true),
   .fwd 3 (-10, true),
   .fwd 2 (-10, true),
   .fwd 3 (-8, true),
   .fwd 3 (-6, false),
   .fwd 3 (-4, false),
   .fwd 2 (-9, false),
   .rev 1 (-3, true)
     ⟨[1, -2, -3, 3, 4, 5, -6, -7, 8], [-8, 7, -4, 2, -1, -5, 6], [1, 2, 4, 7, 8]⟩,
   .fwd 3 (-3, false),
   .fwd 3 (-2, false),
   .fwd 2 (-4, true),
   .rev 1 (-7, false)
     ⟨[-1, 2, -3, 1, -4, -5, 6], [-6, 5, 3, 7, -7, -2, 4], [2, 3, 5, 6]⟩,
   .fwd 3 (-7, true),
   .fwd 3 (-1, true),
   .fwd 1 (-2, true),
   .fwd 3 (-6, true),
   .rev 1 (-3, false)
     ⟨[-1, 2, 3, -3, -4, -5, 6], [-6, 7, 4, -2, 1, 5, -7], [1, 2, 4, 6]⟩,
   .fwd 3 (-3, true),
   .fwd 3 (-4, true),
   .fwd 2 (-4, true),
   .rev 1 (-6, true)
     ⟨[1, -2, 3, -1, 4], [-4, 5, -3, -6, 6, 2, -5], [2, 3, 4]⟩,
   .fwd 3 (-6, false),
   .fwd 3 (-1, false),
   .fwd 1 (-2, false)]

def cancellationCertificate : List Move :=
  [.fwd 2 (-8, false), .fwd 2 (-11, true), .fwd 2 (-7, true),
   .fwd 2 (-6, false), .fwd 2 (-6, false), .fwd 2 (-5, false)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem plus_certificate : replay (attach fullPlus right) plusCertificate = some right := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cancellation_certificate :
    replay (attach fullMinus (attach fullPlus right)) cancellationCertificate = some right := by
  decide

theorem plus_absorbed : Equiv (attach fullPlus right) right :=
  replay_sound _ _ _ plus_certificate

theorem minus_absorbed : Equiv (attach fullMinus right) right :=
  .trans (.symm (.whisker fullMinus minus_pure plus_absorbed))
    (replay_sound _ _ _ cancellation_certificate)

def twisted (n : Int) : Tangle :=
  if n < 0 then power fullMinus right n.natAbs else power fullPlus right n.natAbs

/-- An induction over arbitrary integer exponents, not finite testing. -/
theorem arbitrary_twist (n : Int) : Equiv (twisted n) right := by
  unfold twisted
  split
  · exact power_equiv fullMinus right minus_pure minus_absorbed _
  · exact power_equiv fullPlus right plus_pure plus_absorbed _

def original : Closed := ⟨initial, positive⟩
def circle : Closed := ⟨[], []⟩

theorem outside_valid : valid outside = true := by decide
theorem zero_closure_matches : same (close outside right) original = true := by decide

/-- Printed label -m. The framing is not modeled in this theorem. -/
def panelD (m : Int) : Closed := close outside (twisted (-m))

theorem final_panel_reduces (m : Int) : ClosedEquiv (panelD m) circle :=
  .trans (.glue outside outside_valid (arbitrary_twist (-m)))
    (.trans (.reindex zero_closure_matches)
      (.trans (.moves zeroTwist_reduces) (.reindex (by decide))))

#print axioms plus_certificate
#print axioms cancellation_certificate
#print axioms arbitrary_twist
#print axioms final_panel_reduces

end KnotMoves.Figure2
