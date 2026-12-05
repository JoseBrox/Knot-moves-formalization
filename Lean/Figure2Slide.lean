import Figure2Blowdown

/-!
Slide the symbolic twist box through the six-crossing sweep in D.
The four-arc core is obtained by cutting the six specified crossings
from the actual signed diagram, not by declaring a commuting rule.
-/
namespace KnotMoves.Figure2.Slide

def sweep : Relative.Diagram :=
  Relative.normalize ⟨[[14,-13],[17,-15],[-16,18],[-18,-17,-14,13,15,16]],
    [],[13,14,15,17]⟩

def plusLeft : List (Nat × Tangles.Dart) :=
  [(3,(-8,true)),(3,(-2,true)),(3,(-3,true)),(3,(7,true)),(3,(1,true)),(3,(2,true))]
def plusRight : List (Nat × Tangles.Dart) :=
  [(3,(4,true)),(3,(3,true)),(3,(5,true)),(3,(4,true)),(3,(8,true)),(3,(9,true))]
def minusLeft : List (Nat × Tangles.Dart) :=
  [(3,(-2,true)),(3,(1,true)),(3,(-3,true)),(3,(2,true)),(3,(-8,true)),(3,(-5,false))]
def minusRight : List (Nat × Tangles.Dart) :=
  [(3,(-8,true)),(3,(-4,true)),(3,(-3,true)),(3,(8,false)),(3,(-9,true)),(3,(-5,true))]

def plusCommon : Relative.Diagram :=
  ⟨[[-1,-2,3,-4,5,6],[-7,2,8,-9,10,-6],[-5,-10,-11,12,1,7],[-3,-8,-12,11,9,4]],
    [],[1,3,4,5,7,8,9,10]⟩
def minusCommon : Relative.Diagram :=
  ⟨[[1,2,3,-4,-5,-6],[-1,7,8,4,-9,-10],[10,6,-11,-8,12,-2],[-3,-12,-7,11,5,9]],
    [],[1,3,4,5,7,9]⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem slide_plus_certificates :
    Relative.run (Relative.attachSide true fullPlus sweep) plusLeft = some plusCommon ∧
    Relative.run (Relative.attachSide false fullPlus sweep) plusRight = some plusCommon := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem slide_minus_certificates :
    Relative.run (Relative.attachSide true fullMinus sweep) minusLeft = some minusCommon ∧
    Relative.run (Relative.attachSide false fullMinus sweep) minusRight = some minusCommon := by decide +kernel

theorem slide_plus : Relative.Equiv
    (Relative.attachSide true fullPlus sweep) (Relative.attachSide false fullPlus sweep) :=
  .trans (Relative.run_sound _ _ _ slide_plus_certificates.1)
    (.symm (Relative.run_sound _ _ _ slide_plus_certificates.2))

theorem slide_minus : Relative.Equiv
    (Relative.attachSide true fullMinus sweep) (Relative.attachSide false fullMinus sweep) :=
  .trans (Relative.run_sound _ _ _ slide_minus_certificates.1)
    (.symm (Relative.run_sound _ _ _ slide_minus_certificates.2))

def block (m : Int) : Tangles.Braid := if m < 0 then fullMinus else fullPlus

/-- This is an all-integer statement in the layered relative calculus.
    Both signs have explicit 12-move R3 witnesses; transfer is induction,
    not a bound on the number of copies. -/
theorem slide_integer (m : Int) :
    Relative.LayeredEquiv (block m) ⟨m.natAbs,sweep,0⟩ ⟨0,sweep,m.natAbs⟩ := by
  unfold block
  split
  · simpa using Relative.transfer fullMinus sweep minus_pure (by decide) slide_minus m.natAbs 0
  · simpa using Relative.transfer fullPlus sweep plus_pure (by decide) slide_plus m.natAbs 0

/-- Reassemble the untwisted sweep and its outside connectors in the
    actual orientation of D. The two sets of cut edges are explicit. -/
def top : Word := [14,-13]
def middle : Word := [17,-15]
def bottom : Word := [-16,18]
def diagonal : Word := [-18,-17,-14,13,15,16]
def connector1 : Word := [-7,1,-2,-3,-4,5,6,7,8,-9,12]
def connector2 : Word := [-6,3,19,-22,23,-1,2,-19,-20,21,22,-23]
def connector3 : Word := [-21,20,4,-5]
def connector4 : Word := [-12,11,-10,9,-8,10,-11]

theorem sweep_matches :
    Tangles.same ⟨top ++ connector1 ++ middle ++ connector2 ++ diagonal ++ connector3 ++
      bottom ++ connector4,positive⟩ ⟨FramedLinks.rebase initial 36,positive⟩ = true ∧
    sweep = Relative.normalize ⟨[top,middle,bottom,diagonal],[],[13,14,15,17]⟩ := by decide +kernel

#print axioms slide_plus_certificates
#print axioms slide_minus_certificates
#print axioms slide_integer
#print axioms sweep_matches

end KnotMoves.Figure2.Slide
