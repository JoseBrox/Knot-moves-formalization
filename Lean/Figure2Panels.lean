import Figure2
import FramedLinks

/-!
Candidate signed Gauss transcriptions of panels A, B and C at zero twist.
The checked statements below concern the exact words, local reconnection,
and linking/framing arithmetic, not the geometric Kirby move theorem.
-/
namespace KnotMoves.Figure2.Panels

open FramedLinks

-- A and B have the same twist box. The slots are top, middle, bottom.
def upperPre : Word :=
  [26, 7, -27, -26, -25, -24, 23, 22, -21, -20, -19, -18, 17, 16, -15,
   -14, -13, -12, -11, -10, -9, -8]
def upperPost : Word := [1, 2, 3, -4, -5, 6, -7, 27]

def lowerPre : Word := [48, -35, -16, 15, -34, 30, 10]
def lowerMid : Word :=
  [9, -29, 32, -2, 13, 33, 34, 35, 36, -37, -38, 39, 40, 41, 42,
   -43, -44, 45, -46, -47, -48, -32, -49, 28, 29, -30, -31, 12, -1,
   49, -28, 8]
def lowerPost : Word := [11, 31, -33, 14, -17, -36, 47]

def upperWord (top : Word) : Word := (upperPre ++ top ++ upperPost) ++ [-50, 51]
def lowerWord (middle bottom : Word) : Word :=
  (lowerPre ++ bottom ++ lowerMid ++ middle ++ lowerPost) ++ [52, -53]

def middleWord (top middle bottom : Word) : Word :=
  upperPre ++ top ++ upperPost ++ lowerPre ++ bottom ++ lowerMid ++ middle ++ lowerPost

def blue : Word := [50, 53, -52, -51]

def redB : Word :=
  [-3, 18, 37, -40, 21, -22, -41, 46, -45, 44, 25, -6, 5, 24, 43,
   -42, -23, 20, -39, 38, 19, 4]

def positiveB : List Nat :=
  [2, 3, 4, 7, 9, 11, 13, 15, 16, 18, 20, 23, 24, 27, 29, 30, 32,
   34, 36, 38, 39, 41, 44, 45, 46, 47]

def panelA : Diagram :=
  ⟨[upperWord [], lowerWord [] [], blue, redB], [0, 0, 0, 1], positiveB ++ [50, 51]⟩

/-- Independent trace of the middle panel, starting just after its top box slot. -/
def blackB : Word :=
  [1, 2, 3, -4, -5, 6, -7, 27, 48, -35, -16, 15, -34, 30, 10, 9, -29,
   32, -2, 13, 33, 34, 35, 36, -37, -38, 39, 40, 41, 42, -43, -44, 45,
   -46, -47, -48, -32, -49, 28, 29, -30, -31, 12, -1, 49, -28, 8, 11,
   31, -33, 14, -17, -36, 47, 26, 7, -27, -26, -25, -24, 23, 22, -21,
   -20, -19, -18, 17, 16, -15, -14, -13, -12, -11, -10, -9, -8]

def panelB : Diagram := ⟨[blackB, redB], [0, 1], positiveB⟩

def blackC : Word :=
  [8, -9, 12, 17, -15, -6, 3, 19, -22, 23, -1, 2, -19, -20, 21, 22,
   -23, -18, -17, -26, 25, -14, 10, 11, 13, 15, 16, -21, 20, 4, -5,
   -16, 18, -12, 14, 24, -29, -10, 9, -8, -11, -28, 27, -13, -7,
   1, -2, -3, -4, 5, 6, 7]

def redC : Word := [-24, -25, 26, -27, 28, 29]

def positiveC : List Nat :=
  [4, 5, 8, 9, 10, 12, 13, 14, 15, 17, 20, 21, 25, 26, 27, 28]

def panelC : Diagram := ⟨[blackC, redC], [0, 1], positiveC⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem panel_words_valid :
    valid panelA = true ∧ valid panelB = true ∧ valid panelC = true := by decide

theorem matrix_A :
    matrix panelA = [[0, 0, 1, 0], [0, 0, -1, 1], [1, -1, 0, 0], [0, 1, 0, 1]] := by
  decide

theorem matrix_B : matrix panelB = [[0, 1], [1, 1]] := by decide
theorem matrix_C : matrix panelC = [[0, 1], [1, 1]] := by decide

/-- Local reconnection is independent of every word in the three twist slots.
    This is a word identity, with no well-formedness or topology claim for
    arbitrary slot words. -/
theorem uniform_reconnection (top middle bottom : Word) :
    spliceWords (upperWord top) (lowerWord middle bottom) =
      middleWord top middle bottom := by
  unfold upperWord lowerWord
  rw [splice_capped]
  simp [middleWord, List.append_assoc]

theorem middle_zero_matches : rebase (middleWord [] [] []) 22 = blackB := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem bridge_splice_matches :
    (hopfSplice panelA 50 53 52 51).map (fun d => rebaseFirst d 22) = some panelB := by
  decide

/-- A positive or negative pure full twist contributes zero to the
    upper/lower crossing sum: the middle and bottom orientations oppose.
    The existing evaluator uses the simultaneous reverse orientations,
    which have the same crossing handedness. -/
def bridgeBlockSum (g : Tangles.Braid) : Int :=
  let s := Tangles.evaluate g
  crossingSum s.positive (s.words.getD 0 []) (s.words.getD 1 [] ++ s.words.getD 2 [])

theorem bridge_block_sums : bridgeBlockSum fullPlus = 0 ∧ bridgeBlockSum fullMinus = 0 := by
  decide

/-- The three pairs at the red component, in the chosen orientation.
    They certify the local visit pattern, not a spanning-disk theorem. -/
theorem red_pattern :
    noSelfCrossings redC = true ∧
    mixedPair blackC redC 24 (-29) = true ∧
    mixedPair blackC redC (-28) 27 = true ∧
    mixedPair blackC redC (-26) 25 = true := by decide

theorem blowdown_coefficient :
    blowDownFraming 0 (linking positiveC blackC redC) = -1 := by decide

#print axioms panel_words_valid
#print axioms matrix_A
#print axioms matrix_B
#print axioms matrix_C
#print axioms uniform_reconnection
#print axioms middle_zero_matches
#print axioms bridge_splice_matches
#print axioms bridge_block_sums
#print axioms red_pattern
#print axioms blowdown_coefficient

end KnotMoves.Figure2.Panels
