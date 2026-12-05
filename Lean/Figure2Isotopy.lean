import Figure2Panels
import Detour

/-! Relative B→C certificate, keeping the six twist-box endpoints fixed.
    Both C components are reoriented to agree with B. -/
namespace KnotMoves.Figure2.Isotopy

open Panels
open Detour (Move)

def boundary : List Nat := [0,4,1,2,3,5]

def bRaw : Relative.Diagram :=
  let i := position 9 blackB
  let j := position 11 blackB
  ⟨[blackB.take i,(blackB.drop i).take (j-i),blackB.drop j],[redB],positiveB⟩

def cRaw : Relative.Diagram :=
  let z := FramedLinks.rebase blackC (position (-7) blackC)
  let i := position (-6) z
  let j := position (-16) z
  ⟨[(z.drop j).reverse,((z.drop i).take (j-i)).reverse,(z.take i).reverse],
    [redC.reverse],positiveC⟩

def b : Relative.Diagram := Detour.canonical bRaw
def c : Relative.Diagram := Detour.canonical cRaw

def common : Relative.Diagram :=
  ⟨[[1, 2, 3, -4, 5, 6, 7, -8, 9], [-10, 11, -12, 13, -5, 14, -3, -15, -16, 17, 18, 10, -9, -19, -1, 16, -17, 20], [19, 8, -7, -21, -14, 4, -22, 12, -11, -18, -20]],
    [[-13, 22, 15, -2, 21, -6]], [2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22]⟩

def bChunks : List (List Detour.Move × Relative.Diagram) :=
  [([.pass 1 4 5 [(40, 0)], .pass 2 20 7 [(-12, 0), (0, 2), (0, 3)], .pass 2 5 4 [(-4, 1)]], ⟨[[1, 2, 3, -4, 5, -6, 7, -8, 9, -10, 11], [12, -13, 14, -2, 15, -16, -17, 18, 19, 20, 21, -22, -23, 24, -25, -26, -9, -14, -27, 28, 13, 29, -11, -30, -1, 27, -28, 31], [30, -32, 26, 8, -5, 33, 34, -35, -36, -37, -38, -15, 32, 10, -29, -12, -31]],
    [[-34, -20, 25, -24, 23, -7, 6, 22, -21, -33, 36, -18, 17, 37, 4, -3, 38, 16, -19, 35]], [2, 3, 4, 5, 8, 10, 11, 12, 13, 14, 15, 17, 18, 20, 23, 24, 25, 26, 33, 36, 38]⟩),
   ([.face 3 (9, false), .pass 2 7 5 [(19, 1)], .face 3 (18, true)], ⟨[[1, 2, 3, -4, 5, -6, 7, 8, -9, -10, 11], [12, -13, 14, -2, -15, -16, 17, 18, 19, 20, 21, -22, -23, 24, -25, -8, -26, -14, -27, 28, 13, 29, -11, -30, -1, 27, -28, 31], [30, -32, 9, 26, -5, 33, -18, 34, 32, 10, -29, -12, -31]],
    [[-34, -19, -20, 25, -24, 23, -7, 6, 22, -21, -33, -17, 16, 4, -3, 15]], [2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 23, 24, 25, 26, 33]⟩),
   ([.face 2 (19, true), .pass 1 6 3 [(31, 0)], .face 3 (12, true)], ⟨[[1, 2, 3, -4, 5, -6, 7, 8, -9, -10, 11], [-12, 13, 14, -2, -15, -16, 17, -18, -19, 20, -21, -8, -22, -14, -23, 24, 25, 12, -11, -26, -1, 23, -24, 27], [26, -28, 9, 22, -5, -17, 29, 30, 28, 10, -13, -25, -27]],
    [[-30, 21, -20, 19, -7, 6, 18, -29, 16, 4, -3, 15]], [2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 29]⟩),
   ([.pass 1 3 3 [(-4, 1)], .pass 1 8 5 [(-28, 1), (28, 1), (2, 0), (-22, 0)], .pass 2 5 5 [(5, 0), (-5, 0)]], ⟨[[1, 2, 3, -4, -5, 6, 7, -8, 9, -10, 11], [-12, 13, -14, -6, 15, -16, -17, 18, -19, -2, -20, 21, 22, 12, -11, -23, -1, 20, -21, 24], [23, 10, -7, -15, 5, 14, -13, -22, -24]],
    [[-18, 17, -9, 8, 16, 4, -3, 19]], [3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 17, 18, 19]⟩),
   ([.pass 1 5 2 [(-8, 0), (9, 1)], .face 3 (7, false), .face 2 (8, false)], ⟨[[1, 2, 3, -4, -5, 6, -7, 8, 9, -10, 11], [-12, 13, -14, 15, -9, 16, -17, -2, -18, 19, 20, 12, -11, -21, -1, 18, -19, 22], [21, 10, -15, -6, 5, 14, -13, -20, -22]],
    [[-16, -8, 7, 4, -3, 17]], [3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩),
   ([.pass 1 12 3 [(-13, 0), (13, 1), (-18, 0)], .pass 1 14 3 [(-10, 1), (-20, 0), (-18, 0)], .pass 1 14 3 [(-13, 1), (13, 0), (-18, 0)]], ⟨[[1, 2, -3, -4, 5, -6, 7, 8, -9], [-10, 11, -12, 13, 14, -8, 15, -16, -1, 17, -18, 19, 20, 10, -13, -21, -17, 18, -19, 22], [9, -14, -5, 4, 21, 12, -11, -20, -22]],
    [[-15, -7, 6, 3, -2, 16]], [2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16]⟩),
   ([.pass 0 6 2 [(-16, 0), (16, 1)], .pass 3 1 2 [(-14, 1), (21, 0)], .pass 1 14 3 [(-7, 1), (7, 0), (1, 0)]], ⟨[[1, 2, 3, -4, 5, 6, 7, -8, 9], [-10, 11, -12, 13, 14, -6, -15, -2, -16, 17, 18, 10, -9, -19, -1, 16, -17, 20], [19, 8, -13, -21, -5, 4, -22, 12, -11, -18, -20]],
    [[-14, 21, 22, -3, 15, -7]], [3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 22]⟩),
   ([.pass 1 5 4 [(5, 1), (-4, 0), (22, 1), (-17, 0)], .pass 2 2 3 [(7, 1), (-7, 0), (-6, 1)]], common)]

def cChunks : List (List Detour.Move × Relative.Diagram) :=
  [([.pass 1 4 5 [(-22, 0), (-6, 0)], .pass 2 4 4 [(4, 0), (-14, 1), (14, 0)], .pass 1 8 6 [(5, 1), (-3, 0), (-21, 0)]], ⟨[[1, -2, 3, -4, 5, -6, 7, 8, -9], [10, 11, -12, -13, 14, -8, 15, -16, -3, -17, 18, 12, -11, -19, 20, -21, 17, -18, 19, 22], [9, -14, -5, 4, 13, -10, -22, -20, 21]],
    [[-15, -7, 6, 16, 2, -1]], [1, 2, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16]⟩),
   ([.pass 3 2 3 [(-14, 1), (13, 0), (-17, 0)], .pass 1 18 2 [(-18, 1), (18, 1)], .pass 2 1 3 [(6, 1), (-13, 0), (13, 1)]], ⟨[[1, 2, -3, 4, 5, 6, -7], [8, 9, -10, -11, -5, 12, 13, -2, -14, -15, 16, 10, -9, 17, -18, -19, 15, -16, 20, 18], [7, -6, -21, -13, 3, -22, 11, -8, -17, -20, 19]],
    [[-12, -4, 22, 14, -1, 21]], [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 22]⟩),
   ([.pass 1 7 3 [(-1, 1), (1, 0), (-16, 0)], .pass 2 1 3 [(-11, 1), (4, 1), (-4, 0)], .pass 2 7 3 [(-10, 1), (10, 0), (18, 0)]], ⟨[[1, 2, -3, 4, 5, 6, -7], [8, -9, 10, -11, 12, -6, 13, -14, -1, -15, 16, 17, 9, -8, -18, -19, 15, -16, 20, 18], [7, -12, -5, -21, 3, -22, 11, -10, -17, -20, 19]],
    [[-13, 21, -4, 22, -2, 14]], [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 22]⟩),
   ([.pass 1 13 3 [(-7, 1), (7, 0), (1, 0)], .pass 0 0 3 [(-17, 1), (17, 1), (15, 0)], .pass 2 2 3 [(7, 1), (-14, 0), (14, 1)]], ⟨[[1, 2, 3, -4, 5, 6, 7, -8, 9], [-10, 11, -12, -6, 13, 14, -15, -16, 17, -2, 18, 10, -9, -19, 16, -17, -1, 20], [19, 8, -7, -21, -14, 4, -22, 12, -11, -18, -20]],
    [[-13, -5, 22, -3, 15, 21]], [3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22]⟩),
   ([.pass 3 0 2 [(7, 0), (-12, 1)], .pass 1 12 2 [(6, 1), (-21, 0)], .pass 0 4 4 [(4, 0), (-15, 0), (15, 1), (16, 0)]], ⟨[[1, 2, 3, -4, 5, 6, 7, 8, -9], [-10, 11, -12, 13, 14, -6, -15, -16, 17, -2, 18, 10, -19, -8, 16, -17, -1, 20], [9, 19, -21, -14, -5, 4, -22, 12, -11, -18, -20]],
    [[-13, 22, -3, 15, -7, 21]], [3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 22]⟩),
   ([.pass 0 0 3 [(-8, 1), (-15, 1), (15, 0)], .face 3 (5, true), .pass 2 0 2 [(-8, 1), (8, 0)]], ⟨[[1, 2, 3, -4, 5, 6, 7, -8, 9], [-10, 11, -12, 13, -5, 14, -15, -2, -16, 17, 18, 10, -9, -19, -1, 16, -17, 20], [19, 8, -21, -6, -14, 4, -22, 12, -11, -18, -20]],
    [[-13, 22, -3, 15, -7, 21]], [3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 22]⟩),
   ([.pass 0 4 3 [(4, 0), (-3, 1), (-2, 0)], .pass 1 5 4 [(5, 1), (-4, 0), (22, 1), (-17, 0)], .pass 2 2 3 [(7, 1), (-7, 0), (-6, 1)]], common)]


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b_planar : Detour.planar boundary b = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem c_planar : Detour.planar boundary c = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem b_certificate : Detour.checkChain boundary b bChunks = some common := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem c_certificate : Detour.checkChain boundary c cChunks = some common := by decide

theorem middle_to_bottom_relative : Detour.Isotopy boundary b c :=
  .trans (Detour.chain_sound _ _ _ _ b_certificate)
    (.symm (Detour.chain_sound _ _ _ _ c_certificate))

/-- The box lies on the top/middle/bottom directed edges of B.
    The orientation pattern is (+,+,-), the simultaneous reversal of
    the evaluator's (-,-,+), so handedness is unchanged. -/
def close (g : Tangles.Braid) (t : Relative.Diagram) : FramedLinks.Diagram :=
  let s := Tangles.evaluate g
  let n := g.length
  let a := Tangles.shift n (t.arcs.getD 0 [])
  let b := Tangles.shift n (t.arcs.getD 1 [])
  let c := Tangles.shift n (t.arcs.getD 2 [])
  ⟨[a ++ (s.words.getD 2 []).reverse ++ b ++ s.words.getD 1 [] ++ c ++ s.words.getD 0 []] ++
    t.cycles.map (Tangles.shift n), [0,1], s.positive ++ t.positive.map (fun x => x+n)⟩

/-- Closure is a general gluing rule: the same pure braid on the
    six marked endpoints and the transported surgery coefficients. -/
inductive ClosedIsotopy : FramedLinks.Diagram → FramedLinks.Diagram → Prop where
  | glue (g : Tangles.Braid) (hg : Tangles.isPure g = true)
      {t u : Relative.Diagram}
      (ht : t.arcs.length = 3 ∧ t.cycles.length = 1)
      (hu : u.arcs.length = 3 ∧ u.cycles.length = 1) :
      Detour.Isotopy boundary t u → ClosedIsotopy (close g t) (close g u)

theorem middle_to_bottom_any_pure (g : Tangles.Braid) (hg : Tangles.isPure g = true) :
    ClosedIsotopy (close g b) (close g c) :=
  .glue g hg (by decide) (by decide) middle_to_bottom_relative

def closedKey (d : FramedLinks.Diagram) : Relative.Diagram :=
  Detour.canonical ⟨[],d.components,d.positive⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem b_zero_matches : closedKey (close [] b) = closedKey panelB := by decide +kernel

def reversedC : FramedLinks.Diagram :=
  ⟨[(FramedLinks.rebase blackC (position (-7) blackC)).reverse,redC.reverse],[0,1],positiveC⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem c_zero_matches : closedKey (close [] c) = closedKey reversedC := by decide +kernel

def commonBlack : Word :=
  [1, 2, 3, -4, 5, 6, 7, -8, 9, -10, 11, -12, 13, -5, 14, -3, -15, -16, 17, 18, 10, -9, -19, -1, 16, -17, 20, 19, 8, -7, -21, -14, 4, -22, 12, -11, -18, -20]
def commonRed : Word := [-13, 22, 15, -2, 21, -6]
def commonPositive : List Nat := [2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22]

theorem common_zero_matches :
    close [] common = ⟨[commonBlack,commonRed],[0,1],commonPositive⟩ := by decide

#print axioms b_planar
#print axioms c_planar
#print axioms b_certificate
#print axioms c_certificate
#print axioms middle_to_bottom_relative
#print axioms middle_to_bottom_any_pure
#print axioms b_zero_matches
#print axioms c_zero_matches
#print axioms common_zero_matches

end KnotMoves.Figure2.Isotopy
