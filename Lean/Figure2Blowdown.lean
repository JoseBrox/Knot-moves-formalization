import Figure2Panels
import DiskProjection

/-!
Panel C: exact three-dimensional PL crossing-disk twist projection and
the local Reidemeister certificates, with the printed parameter box cut out.
The surgery interpretation of the disk twist remains a geometric obligation.
-/
namespace KnotMoves.Figure2.Blowdown

open Panels
open DiskProjection

def polygon : List XY :=
  [(2700,-1500),(2700,1500),(0,3000),(-2700,1500),(-2700,-1500),(0,-3000)]

/-- The endpoints are ordered under-to-over; the base xy vectors are
    in units 1/3 and the five scaling factors in units 1/100. All xy
    coordinates are scaled by 300. -/
def endpoints : List (XY × XY × XY) :=
  [((0,-3000),(2700,-1500),(9,-19)),
   ((0,3000),(2700,1500),(19,23)),
   ((-2700,-1500),(-2700,1500),(-17,-4))]

def quarterTurn (p : XY) : Nat → XY
  | 0 => p
  | k + 1 =>
    let q := quarterTurn p k
    (-q.2,q.1)

def scales : List Int := [69,81,71,76,88]

def twistedPaths : List (List Point) :=
  endpoints.map fun (a,b,p) =>
    [⟨a,0⟩] ++ (List.range 5).map (fun i =>
      ⟨scale (scales.getD i 0) (quarterTurn p i),Int.ofNat (i+1)⟩) ++ [⟨b,6⟩]

def basePaths : List (List Point) :=
  endpoints.map fun (a,b,p) =>
    [⟨a,0⟩,⟨scale 69 p,1⟩,⟨scale 88 p,5⟩,⟨b,6⟩]

def projection : Relative.Diagram :=
  ⟨[[-30,-31,-32,-33,-35,34,36,30],[-38,37,-36,31],[-37,-34,32,33,35,38]],
    [],[30,31,32,34,35,36,37,38]⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem disk_geometry_checks :
    interiorVertices polygon basePaths = true ∧
    interiorVertices polygon twistedPaths = true ∧
    embedded basePaths = true ∧ embedded twistedPaths = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem base_projection :
    project 30 basePaths = some ⟨[[],[],[]],[],[]⟩ := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem twist_projection : project 30 twistedPaths = some projection := by decide +kernel

/-- In the all-under-to-over orientation the handedness sums are +2
    for each pair, i.e. -2 in the conventional oriented crossing sign. -/
theorem twist_pair_signs :
    FramedLinks.crossingSum projection.positive (projection.arcs.getD 0 []) (projection.arcs.getD 1 []) = 2 ∧
    FramedLinks.crossingSum projection.positive (projection.arcs.getD 0 []) (projection.arcs.getD 2 []) = 2 ∧
    FramedLinks.crossingSum projection.positive (projection.arcs.getD 1 []) (projection.arcs.getD 2 []) = 2 := by decide

def blackPairs : List (Int × Int) := [(24,-29),(-26,25),(-28,27)]

/-- The red circle is oriented clockwise; the black outgoing tangent
    enters its right side iff det(red tangent, black tangent) > 0. -/
def enters (x : Int) : Bool :=
  decide (x < 0) == positiveC.contains x.natAbs

theorem disk_pattern :
    FramedLinks.noSelfCrossings redC = true ∧
    blackPairs.all (fun (a,b) =>
      FramedLinks.mixedPair blackC redC a b && enters a && !enters b) = true ∧
    (blackPairs.flatMap (fun (a,b) => [-a,-b])).length = redC.length ∧
    redC.all (fun x => (blackPairs.flatMap (fun (a,b) => [-a,-b])).contains x) = true := by decide

def replacePair (a b : Int) (v : Word) : Word → Word
  | [] => []
  | x :: xs =>
    if x == a && xs.head? == some b then v ++ xs.tail
    else x :: replacePair a b v xs

/-- The first black arc is oriented over-to-under, so reverse that word
    and change the sign of precisely its mixed crossings. -/
def orientedProjection : Relative.Diagram :=
  let a := projection.arcs.getD 0 []
  let ls := Tangles.labels projection.arcs.flatten
  let p := ls.filter (fun x =>
    projection.positive.contains x != ((a.filter (fun y => y.natAbs == x)).length % 2 == 1))
  ⟨[a.reverse,projection.arcs.getD 1 [],projection.arcs.getD 2 []],[],p⟩

def spliced : Word :=
  ((blackPairs.zip orientedProjection.arcs).foldl
    (fun w ((a,b),v) => replacePair a b v w) blackC)

def splicedPositive : List Nat :=
  (positiveC.filter (fun x => decide (x < 24))) ++
    DiskProjection.sort (fun a b => decide (a ≤ b)) orientedProjection.positive

def blownWord : Word :=
  [8,-9,12,17,-15,-6,3,19,-22,23,-1,2,-19,-20,21,22,-23,-18,-17,
   -38,37,-36,31,-14,10,11,13,15,16,-21,20,4,-5,-16,18,-12,14,
   30,36,34,-35,-33,-32,-31,-30,-10,9,-8,-11,-37,-34,32,33,35,38,-13,-7,1,-2,-3,-4,5,6,7]

def blownPositive : List Nat := [4,5,8,9,10,12,13,14,15,17,20,21,30,33,37,38]

theorem splice_projection :
    spliced = blownWord ∧ splicedPositive = blownPositive := by decide

/-- Cut immediately after the three fixed box edges, with arcs starting
    after the top, middle and bottom passage respectively. -/
def cutThree (w : Word) (p : List Nat) : Relative.Diagram :=
  let z := FramedLinks.rebase w (position (-7) w)
  let i := position (-6) z
  let j := position (-16) z
  Relative.normalize ⟨[z.take i,(z.drop i).take (j-i),z.drop j],[],p⟩

def postBlow : Relative.Diagram := cutThree blownWord blownPositive
def leftBoxD : Relative.Diagram := cutThree initial positive

theorem box_edges :
    [(-13,-7),(-15,-6),(-5,-16)].all (fun (a,b) =>
      FramedLinks.adjacent blownWord a b && FramedLinks.adjacent initial a b) = true := by decide

def blowCertificate : List (Nat × Tangles.Dart) :=
  [(2,(-30,true)),(3,(-21,true)),(2,(-22,true)),(2,(21,true)),
   (2,(20,true)),(3,(22,true)),(1,(23,true))]

def blowCheckpoints : List ((Nat × Tangles.Dart) × Relative.Diagram) :=
  [((2,(-30,true)), ⟨[[-1, 2, -3, -4, -5, 6, 7, 1, 8, -9, 10, 11, -12], [-7, 4, 13, -14, 15, -2, 3, -13, -16, 17, 14, -15, -18, -11, -19, 20, -21, 22, -23, 24, 25, 26, 12, 27, -17, 16, 5, -6], [-27, 18, -10, 23, 28, 21, 29, -30, -22, -28, -24, 9, -8, -25, -20, -29, 30, 19, -26]], [], [5, 6, 8, 9, 10, 11, 12, 16, 17, 19, 20, 23, 24, 26, 28]⟩),
   ((3,(-21,true)), ⟨[[-1, 2, -3, -4, -5, 6, 7, 1, 8, -9, 10, 11, -12], [-7, 4, 13, -14, 15, -2, 3, -13, -16, 17, 14, -15, -18, -11, -19, 20, 21, -22, -23, 24, 25, 26, 12, 27, -17, 16, 5, -6], [-27, 18, -10, 23, 22, 28, 29, -30, -28, -21, -24, 9, -8, -25, -20, -29, 30, 19, -26]], [], [5, 6, 8, 9, 10, 11, 12, 16, 17, 19, 20, 23, 24, 26, 28]⟩),
   ((2,(-22,true)), ⟨[[-1, 2, -3, -4, -5, 6, 7, 1, 8, -9, 10, 11, -12], [-7, 4, 13, -14, 15, -2, 3, -13, -16, 17, 14, -15, -18, -11, -19, 20, 21, 22, 23, 24, 12, 25, -17, 16, 5, -6], [-25, 18, -10, 26, 27, -28, -26, -21, -22, 9, -8, -23, -20, -27, 28, 19, -24]], [], [5, 6, 8, 9, 10, 11, 12, 16, 17, 19, 20, 22, 24, 26]⟩),
   ((2,(21,true)), ⟨[[-1, 2, -3, -4, -5, 6, 7, 1, 8, -9, 10, 11, -12], [-7, 4, 13, -14, 15, -2, 3, -13, -16, 17, 14, -15, -18, -11, -19, 20, 21, 22, 12, 23, -17, 16, 5, -6], [-23, 18, -10, 24, 25, -26, -24, 9, -8, -21, -20, -25, 26, 19, -22]], [], [5, 6, 8, 9, 10, 11, 12, 16, 17, 19, 20, 22, 24]⟩),
   ((2,(20,true)), ⟨[[-1, 2, -3, -4, -5, 6, 7, 1, 8, -9, 10, 11, -12], [-7, 4, 13, -14, 15, -2, 3, -13, -16, 17, 14, -15, -18, -11, -19, 20, 12, 21, -17, 16, 5, -6], [-21, 18, -10, 22, 23, -24, -22, 9, -8, -23, 24, 19, -20]], [], [5, 6, 8, 9, 10, 11, 12, 16, 17, 19, 20, 22]⟩),
   ((3,(22,true)), ⟨[[-1, 2, -3, -4, -5, 6, 7, 1, 8, -9, 10, 11, -12], [-7, 4, 13, -14, 15, -2, 3, -13, -16, 17, 14, -15, -18, -11, -19, 20, 12, 21, -17, 16, 5, -6], [-21, 18, -10, 22, 23, -23, -24, 9, -8, 24, -22, 19, -20]], [], [5, 6, 8, 9, 10, 11, 12, 16, 17, 19, 20, 23]⟩),
   ((1,(23,true)), leftBoxD)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem blow_certificate : Relative.checkChain postBlow blowCheckpoints = some leftBoxD := by decide +kernel

theorem post_blown_relative : Relative.Equiv postBlow leftBoxD :=
  Relative.chain_sound _ _ _ blow_certificate

/-- Any pure braid in the three unchanged slots, in particular either
    integer full-twist power, preserves the relative reduction. Both
    coefficients are -1, after the separate blow-down arithmetic. -/
theorem post_blown_any_pure (g : Tangles.Braid) (hg : Tangles.isPure g = true) :
    Relative.ClosureEquiv (Relative.closeThree g (-1) [] postBlow)
      (Relative.closeThree g (-1) [] leftBoxD) :=
  .glue g (-1) [] hg (by decide) (by decide) (by decide) (by decide) post_blown_relative

#print axioms disk_geometry_checks
#print axioms base_projection
#print axioms twist_projection
#print axioms twist_pair_signs
#print axioms disk_pattern
#print axioms splice_projection
#print axioms box_edges
#print axioms blow_certificate
#print axioms post_blown_relative
#print axioms post_blown_any_pure

end KnotMoves.Figure2.Blowdown
