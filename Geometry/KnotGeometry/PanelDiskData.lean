import KnotGeometry.PanelDisks

/-! Exact rational subdivision witnesses, derived from the verified
polygon coordinates. Every entry is independently checked by Lean. -/

noncomputable section
namespace KnotGeometry.PanelDisks

open PolygonRealization GraphDisks
open Figure2Realizations

def gridA : Rectangle :=
  ⟨20, 40, 80, 210,
   [⟨(1/12), .one, .interval 80 90⟩,
    ⟨(1/12), .one, .interval 90 100⟩,
    ⟨(5/6), .one, .interval 100 200⟩,
    ⟨-1, .one, .interval 200 210⟩,
    ⟨(11/12), .interval 20 40, .interval 80 90⟩,
    ⟨(-25/12), .interval 20 40, .interval 90 100⟩,
    ⟨(-5/6), .interval 20 40, .interval 100 200⟩,
    ⟨2, .interval 20 40, .interval 200 210⟩],
   [20,40], [80,90,100,200,210 ]⟩

def partsA : Data :=
  [[[⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,(1/6),.outside⟩, ⟨(1/6),(1/3),.outside⟩, ⟨(1/3),(1/2),.outside⟩, ⟨(1/2),1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,(14/17),.outside⟩, ⟨(14/17),(16/17),.outside⟩, ⟨(16/17),1,.outside⟩],
    [⟨0,(1/2),.outside⟩, ⟨(1/2),1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.hit (1/2) true⟩],
    [⟨0,1,.outside⟩]],
   [[⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,(1/2),.outside⟩, ⟨(1/2),1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,(1/8),.outside⟩, ⟨(1/8),1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,(1/2),.outside⟩, ⟨(1/2),1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.noHit⟩],
    [⟨0,1,.hit (10/23) false⟩],
    [⟨0,1,.noHit⟩],
    [⟨0,1,.outside⟩]],
   [[⟨0,(5/6),.noHit⟩, ⟨(5/6),(11/12),.noHit⟩, ⟨(11/12),1,.noHit⟩],
    [⟨0,1,.noHit⟩],
    [⟨0,1,.noHit⟩],
    [⟨0,1,.noHit⟩],
    [⟨0,1,.noHit⟩],
    [⟨0,1,.noHit⟩],
    [⟨0,1,.noHit⟩],
    [⟨0,1,.noHit⟩]],
   [[⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩]]]

def expectedA (c e : Nat) : List ℚ :=
  if c == 0 && e == 44 then [(1/2)] else
  if c == 1 && e == 69 then [(10/23)] else []

def xPiecesA : List Piece := [⟨20,40,.noHit⟩]

def yPiecesA : List Piece := [⟨80,90,.noHit⟩, ⟨90,100,.noHit⟩, ⟨100,200,.noHit⟩, ⟨200,210,.noHit⟩]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem panelA_disk_check : checkPanel panelA gridA 2 partsA expectedA = true := by decide +kernel

theorem panelA_intersections (e : E panelA) (hn : e.1.val ≠ 2) (t : Time) :
    onDisk gridA (linkMap panelA (sampleLink panelA e t)) ↔
      ∃ r ∈ expectedA e.1.val e.2.val, t.val=(r : ℝ) :=
  panel_intersection _ _ _ _ _ panelA_disk_check e hn t

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem panelA_disk_boundary (p : R3) :
    perimeter gridA p ↔ ∃ q : Parameter panelA, q.1.val=2 ∧ linkMap panelA q=p :=
  panel_perimeter _ _ _ _ _ panelA_disk_check xPiecesA yPiecesA
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p

def gridC : Rectangle :=
  ⟨30, 80, 100, 120,
   [⟨-1, .interval 30 40, .one⟩,
    ⟨2, .interval 50 60, .one⟩,
    ⟨(-1/2), .interval 60 70, .one⟩,
    ⟨(-1/2), .interval 70 80, .one⟩,
    ⟨(3/2), .interval 30 40, .interval 100 110⟩,
    ⟨(-3/2), .interval 40 50, .interval 100 110⟩,
    ⟨(1/2), .interval 60 70, .interval 100 110⟩,
    ⟨(-3/2), .interval 70 80, .interval 100 110⟩,
    ⟨(1/2), .interval 30 40, .interval 110 120⟩,
    ⟨(3/2), .interval 40 50, .interval 110 120⟩,
    ⟨-2, .interval 50 60, .interval 110 120⟩,
    ⟨1, .interval 70 80, .interval 110 120⟩],
   [30,40,50,60,70,80], [100,110,120 ]⟩

def partsC : Data :=
  [[[⟨0,(1/3),.outside⟩, ⟨(1/3),(2/3),.outside⟩, ⟨(2/3),1,.outside⟩],
    [⟨0,(1/3),.outside⟩, ⟨(1/3),1,.outside⟩],
    [⟨0,(1/3),.outside⟩, ⟨(1/3),(1/2),.outside⟩, ⟨(1/2),(2/3),.outside⟩, ⟨(2/3),1,.outside⟩],
    [⟨0,(2/3),.outside⟩, ⟨(2/3),1,.outside⟩],
    [⟨0,(1/2),.outside⟩, ⟨(1/2),1,.outside⟩],
    [⟨0,(1/3),.outside⟩, ⟨(1/3),(2/3),.outside⟩, ⟨(2/3),1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,(7/9),.outside⟩, ⟨(7/9),(8/9),.outside⟩, ⟨(8/9),1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.noHit⟩],
    [⟨0,1,.hit (1/2) true⟩],
    [⟨0,1,.noHit⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,(1/2),.outside⟩, ⟨(1/2),1,.outside⟩],
    [⟨0,(1/4),.outside⟩, ⟨(1/4),(1/2),.outside⟩, ⟨(1/2),(3/4),.outside⟩, ⟨(3/4),1,.outside⟩],
    [⟨0,(1/2),.outside⟩, ⟨(1/2),1,.outside⟩],
    [⟨0,(1/3),.outside⟩, ⟨(1/3),(2/3),.outside⟩, ⟨(2/3),1,.outside⟩],
    [⟨0,(1/2),.outside⟩, ⟨(1/2),1,.outside⟩],
    [⟨0,(1/2),.outside⟩, ⟨(1/2),1,.outside⟩],
    [⟨0,(1/3),.outside⟩, ⟨(1/3),1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,(1/3),.outside⟩, ⟨(1/3),(2/3),.outside⟩, ⟨(2/3),1,.outside⟩],
    [⟨0,(1/2),.outside⟩, ⟨(1/2),1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,(1/2),.hit (2/5) false⟩, ⟨(1/2),1,.noHit⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,(1/3),.outside⟩, ⟨(1/3),(2/3),.outside⟩, ⟨(2/3),1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.noHit⟩],
    [⟨0,1,.hit (1/3) true⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,(1/5),.outside⟩, ⟨(1/5),1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,1,.outside⟩],
    [⟨0,(2/3),.outside⟩, ⟨(2/3),1,.outside⟩],
    [⟨0,(1/3),.outside⟩, ⟨(1/3),1,.outside⟩],
    [⟨0,(2/3),.outside⟩, ⟨(2/3),1,.outside⟩]],
   [[⟨0,1,.noHit⟩],
    [⟨0,1,.noHit⟩],
    [⟨0,(1/2),.noHit⟩, ⟨(1/2),1,.noHit⟩],
    [⟨0,1,.noHit⟩],
    [⟨0,1,.noHit⟩],
    [⟨0,1,.noHit⟩],
    [⟨0,(1/3),.noHit⟩, ⟨(1/3),(2/3),.noHit⟩, ⟨(2/3),1,.noHit⟩],
    [⟨0,1,.noHit⟩],
    [⟨0,(1/2),.noHit⟩, ⟨(1/2),1,.noHit⟩],
    [⟨0,1,.noHit⟩]]]

def expectedC (c e : Nat) : List ℚ :=
  if c == 0 && e == 33 then [(1/2)] else
  if c == 0 && e == 58 then [(2/5)] else
  if c == 0 && e == 67 then [(1/3)] else []

def xPiecesC : List Piece := [⟨30,40,.noHit⟩, ⟨40,50,.noHit⟩, ⟨50,60,.noHit⟩, ⟨60,70,.noHit⟩, ⟨70,80,.noHit⟩]

def yPiecesC : List Piece := [⟨100,110,.noHit⟩, ⟨110,120,.noHit⟩]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem panelC_disk_check : checkPanel panelC gridC 1 partsC expectedC = true := by decide +kernel

theorem panelC_intersections (e : E panelC) (hn : e.1.val ≠ 1) (t : Time) :
    onDisk gridC (linkMap panelC (sampleLink panelC e t)) ↔
      ∃ r ∈ expectedC e.1.val e.2.val, t.val=(r : ℝ) :=
  panel_intersection _ _ _ _ _ panelC_disk_check e hn t

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem panelC_disk_boundary (p : R3) :
    perimeter gridC p ↔ ∃ q : Parameter panelC, q.1.val=1 ∧ linkMap panelC q=p :=
  panel_perimeter _ _ _ _ _ panelC_disk_check xPiecesC yPiecesC
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p

#print axioms panelA_disk_check
#print axioms panelC_disk_check
#print axioms panelA_intersections
#print axioms panelC_intersections
#print axioms panelA_disk_boundary
#print axioms panelC_disk_boundary

end KnotGeometry.PanelDisks
