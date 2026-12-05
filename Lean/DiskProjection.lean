import Relative

/-!
Exact orthogonal projection of rational polygonal strands. Coordinates
are integers after a common positive scaling of x and y; z is depth,
increasing toward the viewer. A crossing has positive handedness iff
det(over tangent, under tangent) > 0 in x-right, y-down coordinates.
Invalid degeneracies are rejected, not silently discarded.
-/
namespace KnotMoves.DiskProjection

abbrev XY := Int × Int

def sub (a b : XY) : XY := (a.1-b.1,a.2-b.2)
def det (a b : XY) : Int := a.1*b.2-a.2*b.1
def dot (a b : XY) : Int := a.1*b.1+a.2*b.2
def scale (s : Int) (p : XY) : XY := (s*p.1,s*p.2)

structure Point where
  xy : XY
  z : Int
  deriving BEq, DecidableEq, Repr

structure Segment where
  arc : Nat
  idx : Nat
  a : Point
  b : Point
  deriving BEq, DecidableEq, Repr

structure Hit where
  first : Segment
  second : Segment
  t : Int
  u : Int
  den : Int
  xyNum : XY
  overFirst : Bool
  positive : Bool

def unorderedPairs : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x,y)) ++ unorderedPairs xs

def segments (paths : List (List Point)) : List Segment :=
  (List.range paths.length).flatMap fun i =>
    let w := paths.getD i []
    (List.range (w.length-1)).map fun j =>
      ⟨i,j,w.getD j ⟨(0,0),0⟩,w.getD (j+1) ⟨(0,0),0⟩⟩

/-- Outer none = invalid/degenerate. Inner none = disjoint projected
    interiors or the allowed common endpoint of consecutive segments. -/
def intersect (a b : Segment) : Option (Option Hit) :=
  let e := sub a.b.xy a.a.xy
  let f := sub b.b.xy b.a.xy
  let g := sub b.a.xy a.a.xy
  let d := det e f
  if a.arc == b.arc && a.idx + 1 == b.idx then
    if d == 0 && !(decide (dot e f > 0)) then none else some none
  else if d == 0 then
    if det e g != 0 then some none
    else
      let coord : XY → Int := if e.1 == 0 then Prod.snd else Prod.fst
      let x := coord a.a.xy
      let y := coord a.b.xy
      let v := coord b.a.xy
      let w := coord b.b.xy
      if max (min x y) (min v w) ≤ min (max x y) (max v w) then none else some none
  else
    let sign : Int := if d > 0 then 1 else -1
    let den := sign*d
    let t := sign*det g f
    let u := sign*det g e
    if t < 0 ∨ t > den ∨ u < 0 ∨ u > den then some none
    else if t == 0 || t == den || u == 0 || u == den then none
    else
      let z := den*a.a.z+t*(a.b.z-a.a.z)
      let w := den*b.a.z+u*(b.b.z-b.a.z)
      if z == w then none
      else
        let over := decide (z > w)
        some (some ⟨a,b,t,u,den,
          (den*a.a.xy.1+t*e.1,den*a.a.xy.2+t*e.2),
          over,decide (d > 0) == over⟩)

def samePosition (a b : Hit) : Bool :=
  a.xyNum.1*b.den == b.xyNum.1*a.den && a.xyNum.2*b.den == b.xyNum.2*a.den

structure Event where
  idx : Nat
  num : Int
  den : Int
  visit : Int

def ordered (a b : Event) : Bool :=
  if a.idx == b.idx then decide (a.num*b.den ≤ b.num*a.den)
  else decide (a.idx < b.idx)

def collectHits : List (Segment × Segment) → Option (List Hit)
  | [] => some []
  | (a,b) :: ps =>
    match intersect a b with
    | none => none
    | some h =>
      match collectHits ps with
      | none => none
      | some hs => some (match h with | none => hs | some x => x :: hs)

/-- Structural insertion sort. This small, transparent definition avoids
    well-founded merge-sort reduction in kernel computation. -/
def insertSorted (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertSorted le x ys

def sort (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertSorted le x (sort le xs)

def hits (paths : List (List Point)) : Option (List Hit) := do
  let ss := segments paths
  if !(ss.all (fun s => s.a.xy != s.b.xy)) then none else
    let hs ← collectHits (unorderedPairs ss)
    if (unorderedPairs hs).any (fun (a,b) => samePosition a b) then none else some hs

/-- Label crossings in lexicographic segment-pair order, beginning at base. -/
def project (base : Nat) (paths : List (List Point)) : Option Relative.Diagram := do
  let hs ← hits paths
  let indices := List.range hs.length
  let events : List (Nat × Event) := indices.flatMap fun i =>
    match hs[i]? with
    | none => []
    | some h =>
      let n := Int.ofNat (base+i)
      [(h.first.arc, ⟨h.first.idx,h.t,h.den,if h.overFirst then n else -n⟩),
       (h.second.arc, ⟨h.second.idx,h.u,h.den,if h.overFirst then -n else n⟩)]
  let words := (List.range paths.length).map fun i =>
    let es := (events.filter (fun e => e.1 == i)).map Prod.snd
    (es.mergeSort ordered).map Event.visit
  let p := (indices.filter (fun i => (hs[i]?).any (fun h => h.positive))).map (base+·)
  pure ⟨words,[],p⟩

def inside (polygon : List XY) (p : XY) : Bool :=
  (polygon.zip (polygon.drop 1 ++ polygon.take 1)).all fun (a,b) =>
    decide (det (sub b a) (sub p a) > 0)

def interiorVertices (polygon : List XY) (paths : List (List Point)) : Bool :=
  paths.all (fun w => (w.drop 1 |>.reverse |>.drop 1).all (fun p => inside polygon p.xy))

def zIncreasing (paths : List (List Point)) : Bool :=
  (segments paths).all (fun s => decide (s.a.z < s.b.z))

/-- At each common height interval, the difference between two strands
    interpolates linearly between endpoint differences. Nonparallel
    differences, or parallel differences with positive dot product,
    cannot interpolate through zero. -/
def separated (a b : List Point) : Bool :=
  (a.map Point.z == b.map Point.z) &&
    let ds := (a.zip b).map (fun (p,q) => sub p.xy q.xy)
    (ds.zip ds.tail).all (fun (u,v) => det u v != 0 || decide (dot u v > 0))

def embedded (paths : List (List Point)) : Bool :=
  zIncreasing paths && (unorderedPairs paths).all (fun (a,b) => separated a b)

end KnotMoves.DiskProjection
