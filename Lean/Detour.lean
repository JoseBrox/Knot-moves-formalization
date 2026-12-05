import Relative

/-!
Checked relative over/underpass rerouting. All crossings of the removed
arc have the same over/under status. Delete them, retain its two marked
endpoints, and follow a simple dual-face path in the remaining planar
ribbon graph. The checker constructs, rather than guesses, the new word.
The geometric lemma and its hypotheses are in docs/DETOUR.md.
-/
namespace KnotMoves.Detour

open Relative (Diagram)

/-- A signed crossing visit with incoming/outgoing port 0/1.
    Visit 0 denotes the exterior vertex or a marked terminal. -/
abbrev Dart := Int × Nat

structure Edge where
  a : Dart
  b : Dart
  word : Nat
  index : Nat

structure Graph where
  edges : List Edge
  boundary : List Nat
  positive : List Nat

def words (t : Diagram) : List Word := t.arcs ++ t.cycles

def boundaryOK (b : List Nat) (k : Nat) : Bool :=
  b.length == 2*k && distinct b && b.all (fun n => decide (n < 2*k))

def wordEdges (k i : Nat) (w : Word) : List Edge :=
  let starts : List Dart :=
    if i < k then (0,2*i) :: w.map (fun x => (x,1))
    else (w.reverse.headD 0,1) :: (w.take (w.length-1)).map (fun x => (x,1))
  let ends : List Dart :=
    w.map (fun x => (x,0)) ++ if i < k then [(0,2*i+1)] else []
  ((starts.zip ends).zipIdx).map (fun ((a,b),j) => ⟨a,b,i,j⟩)

/-- The selected edge is split at two degree-one vertices. -/
def graph (boundary : List Nat) (t : Diagram) (gap : Option (Nat × Nat)) : Graph :=
  let es := ((words t).zipIdx).flatMap (fun (w,i) => wordEdges t.arcs.length i w)
  let n := boundary.length
  let es := es.flatMap fun e =>
    if gap == some (e.word,e.index) then
      [{ e with b := (0,n) }, { e with a := (0,n+1) }]
    else [e]
  ⟨es,boundary,t.positive⟩

def edge? (g : Graph) (d : Dart) : Option Edge :=
  g.edges.find? (fun e => e.a == d || e.b == d)

def mate? (g : Graph) (d : Dart) : Option Dart :=
  (edge? g d).map (fun e => if e.a == d then e.b else e.a)

def rotate? (g : Graph) (d : Dart) : Option Dart :=
  if d.1 != 0 then
    some (-d.1, if g.positive.contains d.1.natAbs == decide (d.1 > 0) then d.2 else 1-d.2)
  else if d.2 < g.boundary.length then
    ((g.boundary.zip (g.boundary.drop 1 ++ g.boundary.take 1)).find?
      (fun p => p.1 == d.2)).map (fun p => (0,p.2))
  else some d

def next? (g : Graph) (d : Dart) : Option Dart :=
  (mate? g d).bind (rotate? g)

def faceAux (g : Graph) (start : Dart) : Nat → Dart → Option (List Dart)
  | 0, _ => none
  | n+1, d => do
    let e ← next? g d
    if e == start then some [d]
    else
      let f ← faceAux g start n e
      some (d :: f)

def face (g : Graph) (d : Dart) : Option (List Dart) :=
  faceAux g d (2*g.edges.length) d

def faceCount (g : Graph) : Nat → List Dart → Option Nat
  | _, [] => some 0
  | 0, _ :: _ => none
  | n+1, d :: ds => do
    let f ← face g d
    if !distinct f then none else
      let c ← faceCount g n (ds.filter (fun x => !f.contains x))
      some (c+1)

/-- This checker is specialized to tangles with open arcs and exactly
    one closed component. Every open fragment reaches the exterior,
    and the closed component must meet an open one in the projection. -/
def connected (t : Diagram) : Bool :=
  !t.arcs.isEmpty && t.cycles.length == 1 &&
    (t.cycles.headD []).any (fun x => t.arcs.flatten.contains (-x))

def planar (boundary : List Nat) (t : Diagram) : Bool :=
  let g := graph boundary t none
  let ds := g.edges.flatMap (fun e => [e.a,e.b])
  Relative.valid t && connected t && boundaryOK boundary t.arcs.length &&
    distinct ds &&
    faceCount g ds.length ds == some ((words t).flatten.length/2+t.arcs.length+1)

def terminal (g : Graph) (d : Dart) : Bool :=
  d.1 == 0 && decide (g.boundary.length ≤ d.2)

/-- The crossed edge is in the current face, and no face is visited
    twice. No marked terminal edge may be crossed. -/
def route (g : Graph) (finish : Dart) : List Dart → Dart → List Dart → Bool
  | [], d, seen =>
    match face g d with
    | none => false
    | some f => f.contains finish && !seen.any (fun e => f.contains e)
  | e :: es, d, seen =>
    match face g d, mate? g e with
    | some f, some m =>
      f.contains e && !seen.any (fun v => f.contains v) &&
        !terminal g e && !terminal g m && route g finish es m (d :: seen)
    | _, _ => false

def rebaseCycle (w : Word) : Word :=
  FramedLinks.rebase w (position (w.foldl min (w.headD 0)) w)

/-- Renaming by first occurrence, then rebasing cyclic components.
    This is not a Reidemeister move; the crossing labels are arbitrary. -/
def canonical (t : Diagram) : Diagram :=
  let u := Relative.normalize t
  { u with cycles := u.cycles.map rebaseCycle }

structure Edit where
  word : Nat
  index : Nat
  visits : Word

def insertEdits (i : Nat) (w : Word) (es : List Edit) : Word :=
  (List.range (w.length+1)).flatMap fun j =>
    ((es.filter (fun e => e.word == i && e.index == j)).flatMap Edit.visits) ++
      (match w[j]? with | none => [] | some x => [x])

/-- Replace a nonempty uniform pass, identified by word, offset, length,
    with an explicitly certified dual path of the erased graph. -/
def reroute (boundary : List Nat) (t : Diagram) (i j len : Nat)
    (path : List Dart) : Option Diagram := do
  let ws := words t
  let w := ws.getD i []
  let old := (w.drop j).take len
  let over := decide (old.headD 0 > 0)
  if !Relative.valid t || !connected t || !boundaryOK boundary t.arcs.length ||
     !(decide (i < ws.length)) || len == 0 || old.length != len ||
     !old.all (fun x => decide (x > 0) == over) then none else
    let ls := old.map Int.natAbs
    let erase := fun v : Word => v.filter (fun x => !ls.contains x.natAbs)
    let base : Diagram := ⟨t.arcs.map erase,t.cycles.map erase,
      t.positive.filter (fun x => !ls.contains x)⟩
    let baseWs := words base
    let off := (erase (w.take j)).length
    let gap := if i ≥ t.arcs.length && off == (baseWs.getD i []).length then 0 else off
    if !Relative.valid base || !connected base then none else
      let g := graph boundary base (some (i,gap))
      let b := boundary.length
      if !route g (0,b+1) path (0,b) [] then none else
        let n := (ws.flatten.map Int.natAbs).foldl max 0
        let entries ← (path.zipIdx (n+1)).mapM fun (d,k) => do
          let e ← edge? g d
          let x := if over then Int.ofNat k else -Int.ofNat k
          pure ((⟨e.word,e.index,[-x]⟩ : Edit), x, over != (e.a == d))
        let es := entries.map (fun (e,_,_) => e) ++
          [⟨i,gap,entries.map (fun (_,x,_) => x)⟩]
        let q := base.positive ++ entries.filterMap (fun (_,x,p) => if p then some x.natAbs else none)
        let ws := (baseWs.zipIdx).map (fun (v,k) => insertEdits k v es)
        let out := canonical ⟨ws.take t.arcs.length,ws.drop t.arcs.length,q⟩
        if Relative.valid out && connected out then some out else none

inductive Move where
  | face (k : Nat) (d : Tangles.Dart)
  | pass (i j len : Nat) (path : List Dart)

def step (boundary : List Nat) (t : Diagram) : Move → Option Diagram
  | .face k d => do
    let u ← Relative.step t k d
    let u := canonical u
    if connected t && connected u then some u else none
  | .pass i j len path => reroute boundary t i j len path

/-- Diagrammatic isotopy generated by elementary disk moves and the
    independently specified over/underpass rule. For realized input
    diagrams with this boundary, each rule has a geometric proof. -/
inductive Isotopy (boundary : List Nat) : Diagram → Diagram → Prop where
  | refl (t : Diagram) : Isotopy boundary t t
  | symm {t u : Diagram} : Isotopy boundary t u → Isotopy boundary u t
  | trans {t u v : Diagram} : Isotopy boundary t u → Isotopy boundary u v → Isotopy boundary t v
  | move {t u : Diagram} {m : Move} : step boundary t m = some u → Isotopy boundary t u

def run (b : List Nat) (t : Diagram) : List Move → Option Diagram
  | [] => some t
  | m :: ms => (step b t m).bind (fun u => run b u ms)

theorem run_sound (b : List Nat) (ms : List Move) (t u : Diagram)
    (h : run b t ms = some u) : Isotopy b t u := by
  induction ms generalizing t with
  | nil =>
    simp [run] at h
    subst u
    exact .refl _
  | cons m ms ih =>
    cases hs : step b t m with
    | none => simp [run, hs] at h
    | some v => exact .trans (.move hs) (ih v (by simpa [run, hs] using h))

/-- Small explicit checkpoints avoid nested recomputation in the kernel. -/
def checkChain (b : List Nat) (t : Diagram) : List (List Move × Diagram) → Option Diagram
  | [] => some t
  | (ms,u) :: cs => if run b t ms = some u then checkChain b u cs else none

theorem chain_sound (b : List Nat) (cs : List (List Move × Diagram)) (t u : Diagram)
    (h : checkChain b t cs = some u) : Isotopy b t u := by
  induction cs generalizing t with
  | nil =>
    simp [checkChain] at h
    subst u
    exact .refl _
  | cons c cs ih =>
    rcases c with ⟨ms,v⟩
    by_cases hs : run b t ms = some v
    · exact .trans (run_sound b ms t v hs) (ih v (by simpa [checkChain, hs] using h))
    · simp [checkChain, hs] at h

end KnotMoves.Detour
