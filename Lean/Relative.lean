import FramedLinks

/-!
Relative signed Gauss diagrams with ordered open arcs and cyclic components.
An interior face never uses an open boundary edge. The elementary calculus
and the context operations are combinatorial; geometric soundness is P8.
-/
namespace KnotMoves.Relative

open Tangles (Dart labels reindex reindexSigns level exchange Braid isPure evaluate shift)

structure Diagram where
  arcs : List Word
  cycles : List Word
  positive : List Nat
  deriving BEq, DecidableEq, Repr

def normalize (t : Diagram) : Diagram :=
  let ls := labels (t.arcs ++ t.cycles).flatten
  ⟨t.arcs.map (List.map (reindex ls)), t.cycles.map (List.map (reindex ls)),
    reindexSigns ls t.positive⟩

def valid (t : Diagram) : Bool :=
  let w := (t.arcs ++ t.cycles).flatten
  wellFormed w && distinct t.positive &&
    t.positive.all (fun x => (labels w).contains x)

def pairs (t : Diagram) : List (Int × Int) :=
  t.arcs.flatMap (fun w => w.zip w.tail) ++
    t.cycles.flatMap (fun w => w.zip (w.drop 1 ++ w.take 1))

def mate? (t : Diagram) (d : Dart) : Option Dart :=
  if d.2 then ((pairs t).find? (fun p => p.1 == d.1)).map (fun p => (p.2, false))
  else ((pairs t).find? (fun p => p.2 == d.1)).map (fun p => (p.1, true))

def rotate (t : Diagram) (d : Dart) : Dart :=
  (-d.1, if t.positive.contains d.1.natAbs == decide (d.1 > 0) then d.2 else !d.2)

def face (t : Diagram) : Nat → Dart → Option (List Dart × Dart)
  | 0, d => some ([], d)
  | k + 1, d => do
    let e ← mate? t d
    let (ds, last) ← face t k (rotate t e)
    pure (d :: ds, last)

def step (t : Diagram) (k : Nat) (d : Dart) : Option Diagram := do
  if !valid t || !(k == 1 || k == 2 || k == 3) then none else
    let (f, last) ← face t k d
    let ls := f.map (fun x => x.1.natAbs)
    if last != d || !distinct f || !distinct ls then none else
      let es ← f.mapM (fun x => (mate? t x).map (fun y => (x.1, y.1)))
      let levels := es.map level
      let erase := fun w : Word => w.filter (fun x => !ls.contains x.natAbs)
      let reduced := normalize ⟨t.arcs.map erase, t.cycles.map erase, t.positive⟩
      if k == 1 && levels == [1] then some reduced
      else if k == 2 && levels.contains 0 && levels.contains 2 &&
          !(t.positive.contains (ls.getD 0 0) == t.positive.contains (ls.getD 1 0)) then
        some reduced
      else if k == 3 && distinct (es.flatMap (fun e => [e.1, e.2])) &&
          levels.contains 0 && levels.contains 1 && levels.contains 2 then
        some (normalize ⟨t.arcs.map (List.map (exchange es)),
          t.cycles.map (List.map (exchange es)), t.positive⟩)
      else none

inductive Equiv : Diagram → Diagram → Prop where
  | refl (t : Diagram) : Equiv t t
  | symm {t u : Diagram} : Equiv t u → Equiv u t
  | trans {t u v : Diagram} : Equiv t u → Equiv u v → Equiv t v
  | move {t u : Diagram} {k : Nat} {d : Dart} : step t k d = some u → Equiv t u

def run (t : Diagram) : List (Nat × Dart) → Option Diagram
  | [] => some t
  | (k, d) :: ms => (step t k d).bind (fun u => run u ms)

theorem run_sound (ms : List (Nat × Dart)) (t u : Diagram)
    (h : run t ms = some u) : Equiv t u := by
  induction ms generalizing t with
  | nil =>
    simp [run] at h
    subst u
    exact .refl _
  | cons m ms ih =>
    rcases m with ⟨k, d⟩
    cases hs : step t k d with
    | none => simp [run, hs] at h
    | some v => exact .trans (.move hs) (ih v (by simpa [run, hs] using h))

/-- Verify a move sequence against explicit intermediate checkpoints.
    Checking small steps separately prevents large nested reductions. -/
def checkChain (t : Diagram) : List ((Nat × Dart) × Diagram) → Option Diagram
  | [] => some t
  | ((k,d),u) :: cs => if step t k d = some u then checkChain u cs else none

theorem chain_sound (cs : List ((Nat × Dart) × Diagram)) (t u : Diagram)
    (h : checkChain t cs = some u) : Equiv t u := by
  induction cs generalizing t with
  | nil =>
    simp [checkChain] at h
    subst u
    exact .refl _
  | cons c cs ih =>
    rcases c with ⟨⟨k,d⟩,v⟩
    by_cases hs : step t k d = some v
    · exact .trans (.move hs) (ih v (by simpa [checkChain, hs] using h))
    · simp [checkChain, hs] at h

/-- The first three arcs are oriented (-,-,+) from left to right.
    Attach an explicitly evaluated pure braid on their left or right ends.
    Other arcs and closed components are unchanged, apart from renaming. -/
def attachSide (left : Bool) (g : Braid) (t : Diagram) : Diagram :=
  let s := evaluate g
  let n := g.length
  let arcs := (List.range t.arcs.length).map fun i =>
    let w := shift n (t.arcs.getD i [])
    if i < 3 then
      let v := s.words.getD i []
      let v := if i == 2 then v else v.reverse
      if left == (i == 2) then v ++ w else w ++ v
    else w
  normalize ⟨arcs, t.cycles.map (shift n), s.positive ++ t.positive.map (fun x => x+n)⟩

/-- A symbolic layered tangle: l and r copies of the SAME braid on the
    two disjoint ends of the first three arcs, with the indicated core. -/
structure Layered where
  l : Nat
  core : Diagram
  r : Nat

/-- The two fold rules regroup an adjacent layer into the core by the
    explicit evaluator, not by an assumed braid identity. Context closure
    and regrouping are general rules for the indicated endpoint gluing. -/
inductive LayeredEquiv (g : Braid) : Layered → Layered → Prop where
  | refl (t : Layered) : LayeredEquiv g t t
  | symm {t u : Layered} : LayeredEquiv g t u → LayeredEquiv g u t
  | trans {t u v : Layered} : LayeredEquiv g t u → LayeredEquiv g u v → LayeredEquiv g t v
  | core (l r : Nat) {t u : Diagram} : Equiv t u → LayeredEquiv g ⟨l,t,r⟩ ⟨l,u,r⟩
  | foldLeft (l r : Nat) (t : Diagram) (hg : isPure g = true) (h : 3 ≤ t.arcs.length) :
      LayeredEquiv g ⟨l+1,t,r⟩ ⟨l,attachSide true g t,r⟩
  | foldRight (l r : Nat) (t : Diagram) (hg : isPure g = true) (h : 3 ≤ t.arcs.length) :
      LayeredEquiv g ⟨l,t,r+1⟩ ⟨l,attachSide false g t,r⟩

theorem transfer (g : Braid) (t : Diagram) (hg : isPure g = true)
    (ha : 3 ≤ t.arcs.length) (h : Equiv (attachSide true g t) (attachSide false g t))
    (n r : Nat) : LayeredEquiv g ⟨n,t,r⟩ ⟨0,t,r+n⟩ := by
  induction n generalizing r with
  | zero => simpa using LayeredEquiv.refl (g := g) ⟨0,t,r⟩
  | succ n ih =>
    have h₁ := LayeredEquiv.foldLeft n r t hg ha
    have h₂ := LayeredEquiv.core (g := g) n r h
    have h₃ := LayeredEquiv.symm (LayeredEquiv.foldRight n r t hg ha)
    have h₄ := ih (r+1)
    have e : r + 1 + n = r + (n + 1) := by omega
    rw [e] at h₄
    exact .trans h₁ (.trans h₂ (.trans h₃ h₄))

/-- Close three open arcs by a pure braid in the complementary disk.
    Arc 0 runs from top to middle, arc 1 from middle to bottom,
    arc 2 from bottom to top. The braid directions are (-,-,+). -/
def closeThree (g : Braid) (f : Int) (fs : List Int) (t : Diagram) : FramedLinks.Diagram :=
  let s := evaluate g
  let n := g.length
  let a := shift n (t.arcs.getD 0 [])
  let b := shift n (t.arcs.getD 1 [])
  let c := shift n (t.arcs.getD 2 [])
  ⟨[a ++ (s.words.getD 1 []).reverse ++ b ++ s.words.getD 2 [] ++
      c ++ (s.words.getD 0 []).reverse] ++ t.cycles.map (shift n),
    f :: fs, s.positive ++ t.positive.map (fun x => x+n)⟩

/-- Ordinary relative isotopy survives this specified complementary braid
    gluing, with transported surgery coefficients. This is a general
    combinatorial context rule, not yet a geometric isotopy theorem. -/
inductive ClosureEquiv : FramedLinks.Diagram → FramedLinks.Diagram → Prop where
  | glue (g : Braid) (f : Int) (fs : List Int) (hg : isPure g = true)
      {t u : Diagram} (ht : t.arcs.length = 3) (hu : u.arcs.length = 3)
      (hct : t.cycles.length = fs.length) (hcu : u.cycles.length = fs.length) :
      Equiv t u → ClosureEquiv (closeThree g f fs t) (closeThree g f fs u)

end KnotMoves.Relative
