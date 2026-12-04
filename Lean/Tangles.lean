import KnotMoves

/-!
Open two-arc Gauss diagrams. The four boundary ends, in cyclic order,
are A-start, B-end, A-end, B-start. We check local face moves entirely
inside the tangle, and glue explicitly evaluated pure three-strand braids.
Geometric soundness of the combinatorial calculus is a separate obligation.
-/
namespace KnotMoves.Tangles

structure Tangle where
  a : Word
  b : Word
  positive : List Nat
  deriving BEq, DecidableEq, Repr

def labels (w : Word) : List Nat :=
  (w.map Int.natAbs).foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def labelIndex (n : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if n == x then 1 else labelIndex n xs + 1

def signed (n : Nat) (x : Int) : Int :=
  if x < 0 then -(Int.ofNat n) else Int.ofNat n

def reindex (ls : List Nat) (x : Int) : Int := signed (labelIndex x.natAbs ls) x

def reindexSigns (ls p : List Nat) : List Nat :=
  (ls.filter (fun x => p.contains x)).map (fun x => labelIndex x ls)

/-- Canonical renaming by first occurrence, discarding signs of removed crossings. -/
def normalize (t : Tangle) : Tangle :=
  let ls := labels (t.a ++ t.b)
  ⟨t.a.map (reindex ls), t.b.map (reindex ls), reindexSigns ls t.positive⟩

def valid (t : Tangle) : Bool :=
  wellFormed (t.a ++ t.b) && distinct t.positive &&
  t.positive.all (fun x => (labels (t.a ++ t.b)).contains x)

abbrev Dart := Int × Bool

def pairs (t : Tangle) : List (Int × Int) :=
  t.a.zip t.a.tail ++ t.b.zip t.b.tail

/-- Boundary darts have no mate in this checker. A move cannot use an
    edge crossing the boundary of the open tangle. -/
def mate? (t : Tangle) (d : Dart) : Option Dart :=
  if d.2 then
    ((pairs t).find? (fun p => p.1 == d.1)).map (fun p => (p.2, false))
  else
    ((pairs t).find? (fun p => p.2 == d.1)).map (fun p => (p.1, true))

def rotate (t : Tangle) (d : Dart) : Dart :=
  (-d.1, if t.positive.contains d.1.natAbs == decide (d.1 > 0) then d.2 else !d.2)

def next? (t : Tangle) (d : Dart) : Option Dart :=
  (mate? t d).map (rotate t)

def face (t : Tangle) : Nat → Dart → Option (List Dart × Dart)
  | 0, d => some ([], d)
  | k + 1, d => do
    let e ← next? t d
    let (ds, last) ← face t k e
    pure (d :: ds, last)

def level (e : Int × Int) : Nat :=
  (if e.1 > 0 then 1 else 0) + (if e.2 > 0 then 1 else 0)

def exchange (es : List (Int × Int)) (x : Int) : Int :=
  match es.find? (fun p => p.1 == x || p.2 == x) with
  | none => x
  | some (a, b) => if a == x then b else a

/-- One oriented Reidemeister face move in the interior, followed by
    canonical crossing renaming. -/
def step (t : Tangle) (k : Nat) (d : Dart) : Option Tangle := do
  if !valid t || !(k == 1 || k == 2 || k == 3) then none else
    let (f, last) ← face t k d
    let ls := f.map (fun x => x.1.natAbs)
    if last != d || !distinct f || !distinct ls then none else
      let es ← f.mapM (fun x => (mate? t x).map (fun y => (x.1, y.1)))
      let levels := es.map level
      let erase := fun w : Word => w.filter (fun x => !ls.contains x.natAbs)
      let reduced := normalize ⟨erase t.a, erase t.b, t.positive⟩
      if k == 1 && levels == [1] then some reduced
      else if k == 2 && levels.contains 0 && levels.contains 2 &&
          !(t.positive.contains (ls.getD 0 0) == t.positive.contains (ls.getD 1 0)) then
        some reduced
      else if k == 3 && distinct (es.flatMap (fun e => [e.1, e.2])) &&
          levels.contains 0 && levels.contains 1 && levels.contains 2 then
        some (normalize ⟨t.a.map (exchange es), t.b.map (exchange es), t.positive⟩)
      else none

/-- Geometric braid generators: s1 is upper-left over middle-right,
    s2 is middle-left over lower-right, and inv reverses over/under. -/
inductive Generator where
  | s1 | s2 | s1Inv | s2Inv
  deriving BEq, DecidableEq, Repr

abbrev Braid := List Generator

def Generator.index : Generator → Nat
  | .s1 | .s1Inv => 0
  | .s2 | .s2Inv => 1

def Generator.overLeft : Generator → Bool
  | .s1 | .s2 => true
  | .s1Inv | .s2Inv => false

structure BraidState where
  order : List Nat
  words : List Word
  positive : List Nat

/-- Follow strand identities, not positions. Strand orientations in
    left-to-right coordinates are (-,-,+). -/
def BraidState.push (s : BraidState) (g : Generator) (n : Nat) : BraidState :=
  let i := g.index
  let a := s.order.getD i 0
  let b := s.order.getD (i + 1) 0
  let o := if g.overLeft then a else b
  let u := if g.overLeft then b else a
  let w := (s.words.set o (s.words.getD o [] ++ [Int.ofNat n])).set
    u (s.words.getD u [] ++ [-Int.ofNat n])
  let opposite := (a == 2) != (b == 2)
  let p := if opposite == g.overLeft then s.positive ++ [n] else s.positive
  ⟨(s.order.set i b).set (i + 1) a, w, p⟩

def evalAux : Braid → Nat → BraidState → BraidState
  | [], _, s => s
  | g :: gs, n, s => evalAux gs (n + 1) (s.push g n)

def evaluate (g : Braid) : BraidState := evalAux g 1 ⟨[0, 1, 2], [[], [], []], []⟩

def isPure (g : Braid) : Bool := (evaluate g).order == [0, 1, 2]

def shift (n : Nat) (w : Word) : Word := w.map (fun x => signed (x.natAbs + n) x)

/-- Glue a pure braid on the top, middle and bottom ends (B-end, A-end,
    B-start). A-start is left untouched. Shift labels to keep them disjoint. -/
def attach (g : Braid) (t : Tangle) : Tangle :=
  let s := evaluate g
  let n := g.length
  normalize ⟨shift n t.a ++ (s.words.getD 1 []).reverse,
    s.words.getD 2 [] ++ shift n t.b ++ (s.words.getD 0 []).reverse,
    s.positive ++ t.positive.map (fun x => x + n)⟩

/-- Equivalence generated by local moves and pure-braid gluing.
    The latter is a general context operation, not a twist-removal rule. -/
inductive Equiv : Tangle → Tangle → Prop where
  | refl (t : Tangle) : Equiv t t
  | symm {t u : Tangle} : Equiv t u → Equiv u t
  | trans {t u v : Tangle} : Equiv t u → Equiv u v → Equiv t v
  | move {t u : Tangle} {k : Nat} {d : Dart} : step t k d = some u → Equiv t u
  | whisker (g : Braid) (hg : isPure g = true) {t u : Tangle} :
      Equiv t u → Equiv (attach g t) (attach g u)

inductive Move where
  | fwd (k : Nat) (d : Dart)
  | rev (k : Nat) (d : Dart) (target : Tangle)

def applyMove (t : Tangle) : Move → Option Tangle
  | .fwd k d => step t k d
  | .rev k d u => if step u k d = some t then some u else none

theorem applyMove_sound (t u : Tangle) (m : Move)
    (h : applyMove t m = some u) : Equiv t u := by
  cases m with
  | fwd k d => exact .move h
  | rev k d v =>
    simp only [applyMove] at h
    split at h
    · rename_i hs
      simp only [Option.some.injEq] at h
      subst u
      exact .symm (.move hs)
    · contradiction

def replay (t : Tangle) : List Move → Option Tangle
  | [] => some t
  | m :: ms => (applyMove t m).bind (fun u => replay u ms)

theorem replay_sound (ms : List Move) (t u : Tangle)
    (h : replay t ms = some u) : Equiv t u := by
  induction ms generalizing t with
  | nil =>
    simp [replay] at h
    subst u
    exact .refl _
  | cons m ms ih =>
    cases hs : applyMove t m with
    | none => simp [replay, hs] at h
    | some v => exact .trans (applyMove_sound t v m hs) (ih v (by simpa [replay, hs] using h))

def power (g : Braid) (t : Tangle) : Nat → Tangle
  | 0 => t
  | n + 1 => attach g (power g t n)

theorem power_equiv (g : Braid) (t : Tangle) (hg : isPure g = true)
    (h : Equiv (attach g t) t) (n : Nat) : Equiv (power g t n) t := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact .trans (.whisker g hg ih) h

structure Closed where
  word : Word
  positive : List Nat
  deriving BEq, DecidableEq, Repr

def Closed.key (d : Closed) : Word × List Nat :=
  let ls := labels d.word
  (d.word.map (reindex ls), reindexSigns ls d.positive)

def same (d e : Closed) : Bool :=
  wellFormed d.word && wellFormed e.word && d.key == e.key

/-- Outside connectors form a single component A, outside-a, B, outside-b.
    The crossing labels of the two parts are disjoint by construction. -/
def close (c t : Tangle) : Closed :=
  let n := (labels (c.a ++ c.b)).foldl max 0
  ⟨shift n t.a ++ c.a ++ shift n t.b ++ c.b,
    c.positive ++ t.positive.map (fun x => x + n)⟩

inductive ClosedEquiv : Closed → Closed → Prop where
  | refl (d : Closed) : ClosedEquiv d d
  | symm {d e : Closed} : ClosedEquiv d e → ClosedEquiv e d
  | trans {d e f : Closed} : ClosedEquiv d e → ClosedEquiv e f → ClosedEquiv d f
  | reindex {d e : Closed} : same d e = true → ClosedEquiv d e
  | moves {p : List Nat} {w v : Word} : Reaches p w v → ClosedEquiv ⟨w, p⟩ ⟨v, p⟩
  | glue (c : Tangle) (hc : valid c = true) {t u : Tangle} :
      Equiv t u → ClosedEquiv (close c t) (close c u)

end KnotMoves.Tangles
