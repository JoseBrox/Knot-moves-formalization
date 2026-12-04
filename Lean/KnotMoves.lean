import Lean

/-!
A candidate certificate for the zero-twist lower-right panel of Figure 2.
The theorem concerns the explicit combinatorial move calculus, not yet
its geometric interpretation or the correctness of the visual transcription.
-/
namespace KnotMoves

abbrev Word := List Int

/-- Each nonzero signed visit occurs once and has an opposite visit. -/
def distinct [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

def wellFormed (w : Word) : Bool :=
  distinct w && w.all (fun x => x != 0 && w.contains (-x))

def position (x : Int) : Word → Nat
  | [] => 0
  | a :: as => if x == a then 0 else position x as + 1

/-- Incoming dart 2i, outgoing dart 2i+1. -/
def mate (w : Word) (d : Nat) : Nat :=
  let n := 2 * w.length
  if d % 2 == 0 then (d + n - 1) % n else (d + 1) % n

def rotate (positive : List Nat) (w : Word) (d : Nat) : Nat :=
  let x := w.getD (d / 2) 0
  let j := position (-x) w
  let over := x > 0
  let out := d % 2 == 1
  let nextOut := if positive.contains x.natAbs == decide over then out else !out
  2 * j + if nextOut then 1 else 0

def faceNext (positive : List Nat) (w : Word) (d : Nat) : Nat :=
  rotate positive w (mate w d)

def faceDarts (positive : List Nat) (w : Word) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, d => d :: faceDarts positive w k (faceNext positive w d)

def edge (w : Word) (d : Nat) : Nat × Nat := (d / 2, mate w d / 2)

def crossing (w : Word) (d : Nat) : Nat := (w.getD (d / 2) 0).natAbs

def overCount (w : Word) (e : Nat × Nat) : Nat :=
  (if w.getD e.1 0 > 0 then 1 else 0) +
  (if w.getD e.2 0 > 0 then 1 else 0)

def swap (w : Word) (e : Nat × Nat) : Word :=
  (w.set e.1 (w.getD e.2 0)).set e.2 (w.getD e.1 0)

/-- Verify an elementary face move. k is the face size, d its first dart.
    The signs of surviving crossings are unchanged. -/
def step (positive : List Nat) (w : Word) (k d : Nat) : Option Word := do
  if !(wellFormed w) || !(decide (d < 2 * w.length)) then none else
    let f := faceDarts positive w k d
    if !(distinct f) || !(faceNext positive w (f.getD (k - 1) 0) == d) then none else
      let labels := f.map (crossing w)
      let es := f.map (edge w)
      let levels := es.map (overCount w)
      let erase := w.filter (fun x => !labels.contains x.natAbs)
      if k == 1 then
        some erase
      else if k == 2 && distinct labels && levels.contains 0 && levels.contains 2 &&
          !(positive.contains (labels.getD 0 0) == positive.contains (labels.getD 1 0)) then
        some erase
      else if k == 3 && distinct labels &&
          distinct (es.flatMap (fun e => [e.1, e.2])) &&
          levels.contains 0 && levels.contains 1 && levels.contains 2 then
        some (es.foldl swap w)
      else none

def run (positive : List Nat) (w : Word) : List (Nat × Nat) → Option Word
  | [] => some w
  | (k, d) :: rest => (step positive w k d).bind fun z => run positive z rest

/-- Reachability by the independently specified face-move checker. -/
inductive Reaches (positive : List Nat) : Word → Word → Prop where
  | refl (w : Word) : Reaches positive w w
  | next {w z v : Word} {k d : Nat} :
      step positive w k d = some z →
      Reaches positive z v → Reaches positive w v

theorem run_sound (positive : List Nat) (moves : List (Nat × Nat))
    (w v : Word) (h : run positive w moves = some v) : Reaches positive w v := by
  induction moves generalizing w with
  | nil =>
    simp [run] at h
    subst v
    exact .refl _
  | cons move rest ih =>
    rcases move with ⟨k, d⟩
    cases hs : step positive w k d with
    | none => simp [run, hs] at h
    | some z =>
      exact .next hs (ih z (by simpa [run, hs] using h))

namespace Figure2

/-- A=1 through W=23; visit sign encodes over/under, not handedness. -/
def initial : Word :=
  [8, -9, 12, 17, -15, -6, 3, 19, -22, 23, -1, 2, -19, -20, 21, 22,
   -23, -18, -17, -14, 13, 15, 16, -21, 20, 4, -5, -16, 18, -12, 11,
   -10, 9, -8, 10, -11, 14, -13, -7, 1, -2, -3, -4, 5, 6, 7]

def positive : List Nat :=
  [4, 5, 8, 9, 12, 13, 14, 15, 17, 20, 21]

def certificate : List (Nat × Nat) :=
  [(3, 5), (3, 38), (3, 38), (3, 4), (3, 1), (2, 38),
   (3, 7), (3, 37), (3, 37), (3, 6), (3, 3), (2, 37),
   (3, 9), (3, 47), (3, 50), (3, 8), (3, 5), (2, 55),
   (3, 0), (1, 2), (3, 7), (3, 9), (3, 19), (3, 17),
   (2, 39), (3, 11), (3, 14), (3, 0), (1, 31), (3, 8),
   (3, 9), (3, 11), (2, 25), (3, 0), (2, 11), (3, 13),
   (2, 22), (3, 6), (2, 8), (1, 14), (2, 3), (1, 1), (1, 0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem zeroTwist_certificate : run positive initial certificate = some [] := by
  decide

/-- Combinatorial reduction of the candidate m=0 word to the circle.
    The image-to-word and word-to-topology bridges are separate obligations. -/
theorem zeroTwist_reduces : Reaches positive initial [] :=
  run_sound positive certificate initial [] zeroTwist_certificate

#print axioms zeroTwist_certificate
#print axioms zeroTwist_reduces

end Figure2
end KnotMoves
