import Tangles

/-!
Framed signed Gauss words and local word operations. The coefficients
are integer surgery framings, not blackboard writhe. These definitions
do not assert the geometric soundness of any Kirby move.
-/
namespace KnotMoves.FramedLinks

structure Diagram where
  components : List Word
  framings : List Int
  positive : List Nat
  deriving BEq, DecidableEq, Repr

def valid (d : Diagram) : Bool :=
  d.components.length == d.framings.length &&
  wellFormed d.components.flatten && distinct d.positive &&
  d.positive.all (fun x => (Tangles.labels d.components.flatten).contains x)

def crossingSum (p : List Nat) (a b : Word) : Int :=
  (a.filter (fun x => b.contains (-x))).foldl
    (fun s x => s + if p.contains x.natAbs then 1 else -1) 0

def linking (p : List Nat) (a b : Word) : Int := crossingSum p a b / 2

def matrix (d : Diagram) : List (List Int) :=
  (List.range d.components.length).map fun i =>
    (List.range d.components.length).map fun j =>
      if i == j then d.framings.getD i 0 else
        linking d.positive (d.components.getD i []) (d.components.getD j [])

def rebase (w : Word) (n : Nat) : Word := w.drop n ++ w.take n

def rebaseFirst (d : Diagram) (n : Nat) : Diagram :=
  match d.components with
  | [] => d
  | w :: ws => { d with components := rebase w n :: ws }

def adjacent (w : Word) (a b : Int) : Bool :=
  (w.zip (w.drop 1 ++ w.take 1)).contains (a, b)

/-- Two consecutive mixed visits, one over and one under the other
    component. This checks a word pattern, not a geometric disk. -/
def mixedPair (a b : Word) (x y : Int) : Bool :=
  adjacent a x y && (decide (x > 0) != decide (y > 0)) &&
  b.contains (-x) && b.contains (-y)

def noSelfCrossings (w : Word) : Bool :=
  w.all (fun x => !w.contains (-x))

def uncap (w : Word) : Word := (w.reverse.drop 2).reverse

theorem uncap_append (w : Word) (x y : Int) : uncap (w ++ [x, y]) = w := by
  simp [uncap, List.reverse_append]

def spliceWords (u v : Word) : Word := uncap u ++ uncap v

theorem splice_capped (u v : Word) (a b c d : Int) :
    spliceWords (u ++ [a, b]) (v ++ [c, d]) = u ++ v := by
  simp [spliceWords, uncap_append]

/-- Word operation for a local 0-framed Hopf bridge, with upper cap
    [-a,d], lower cap [c,-b], and bridge [a,b,-c,-d].
    The geometry must independently identify the isolated local tangle.
    The lower component is slid over the upper with the same orientation;
    its coefficient is fl + fu + 2 lk, with fu = 0 here. -/
def hopfSplice (g : Diagram) (a b c d : Nat) : Option Diagram :=
  match g.components, g.framings with
  | u :: v :: bridge :: rest, fu :: fl :: fb :: fs =>
    if valid g && fu == 0 && fb == 0 &&
       u.reverse.take 2 == [Int.ofNat d, -Int.ofNat a] &&
       v.reverse.take 2 == [-Int.ofNat b, Int.ofNat c] &&
       bridge == [Int.ofNat a, Int.ofNat b, -Int.ofNat c, -Int.ofNat d] &&
       linking g.positive u bridge == 1 && linking g.positive v bridge == -1 then
      some ⟨spliceWords u v :: rest,
        (fl + fu + 2 * linking g.positive u v) :: fs,
        g.positive.filter (fun x => ![a, b, c, d].contains x)⟩
    else none
  | _, _ => none

/-- Arithmetic of the +1 blow-down framing formula. -/
def blowDownFraming (f lk : Int) : Int := f - lk * lk

end KnotMoves.FramedLinks
