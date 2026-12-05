import Figure2Isotopy

/-! Algebraic components of the surgery soundness proofs. This file does
    not assert that a slope calculation alone proves a diffeomorphism. -/
namespace KnotMoves.SurgeryAlgebra

/-- Coordinates are (meridian, preferred longitude) on the removed
    unknot's boundary. The exterior disk twist of degree -1. -/
def twistSlope (s : Int × Int) : Int × Int := (s.1,s.2-s.1)
def untwistSlope (s : Int × Int) : Int × Int := (s.1,s.2+s.1)

theorem twist_inverse (s : Int × Int) : untwistSlope (twistSlope s) = s := by
  rcases s with ⟨p,q⟩
  simp [twistSlope,untwistSlope]

theorem untwist_inverse (s : Int × Int) : twistSlope (untwistSlope s) = s := by
  rcases s with ⟨p,q⟩
  simp [twistSlope,untwistSlope]

theorem plus_one_to_meridian : twistSlope (1,1) = (1,0) := by decide
theorem longitude_fixed : twistSlope (0,1) = (0,1) := by decide

open Figure2 Figure2.Panels

/-- The oriented blue circle has just two disk passages, one on
    each black component, with opposite under-to-over directions. -/
def entersBlue (x : Int) : Bool :=
  decide (x < 0) == panelA.positive.contains x.natAbs

theorem bridge_disk_pattern :
    FramedLinks.noSelfCrossings blue = true ∧
    FramedLinks.mixedPair (upperWord []) blue (-50) 51 = true ∧
    FramedLinks.mixedPair (lowerWord [] []) blue 52 (-53) = true ∧
    entersBlue (-50) = true ∧ entersBlue 51 = false ∧
    entersBlue 52 = true ∧ entersBlue (-53) = false := by decide

namespace Braids

open Tangles

def orderPush (o : List Nat) (g : Generator) : List Nat :=
  let i := g.index
  (o.set i (o.getD (i+1) 0)).set (i+1) (o.getD i 0)

def orderRun : Braid → List Nat → List Nat
  | [],o => o
  | g::gs,o => orderRun gs (orderPush o g)

theorem eval_order (g : Braid) (n : Nat) (s : BraidState) :
    (evalAux g n s).order = orderRun g s.order := by
  induction g generalizing n s with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalAux,orderRun]
    rw [ih]
    rfl

theorem order_append (g h : Braid) (o : List Nat) :
    orderRun (g++h) o = orderRun h (orderRun g o) := by
  induction g generalizing o with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.cons_append,orderRun]
    exact ih _

def power : Braid → Nat → Braid
  | _,0 => []
  | g,n+1 => g ++ power g n

theorem power_order (g : Braid) (h : orderRun g [0,1,2] = [0,1,2]) (n : Nat) :
    orderRun (power g n) [0,1,2] = [0,1,2] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [power,order_append,h,ih]

def integerBraid (m : Int) : Braid :=
  if m < 0 then power fullMinus m.natAbs else power fullPlus m.natAbs

theorem integer_braid_pure (m : Int) : isPure (integerBraid m) = true := by
  unfold isPure evaluate integerBraid
  rw [eval_order]
  split
  · rw [power_order fullMinus (by decide)]
    rfl
  · rw [power_order fullPlus (by decide)]
    rfl

end Braids

theorem middle_to_bottom_integer (m : Int) :
    Figure2.Isotopy.ClosedIsotopy
      (Figure2.Isotopy.close (Braids.integerBraid (-m)) Figure2.Isotopy.b)
      (Figure2.Isotopy.close (Braids.integerBraid (-m)) Figure2.Isotopy.c) :=
  Figure2.Isotopy.middle_to_bottom_any_pure _ (Braids.integer_braid_pure (-m))

#print axioms twist_inverse
#print axioms untwist_inverse
#print axioms plus_one_to_meridian
#print axioms longitude_fixed
#print axioms bridge_disk_pattern
#print axioms Braids.integer_braid_pure
#print axioms middle_to_bottom_integer

end KnotMoves.SurgeryAlgebra
