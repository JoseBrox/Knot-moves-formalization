import KnotGeometry.FramingWinding
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
For actual constant product strands the continuous angle lifts need
not be assumed. The principal argument of a constant difference
vector supplies a lift, and one common signed full turn is relative
to both faces. Apply this to a small parallel translate of the
three product strand positions of the red disk.
The global preferred-longitude comparison remains open.
-/
noncomputable section
namespace KnotGeometry.ProductFraming
open Set
open scoped BigOperators
open FramingWinding

def constPairLift (a b : ℂ) (h : a ≠ b) :
    AngleLift (pairPhase (fun _ => a) (fun _ => b) (fun _ => h)) where
  angle := fun _ => Complex.arg (FramingWinding.phase (a-b) (sub_ne_zero.mpr h)).val
  continuous_angle := continuous_const.continuousOn
  covers := by
    intro t ht
    exact Circle.exp_arg (FramingWinding.phase (a-b) (sub_ne_zero.mpr h))

theorem constant_increment (a b : ℂ) (h : a ≠ b) :
    increment (constPairLift a b h) = 0 := by
  simp [increment,constPairLift]

theorem constant_signedWinding {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℂ) (b : κ → ℂ) (h : ∀ i j, a i ≠ b j) (σ : ι → ℝ) (τ : κ → ℝ) :
    signedWinding (fun i _ => a i) (fun j _ => b j) (fun i j _ => h i j)
      (fun i j => constPairLift (a i) (b j) (h i j)) σ τ = 0 := by
  simp [signedWinding,constant_increment]

theorem turnUnit_start (n : ℤ) : turnUnit n 0 = 1 := by
  simp [turnUnit,turnAngle]

theorem turnUnit_end (n : ℤ) : turnUnit n 1 = 1 := by
  simpa [turnUnit,turnAngle] using Circle.exp_int_mul_two_pi n

theorem turned_start (n : ℤ) (a : ℝ → ℂ) : turned n a 0 = a 0 := by
  simp [turned,turnUnit_start]

theorem turned_end (n : ℤ) (a : ℝ → ℂ) : turned n a 1 = a 1 := by
  simp [turned,turnUnit_end]

theorem constant_turn {ι κ : Type*} [Fintype ι] [Fintype κ]
    (n : ℤ) (a : ι → ℂ) (b : κ → ℂ) (h : ∀ i j, a i ≠ b j)
    (σ : ι → ℝ) (τ : κ → ℝ) :
    signedWinding (fun i => turned n (fun _ => a i))
      (fun j => turned n (fun _ => b j))
      (fun i j => turned_distinct n (fun _ => a i) (fun _ => b j) (fun _ => h i j))
      (fun i j => turnLift n (constPairLift (a i) (b j) (h i j))) σ τ =
      (n : ℝ)*(∑ i,σ i)*(∑ j,τ j) := by
  rw [signed_turn,constant_signedWinding,zero_add]

/-- Red collar punctures in the checker order (24,-29), (-26,25),
    (-28,27), in graph-flattened coordinates. -/
def redPoint : Fin 3 → ℂ := ![⟨40,108⟩,⟨55,110⟩,⟨220/3,110⟩]
def redPush (i : Fin 3) : ℂ := redPoint i + ⟨1/100,0⟩
def redSign : Fin 3 → ℝ := ![-1,1,1]

theorem red_disjoint (i j : Fin 3) : redPoint i ≠ redPush j := by
  intro h
  have he := congrArg Complex.re h
  fin_cases i <;> fin_cases j <;> norm_num [redPoint,redPush,Complex.add_re] at he

theorem red_sign_sum : (∑ i,redSign i) = 1 := by
  norm_num [redSign,Fin.sum_univ_succ]

theorem red_local_framing :
    signedWinding (fun i => turned (-1) (fun _ => redPoint i))
      (fun j => turned (-1) (fun _ => redPush j))
      (fun i j => turned_distinct (-1) (fun _ => redPoint i) (fun _ => redPush j)
        (fun _ => red_disjoint i j))
      (fun i j => turnLift (-1) (constPairLift (redPoint i) (redPush j) (red_disjoint i j)))
      redSign redSign = -1 := by
  rw [constant_turn,red_sign_sum]
  norm_num

#print axioms constPairLift
#print axioms constant_increment
#print axioms constant_signedWinding
#print axioms turnUnit_start
#print axioms turnUnit_end
#print axioms turned_start
#print axioms turned_end
#print axioms constant_turn
#print axioms red_disjoint
#print axioms red_sign_sum
#print axioms red_local_framing
end KnotGeometry.ProductFraming
