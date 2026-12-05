import KnotGeometry.FramingCoordinates
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
The geometric local contribution to framing transport: the relative
winding of two actual distinct planar strands changes by one turn under
a common full disk twist. Work with continuous real argument lifts on a
closed interval; their endpoint difference is independent of the lift.
The signed sum gives the product of algebraic passage counts. The
identification of this relative winding sum with the *global* linking
number of a preferred-longitude push-off remains a separate theorem.
-/

noncomputable section
namespace KnotGeometry.FramingWinding
open Set
open scoped BigOperators

/-- The nonzero planar displacement determines a genuine unit direction. -/
def phase (z : ℂ) (h : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    rw [Metric.mem_sphere,dist_zero_right,norm_div,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]⟩

theorem phase_mul (u : Circle) (z : ℂ) (h : z ≠ 0) :
    phase (u.val*z) (mul_ne_zero (by
      intro hz
      have hh := circleNorm u
      rw [hz,norm_zero] at hh
      norm_num at hh) h) = u*phase z h := by
  apply Subtype.ext
  change u.val*z / (‖u.val*z‖ : ℂ) = u.val*(z / (‖z‖ : ℂ))
  rw [norm_mul,circleNorm,one_mul,mul_div_assoc]

/-- A real lift of the actual phase of a path on the closed interval. -/
structure AngleLift (p : ℝ → Circle) where
  angle : ℝ → ℝ
  continuous_angle : ContinuousOn angle (Icc 0 1)
  covers : ∀ t ∈ Icc (0 : ℝ) 1, Circle.exp (angle t) = p t

def increment {p : ℝ → Circle} (a : AngleLift p) : ℝ :=
  (a.angle 1 - a.angle 0)/(2*Real.pi)

theorem half_not_integer (m k : ℤ) : (m : ℝ) + 1/2 ≠ (k : ℝ) := by
  intro h
  have h₁ : m < k := by exact_mod_cast (show (m : ℝ) < (k : ℝ) by linarith)
  have h₂ : k < m+1 := by
    exact_mod_cast (show (k : ℝ) < ((m+1 : ℤ) : ℝ) by push_cast; linarith)
  omega

/-- No continuous integer-valued displacement can jump between distinct
    integer values at the endpoints of the interval. -/
theorem integer_endpoints (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, f t = (k : ℝ)) :
    f 0 = f 1 := by
  obtain ⟨m,hm⟩ := hi 0 (by norm_num)
  obtain ⟨n,hn⟩ := hi 1 (by norm_num)
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have hmn : m < n := by exact_mod_cast (show (m : ℝ) < (n : ℝ) by linarith)
    have hmn' : (m : ℝ)+1 ≤ (n : ℝ) := by
      exact_mod_cast (show m+1 ≤ n by omega)
    have hb : (m : ℝ)+1/2 ∈ Icc (f 0) (f 1) := by
      rw [hm,hn]
      constructor <;> linarith
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf hb
    obtain ⟨k,hk⟩ := hi t ht
    exact half_not_integer m k (he.symm.trans hk)
  · have hnm : n < m := by exact_mod_cast (show (n : ℝ) < (m : ℝ) by linarith)
    have hnm' : (n : ℝ)+1 ≤ (m : ℝ) := by
      exact_mod_cast (show n+1 ≤ m by omega)
    have hb : (n : ℝ)+1/2 ∈ Icc (f 1) (f 0) := by
      rw [hm,hn]
      constructor <;> linarith
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf hb
    obtain ⟨k,hk⟩ := hi t ht
    exact half_not_integer n k (he.symm.trans hk)

theorem increment_unique {p : ℝ → Circle} (a b : AngleLift p) :
    increment a = increment b := by
  let f : ℝ → ℝ := fun t => (a.angle t-b.angle t)/(2*Real.pi)
  have hf : ContinuousOn f (Icc 0 1) :=
    (a.continuous_angle.sub b.continuous_angle).div_const _
  have hi (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∃ k : ℤ, f t = (k : ℝ) := by
    obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp ((a.covers t ht).trans (b.covers t ht).symm)
    refine ⟨k,?_⟩
    dsimp [f]
    rw [hk]
    field_simp [Real.pi_ne_zero] <;> ring
  have he := integer_endpoints f hf hi
  have hd := congrArg (fun x : ℝ => x*(2*Real.pi)) he
  change ((a.angle 0-b.angle 0)/(2*Real.pi))*(2*Real.pi) =
    ((a.angle 1-b.angle 1)/(2*Real.pi))*(2*Real.pi) at hd
  rw [div_mul_cancel₀ _ (by positivity : 2*Real.pi ≠ 0),
    div_mul_cancel₀ _ (by positivity : 2*Real.pi ≠ 0)] at hd
  unfold increment
  congr 1
  linarith

theorem closed_increment_integer {p : ℝ → Circle} (a : AngleLift p) (h : p 1 = p 0) :
    ∃ k : ℤ, increment a = (k : ℝ) := by
  have he : Circle.exp (a.angle 1) = Circle.exp (a.angle 0) :=
    (a.covers 1 (by norm_num)).trans (h.trans (a.covers 0 (by norm_num)).symm)
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp he
  refine ⟨k,?_⟩
  unfold increment
  rw [hk]
  field_simp [Real.pi_ne_zero] <;> ring

def turnAngle (n : ℤ) (t : ℝ) : ℝ := (n : ℝ)*(2*Real.pi*t)
def turnUnit (n : ℤ) (t : ℝ) : Circle := Circle.exp (turnAngle n t)
def turned (n : ℤ) (a : ℝ → ℂ) (t : ℝ) : ℂ := (turnUnit n t).val*a t

theorem turn_unit_ne (n : ℤ) (t : ℝ) : (turnUnit n t).val ≠ 0 := by
  intro h
  have hh := circleNorm (turnUnit n t)
  rw [h,norm_zero] at hh
  norm_num at hh

theorem turn_difference (n : ℤ) (a b : ℝ → ℂ) (t : ℝ) :
    turned n a t - turned n b t = (turnUnit n t).val*(a t-b t) := by
  simp [turned,mul_sub]

theorem turned_distinct (n : ℤ) (a b : ℝ → ℂ) (h : ∀ t, a t ≠ b t) (t : ℝ) :
    turned n a t ≠ turned n b t := by
  apply sub_ne_zero.mp
  rw [turn_difference]
  exact mul_ne_zero (turn_unit_ne n t) (sub_ne_zero.mpr (h t))

def pairPhase (a b : ℝ → ℂ) (h : ∀ t, a t ≠ b t) (t : ℝ) : Circle :=
  phase (a t-b t) (sub_ne_zero.mpr (h t))

theorem turn_pairPhase (n : ℤ) (a b : ℝ → ℂ) (h : ∀ t, a t ≠ b t) (t : ℝ) :
    pairPhase (turned n a) (turned n b) (turned_distinct n a b h) t =
      turnUnit n t * pairPhase a b h t := by
  apply Subtype.ext
  change (turned n a t - turned n b t) / (‖turned n a t - turned n b t‖ : ℂ) =
    (turnUnit n t).val * ((a t - b t) / (‖a t - b t‖ : ℂ))
  rw [turn_difference,norm_mul,circleNorm,one_mul,mul_div_assoc]

/-- The angle lift of the actual difference vector gains the explicit
    full turn, not an asserted numerical framing label. -/
def turnLift (n : ℤ) {a b : ℝ → ℂ} {h : ∀ t, a t ≠ b t}
    (l : AngleLift (pairPhase a b h)) :
    AngleLift (pairPhase (turned n a) (turned n b) (turned_distinct n a b h)) where
  angle := fun t => turnAngle n t+l.angle t
  continuous_angle := by
    apply ContinuousOn.add _ l.continuous_angle
    apply Continuous.continuousOn
    unfold turnAngle
    fun_prop
  covers := by
    intro t ht
    rw [Circle.exp_add,l.covers t ht,turn_pairPhase]
    rfl

theorem turn_increment (n : ℤ) {a b : ℝ → ℂ} {h : ∀ t, a t ≠ b t}
    (l : AngleLift (pairPhase a b h)) :
    increment (turnLift n l) = increment l+(n : ℝ) := by
  unfold increment
  change (turnAngle n 1+l.angle 1-(turnAngle n 0+l.angle 0))/(2*Real.pi) =
    (l.angle 1-l.angle 0)/(2*Real.pi)+(n : ℝ)
  unfold turnAngle
  field_simp [Real.pi_ne_zero] <;> ring

/-- This conclusion does not depend on the choice of transported lift. -/
theorem turn_increment_any (n : ℤ) {a b : ℝ → ℂ} {h : ∀ t, a t ≠ b t}
    (l : AngleLift (pairPhase a b h))
    (l' : AngleLift (pairPhase (turned n a) (turned n b) (turned_distinct n a b h))) :
    increment l' = increment l+(n : ℝ) :=
  (increment_unique l' (turnLift n l)).trans (turn_increment n l)

/-- Signed contributions of two sets of oriented passages, with a lift
    for each actual pair of disjoint planar strands. -/
def signedWinding {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ → ℂ) (b : κ → ℝ → ℂ)
    (h : ∀ i j t, a i t ≠ b j t)
    (l : ∀ i j, AngleLift (pairPhase (a i) (b j) (h i j)))
    (σ : ι → ℝ) (τ : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, σ i * τ j * increment (l i j)

theorem signed_turn {ι κ : Type*} [Fintype ι] [Fintype κ]
    (n : ℤ) (a : ι → ℝ → ℂ) (b : κ → ℝ → ℂ)
    (h : ∀ i j t, a i t ≠ b j t)
    (l : ∀ i j, AngleLift (pairPhase (a i) (b j) (h i j)))
    (σ : ι → ℝ) (τ : κ → ℝ) :
    signedWinding (fun i => turned n (a i)) (fun j => turned n (b j))
      (fun i j => turned_distinct n (a i) (b j) (h i j))
      (fun i j => turnLift n (l i j)) σ τ =
      signedWinding a b h l σ τ + (n : ℝ)*(∑ i, σ i)*(∑ j, τ j) := by
  unfold signedWinding
  simp_rw [turn_increment,mul_add,Finset.sum_add_distrib]
  congr 1
  simp [Finset.mul_sum,Finset.sum_mul,mul_assoc,mul_comm,mul_left_comm]

/-- For a framed push-off with the same signed passages, a negative turn
    contributes minus the square of the algebraic passage count. The
    global preferred-longitude interpretation is deliberately not assumed. -/
theorem pushOff_negative_turn {ι : Type*} [Fintype ι]
    (a b : ι → ℝ → ℂ) (h : ∀ i j t, a i t ≠ b j t)
    (l : ∀ i j, AngleLift (pairPhase (a i) (b j) (h i j)))
    (σ : ι → ℝ) :
    signedWinding (fun i => turned (-1) (a i)) (fun j => turned (-1) (b j))
      (fun i j => turned_distinct (-1) (a i) (b j) (h i j))
      (fun i j => turnLift (-1) (l i j)) σ σ =
      signedWinding a b h l σ σ - (∑ i, σ i)^2 := by
  rw [signed_turn]
  push_cast
  ring

#print axioms phase_mul
#print axioms integer_endpoints
#print axioms increment_unique
#print axioms closed_increment_integer
#print axioms turn_pairPhase
#print axioms turnLift
#print axioms turn_increment
#print axioms turn_increment_any
#print axioms signed_turn
#print axioms pushOff_negative_turn
end KnotGeometry.FramingWinding
