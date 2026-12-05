import KnotGeometry.Surgery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Linarith

/-!
A concrete ambient isotopy by cylindrical rotations, as in docs/TWIST.md.
The smooth structure is the standard real vector-space structure on C × R,
not a structure transported from a desired result. The application to a
specific projected tangle and its surgery tubes remains to be verified.
-/

noncomputable section

open scoped ContDiff Manifold

namespace KnotGeometry

abbrev Ambient3 := ℂ × ℝ

def phase (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_norm (a : ℝ) : ‖phase a‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I a

theorem phase_normSq (a : ℝ) : Complex.normSq (phase a) = 1 := by
  rw [Complex.normSq_eq_norm_sq,phase_norm,one_pow]

theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  simp only [phase,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_neg_mul (a : ℝ) : phase (-a) * phase a = 1 := by
  rw [← phase_add,neg_add_cancel,phase_zero]

theorem phase_mul_neg (a : ℝ) : phase a * phase (-a) = 1 := by
  rw [mul_comm,phase_neg_mul]

theorem phase_period (n : ℤ) : phase ((n : ℝ)*(2*Real.pi)) = 1 := by
  simpa [phase,mul_assoc] using Complex.exp_int_mul_two_pi_mul_I n

theorem phase_smooth : ContDiff ℝ ∞ phase := by
  exact Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

def radialCoord (x : Ambient3) : ℝ × ℝ := (Complex.normSq x.1,x.2)

theorem radialCoord_smooth : ContDiff ℝ ∞ radialCoord := by
  have hr : ContDiff ℝ ∞ (fun x : Ambient3 => x.1.re) :=
    Complex.reCLM.contDiff.comp contDiff_fst
  have hi : ContDiff ℝ ∞ (fun x : Ambient3 => x.1.im) :=
    Complex.imCLM.contDiff.comp contDiff_fst
  simpa only [radialCoord,Complex.normSq_apply] using
    ((hr.mul hr).add (hi.mul hi)).prodMk contDiff_snd

def rotate (θ : ℝ × ℝ → ℝ) (x : Ambient3) : Ambient3 :=
  (phase (θ (radialCoord x))*x.1,x.2)

@[simp] theorem radialCoord_rotate (θ : ℝ × ℝ → ℝ) (x : Ambient3) :
    radialCoord (rotate θ x) = radialCoord x := by
  apply Prod.ext
  · change Complex.normSq (phase (θ (radialCoord x))*x.1) = Complex.normSq x.1
    rw [Complex.normSq_mul,phase_normSq,one_mul]
  · rfl

theorem rotate_inverse (θ : ℝ × ℝ → ℝ) (x : Ambient3) :
    rotate (fun p => -θ p) (rotate θ x) = x := by
  apply Prod.ext
  · change phase (-θ (radialCoord (rotate θ x))) *
      (phase (θ (radialCoord x))*x.1) = x.1
    rw [radialCoord_rotate,← mul_assoc,phase_neg_mul,one_mul]
  · rfl

theorem rotate_inverse_other (θ : ℝ × ℝ → ℝ) (x : Ambient3) :
    rotate θ (rotate (fun p => -θ p) x) = x := by
  apply Prod.ext
  · change phase (θ (radialCoord (rotate (fun p => -θ p) x))) *
      (phase (-θ (radialCoord x))*x.1) = x.1
    rw [radialCoord_rotate,← mul_assoc,phase_mul_neg,one_mul]
  · rfl

theorem rotate_smooth {θ : ℝ × ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (rotate θ) :=
  ((phase_smooth.comp (hθ.comp radialCoord_smooth)).mul contDiff_fst).prodMk contDiff_snd

/-- An actual smooth ambient diffeomorphism, with explicit inverse. -/
def rotationDiffeomorph (θ : ℝ × ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) :
    Ambient3 ≃ₘ[ℝ] Ambient3 where
  toEquiv := ⟨rotate θ,rotate (fun p => -θ p),rotate_inverse θ,rotate_inverse_other θ⟩
  contMDiff_toFun := (rotate_smooth hθ).contMDiff
  contMDiff_invFun := (rotate_smooth hθ.neg).contMDiff

/-- A smooth radial cutoff: 1 on squared radius ≤ 3, 0 on ≥ 4. -/
def radialCutoff (s : ℝ) : ℝ := Real.smoothTransition (4-s)

/-- Smooth angle with n turns on the core height interval [-1,1],
    zero outside [-2,2]. The transition functions need not be
    analytically differentiable; C^infinity is the correct category. -/
def angleProfile (n : ℤ) (h : ℝ) : ℝ :=
  (n : ℝ)*(2*Real.pi)*Real.smoothTransition (h+2)*Real.smoothTransition (2-h)

theorem radialCutoff_smooth : ContDiff ℝ ∞ radialCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem angleProfile_smooth (n : ℤ) : ContDiff ℝ ∞ (angleProfile n) :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_id.add contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem radialCutoff_one {s : ℝ} (h : s ≤ 3) : radialCutoff s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem radialCutoff_zero {s : ℝ} (h : 4 ≤ s) : radialCutoff s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem angleProfile_core (n : ℤ) {z : ℝ} (h₁ : -1 ≤ z) (h₂ : z ≤ 1) :
    angleProfile n z = (n : ℝ)*(2*Real.pi) := by
  unfold angleProfile
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ z+2),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2-z)]
  simp

theorem angleProfile_outside (n : ℤ) {z : ℝ} (h : z ≤ -2 ∨ 2 ≤ z) :
    angleProfile n z = 0 := by
  unfold angleProfile
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : z+2 ≤ 0)]
    simp
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2-z ≤ 0)]
    simp

def cylinderAngle (n : ℤ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  t*radialCutoff p.1*angleProfile n p.2

theorem cylinderAngle_smooth (n : ℤ) (t : ℝ) :
    ContDiff ℝ ∞ (cylinderAngle n t) :=
  (contDiff_const.mul (radialCutoff_smooth.comp contDiff_fst)).mul
    ((angleProfile_smooth n).comp contDiff_snd)

/-- A family of diffeomorphisms of the standard ambient real 3-space.
    The support lies inside a cylinder of radius 2 and height 4. -/
def cylinderTwist (n : ℤ) (t : ℝ) : Ambient3 ≃ₘ[ℝ] Ambient3 :=
  rotationDiffeomorph (cylinderAngle n t) (cylinderAngle_smooth n t)

theorem cylinderTwist_joint (n : ℤ) :
    Continuous (fun tx : ℝ × Ambient3 => cylinderTwist n tx.1 tx.2) := by
  have hr : Continuous (fun tx : ℝ × Ambient3 => Complex.normSq tx.2.1) :=
    Complex.continuous_normSq.comp (continuous_fst.comp continuous_snd)
  have hz : Continuous (fun tx : ℝ × Ambient3 => tx.2.2) :=
    continuous_snd.comp continuous_snd
  have ha : Continuous (fun tx : ℝ × Ambient3 =>
      tx.1*radialCutoff (Complex.normSq tx.2.1)*angleProfile n tx.2.2) :=
    (continuous_fst.mul (radialCutoff_smooth.continuous.comp hr)).mul
      ((angleProfile_smooth n).continuous.comp hz)
  exact ((phase_smooth.continuous.comp ha).mul (continuous_fst.comp continuous_snd)).prodMk hz

theorem cylinderTwist_start (n : ℤ) (x : Ambient3) : cylinderTwist n 0 x = x := by
  change rotate (cylinderAngle n 0) x = x
  simp [rotate,cylinderAngle]

theorem cylinderTwist_fixed_axis (n : ℤ) (t z : ℝ) :
    cylinderTwist n t (0,z) = (0,z) := by
  change rotate (cylinderAngle n t) (0,z) = (0,z)
  simp [rotate]

theorem cylinderTwist_fixed_outside (n : ℤ) (t : ℝ) (x : Ambient3)
    (h : 4 ≤ Complex.normSq x.1 ∨ x.2 ≤ -2 ∨ 2 ≤ x.2) :
    cylinderTwist n t x = x := by
  change rotate (cylinderAngle n t) x = x
  rcases h with h | h
  · simp [rotate,cylinderAngle,radialCoord,radialCutoff_zero h]
  · simp [rotate,cylinderAngle,radialCoord,angleProfile_outside n h]

theorem cylinderTwist_core (n : ℤ) (x : Ambient3)
    (hr : Complex.normSq x.1 ≤ 3) (hz₁ : -1 ≤ x.2) (hz₂ : x.2 ≤ 1) :
    cylinderTwist n 1 x = x := by
  change rotate (cylinderAngle n 1) x = x
  simp [rotate,cylinderAngle,radialCoord,radialCutoff_one hr,
    angleProfile_core n hz₁ hz₂,phase_period]

/-- On a straight strand of the inner cylinder the endpoint map is
    precisely the strand rotated by the explicit height angle.
    In the left collar this makes n full turns. In the right collar
    a strand on the axis is pointwise fixed. -/
theorem cylinderTwist_strand (n : ℤ) (p : ℂ) (z : ℝ) (hr : Complex.normSq p ≤ 3) :
    cylinderTwist n 1 (p,z) = (phase (angleProfile n z)*p,z) := by
  change rotate (cylinderAngle n 1) (p,z) = _
  simp [rotate,cylinderAngle,radialCoord,radialCutoff_one hr]

#print axioms rotationDiffeomorph
#print axioms cylinderTwist
#print axioms cylinderTwist_joint
#print axioms cylinderTwist_start
#print axioms cylinderTwist_fixed_axis
#print axioms cylinderTwist_fixed_outside
#print axioms cylinderTwist_core
#print axioms cylinderTwist_strand

end KnotGeometry
