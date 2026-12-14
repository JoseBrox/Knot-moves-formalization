import KnotGeometry.CommonCoreAngularDegrees

/-! Read meridian orientation from one genuine transverse circle. A
non-antipodal comparison, including the two points on the imaginary
axis, determines the sign without any annular-product assumption. -/
noncomputable section
namespace KnotGeometry.MeridianSliceDegree
open Set FramedTubes FramingCoordinates GlobalFraming BoundaryDegree
open SolidTorusExtension CommonCoreAngularDegrees

/-- The two half-plane tests imply the exact positive winding, even
when the radius and the vertical displacement are not linear. -/
theorem positive_normal (z : Circle → ℂ) (hz : Continuous z) (hn : ∀ w,z w≠0)
    (hr : ∀ w : Circle, (w:ℂ).re≠0 → 0<(w:ℂ).re*(z w).re)
    (hi : ∀ w : Circle, (w:ℂ).re=0 → 0<(w:ℂ).im*(z w).im) :
    ∃ c : Circle → ℝ, Continuous c ∧ ∀ w,unitFactor (z w) (hn w)=w*unitExp (c w) := by
  apply GraphPhaseComparison.continuous_phase_correction _ id (continuous_unitFactor z hz hn) continuous_id
  intro w he
  have hnorm : 0<‖z w‖ := norm_pos_iff.mpr (hn w)
  change z w/(‖z w‖:ℂ)= -(w:ℂ) at he
  have he' : z w= -(w:ℂ)*(‖z w‖:ℂ) := (div_eq_iff (Complex.ofReal_ne_zero.mpr hnorm.ne')).mp he
  by_cases h : (w:ℂ).re=0
  · have hh := congrArg Complex.im he'
    simp only [Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add] at hh
    have hc := hi w h
    rw [hh] at hc
    nlinarith [mul_nonneg (sq_nonneg (w:ℂ).im) hnorm.le]
  · have hh := congrArg Complex.re he'
    simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero] at hh
    have hc := hr w h
    rw [hh] at hc
    nlinarith [mul_nonneg (sq_nonneg (w:ℂ).re) hnorm.le]

/-- One oriented transverse circle fixes the meridian entry of the
whole boundary degree matrix; the longitude correction can vary. -/
theorem degree_of_slice (F : Boundary → Circle) (a b : ℤ) (c : BoundaryCharacter F a b)
    (v : Circle) (p : Circle → ℝ) (hp : Continuous p)
    (he : ∀ w,F (w,v)=w*unitExp (p w)) : a=1 := by
  let q (w : Circle) := (b:ℝ)*Complex.arg (v:ℂ)+c.correction (w,v)
  have hq : Continuous q := continuous_const.add (c.continuous_correction.comp (continuous_id.prodMk continuous_const))
  have hF (w : Circle) : F (w,v)=w^a*unitExp (q w) := by
    rw [c.formula]
    change w^a*v^b*unitExp (c.correction (w,v))=w^a*unitExp (q w)
    have hv : v^b=unitExp ((b:ℝ)*Complex.arg (v:ℂ)) := by
      rw [unitExp_zpow,show unitExp (Complex.arg (v:ℂ))=v from Circle.exp_arg v]
    rw [hv,mul_assoc,← unitExp_add]
  exact circle_degree_unique (fun w => F (w,v)) a 1 q p hq hp hF (fun w => by simpa only [zpow_one] using he w)

/-- Constant normal phases from the independent framing adjustments
 do not change the orientation of a meridian circle. -/
theorem rotated_slice (F : Boundary → Circle) (a b : ℤ) (c : BoundaryCharacter F a b)
    (v A B : Circle) (p : Circle → ℝ) (hp : Continuous p)
    (he : ∀ w,F (A⁻¹*w,v)=B⁻¹*w*unitExp (p w)) : a=1 := by
  let q (w : Circle) := Complex.arg (B⁻¹*A : Circle).val+p (A*w)
  have hq : Continuous q := continuous_const.add (hp.comp (continuous_const.mul continuous_id))
  apply degree_of_slice F a b c v q hq
  intro w
  have h := he (A*w)
  rw [← mul_assoc,inv_mul_cancel,one_mul] at h
  rw [h,show q w=Complex.arg (B⁻¹*A : Circle).val+p (A*w) from rfl,unitExp_add,
    show unitExp (Complex.arg (B⁻¹*A : Circle).val)=B⁻¹*A from Circle.exp_arg _]
  ac_rfl

variable {X : Type*} [TopologicalSpace X] [T2Space X]
open CoreExteriorFraming NestedPeripheralComparison
variable (L Q : FramedTubes X Unit) (hcore : coreSet L=coreSet Q)
variable (r : ℝ) (hr : 0<r) (hr' : r<1)
variable (hfit : ∀ x : Torus,Q.tube () (CoreTubeFilling.coreMap r hr hr' x)∈L.removed)

/-- A continuous phase on the meridian of one actual nested tube,
computed in the other tube's coordinates, suffices. -/
theorem transition_positive (a b : ℤ)
    (c : BoundaryCharacter (fun x => (transition L Q hcore r hr hr' hfit x).1) a b)
    (v : Circle) (p : Circle → ℝ) (hp : Continuous p)
    (he : ∀ w,(transition L Q hcore r hr hr' hfit (w,v)).1=w*unitExp (p w)) : a=1 :=
  degree_of_slice _ a b c v p hp he

#print axioms positive_normal
#print axioms degree_of_slice
#print axioms rotated_slice
#print axioms transition_positive
end KnotGeometry.MeridianSliceDegree
