import KnotGeometry.SmoothRadialDisk
import KnotGeometry.ActualFillingAtlas
import KnotGeometry.FramedUnknot

/-! The corrected actual meridional-filling homeomorphism to the
ordinary unit sphere, and its single ambient formula across an open
signed seam. This uses the already constructed filling atlas; it
does not define a manifold by transporting the sphere atlas. -/
noncomputable section
namespace KnotGeometry.CorrectedMeridionalSphere
open Set
open scoped Manifold ContDiff
open SmoothMeridianProfile SmoothRadialDisk ActualFillingCollar
open TorusSeamAtlas (boundarySwap)
open FramedUnknot

local instance : Fact (Module.finrank ℝ ℂ = 1+1) := finrank_real_complex_fact'

abbrev h : Angular := boundarySwap.toHomeomorph

def torusCorrection : Torus ≃ₜ Torus := diskHomeo.prodCongr (Homeomorph.refl Circle)

theorem torusCorrection_boundary (b : Boundary) :
    torusCorrection (fillingInclusion b)=fillingInclusion b := by
  apply Prod.ext
  · exact diskHomeo_boundary b.1
  · rfl

def quotientCorrection : Q h ≃ₜ Filling meridional :=
  changeGluingBoth _ _ _ _ (Homeomorph.refl Torus) torusCorrection (Equiv.refl Boundary)
    (fun _ => rfl) torusCorrection_boundary

def correctedSphere : Q h ≃ₜ Sphere3 :=
  quotientCorrection.trans meridionalSphere

def normalizedVector (p : ℂ × ℂ) : ℂ × ℂ :=
  (KnotGeometry.radius p)⁻¹ • p

theorem normalized_scale (s : ℝ) (p : ℂ × ℂ) (hs : 0<s) :
    normalizedVector (s • p)=normalizedVector p := by
  simp only [normalizedVector,radius_scale s p hs.le,smul_smul]
  congr 1
  by_cases hr : KnotGeometry.radius p=0
  · simp [hr]
  · field_simp [hs.ne',hr]

theorem corrected_left (x : Torus) :
    (correctedSphere (left h x)).val=normalizedVector (x.1.val,x.2.val) := rfl

theorem corrected_right (x : Torus) :
    (correctedSphere (right h x)).val=normalizedVector (x.2.val,radial x.1.val) := rfl

theorem radial_scale_circle (u : Circle) (r : ℝ) (hr : 0<r) :
    radial (r • u.val)=profile r • u.val := by
  rw [radial,norm_smul,Real.norm_of_nonneg hr.le,circleNorm,mul_one,smul_smul,
    div_mul_cancel₀ _ hr.ne']

/-- In a two-sided neighborhood of the seam the corrected map has
one formula in the signed collar coordinate, with no case split
at zero and no maximum or absolute-value operation. -/
theorem corrected_strip_value (p : Strip) (hp : -(1/4:ℝ)≤p.val.2) :
    (correctedSphere (fromStripRaw h p)).val=
      normalizedVector ((1-p.val.2) • p.val.1.2.val,p.val.1.1.val) := by
  by_cases ht : 0≤p.val.2
  · rw [fromStrip_pos h p ht,corrected_left]
    rfl
  · have ht' := le_of_not_ge ht
    rw [fromStrip_neg h p ht',corrected_right]
    change normalizedVector (p.val.1.2.val,radial ((1+p.val.2) • p.val.1.1.val))=_
    have hr : 0<1+p.val.2 := by linarith
    have hr' : 1+p.val.2≤1 := by linarith
    rw [radial_scale_circle _ _ hr]
    have hk := profile_positive _ hr hr'
    have hmul : profile (1+p.val.2)*(1-p.val.2)=1 := by
      rw [← seam_ratio p.val.2 hp ht',mul_inv_cancel₀ hk.ne']
    have he : (p.val.1.2.val,profile (1+p.val.2) • p.val.1.1.val) =
        profile (1+p.val.2) • ((1-p.val.2) • p.val.1.2.val,p.val.1.1.val) := by
      apply Prod.ext
      · change p.val.1.2.val=profile (1+p.val.2) • ((1-p.val.2) • p.val.1.2.val)
        rw [smul_smul,hmul,one_smul]
      · rfl
    rw [he,normalized_scale _ _ hk]

theorem seam_vector_sumSq (b : Boundary) (t : ℝ) :
    sumSq ((1-t) • b.2.val,b.1.val)=(1-t)^2+1 := by
  rw [sumSq,norm_smul,Real.norm_eq_abs,circleNorm,circleNorm,mul_one,sq_abs]
  norm_num

/-- The corrected seam formula uses the strictly positive smooth
scalar denominator sqrt((1-t)^2+1). -/
theorem seam_vector_radius (b : Boundary) (t : ℝ) :
    KnotGeometry.radius ((1-t) • b.2.val,b.1.val)=Real.sqrt ((1-t)^2+1) := by
  rw [KnotGeometry.radius,seam_vector_sumSq]

theorem corrected_strip_explicit (p : Strip) (hp : -(1/4:ℝ)≤p.val.2) :
    (correctedSphere (fromStripRaw h p)).val=
      (Real.sqrt ((1-p.val.2)^2+1))⁻¹ •
        ((1-p.val.2) • p.val.1.2.val,p.val.1.1.val) := by
  rw [corrected_strip_value p hp,normalizedVector,seam_vector_radius]

#print axioms torusCorrection_boundary
#print axioms quotientCorrection
#print axioms correctedSphere
#print axioms normalized_scale
#print axioms corrected_left
#print axioms corrected_right
#print axioms radial_scale_circle
#print axioms corrected_strip_value
#print axioms seam_vector_sumSq
#print axioms seam_vector_radius
#print axioms corrected_strip_explicit
end KnotGeometry.CorrectedMeridionalSphere
