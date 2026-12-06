import KnotGeometry.CorrectedMeridionalSphere
import KnotGeometry.SmoothRadialInverse

/-! Exact local inverse coordinates for the corrected meridional
sphere homeomorphism. The phases and the ratio of the two norms
recover the ordinary torus patches and the signed seam patch.
These identities do not assume smoothness of the inverse. -/
noncomputable section
namespace KnotGeometry.MeridionalInverseCoordinates
open Set
open CorrectedMeridionalSphere
open ActualFillingCollar ActualFillingInteriors ActualSmoothPatches
open SmoothFillingTransitions SmoothRadialDisk SmoothRadialInverse
open SolidTorusExtension (unitFactor)

def direction (z : ℂ) : Circle :=
  if hz : z=0 then 1 else unitFactor z hz

theorem scale_norm (s : ℝ) (u : Circle) (hs : 0≤s) :
    ‖s • u.val‖=s := by
  rw [norm_smul,Real.norm_of_nonneg hs,circleNorm,mul_one]

theorem scaled_nonzero (s : ℝ) (u : Circle) (hs : 0<s) :
    s • u.val≠0 := by
  intro he
  have hh := scale_norm s u hs.le
  rw [he,norm_zero] at hh
  linarith

theorem direction_scaled (s : ℝ) (u : Circle) (hs : 0<s) :
    direction (s • u.val)=u := by
  rw [direction,dif_neg (scaled_nonzero s u hs)]
  apply Subtype.ext
  change (s • u.val)/(‖s • u.val‖:ℂ)=u.val
  rw [scale_norm s u hs.le,Complex.real_smul]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')

theorem recover_scaled (s : ℝ) (z : ℂ) (u : Circle) (hs : 0<s) :
    ‖s • u.val‖⁻¹ • (s • z)=z := by
  rw [scale_norm s u hs.le,smul_smul,inv_mul_cancel₀ hs.ne',one_smul]

def leftInverse (p : ℂ × ℂ) : Ambient :=
  (‖p.2‖⁻¹ • p.1,direction p.2)

def rightInverse (p : ℂ × ℂ) : Ambient :=
  (unradial (‖p.1‖⁻¹ • p.2),direction p.1)

def seamInverse (p : ℂ × ℂ) : Boundary × ℝ :=
  ((direction p.2,direction p.1),1-‖p.1‖/‖p.2‖)

theorem left_scale_pos (x : Torus) :
    0<(KnotGeometry.radius (x.1.val,x.2.val))⁻¹ :=
  inv_pos.mpr (radius_positive (leftEmbedding x))

theorem right_scale_pos (x : Torus) :
    0<(KnotGeometry.radius (x.2.val,radial x.1.val))⁻¹ :=
  inv_pos.mpr (radius_positive (rightEmbedding (torusCorrection x)))

theorem left_recover (x : Torus) :
    leftInverse (correctedSphere (left h x)).val=interiorVal x := by
  rw [corrected_left]
  exact Prod.ext (recover_scaled _ _ _ (left_scale_pos x))
    (direction_scaled _ _ (left_scale_pos x))

theorem right_recover (x : Torus) :
    rightInverse (correctedSphere (right h x)).val=interiorVal x := by
  rw [corrected_right]
  apply Prod.ext
  · change unradial
      (‖(KnotGeometry.radius (x.2.val,radial x.1.val))⁻¹ • x.2.val‖⁻¹ •
        ((KnotGeometry.radius (x.2.val,radial x.1.val))⁻¹ • radial x.1.val))=x.1.val
    rw [recover_scaled _ _ _ (right_scale_pos x),unradial_radial _ (diskNorm x.1)]
  · exact direction_scaled _ _ (right_scale_pos x)

theorem left_second_ne (x : Torus) :
    (correctedSphere (left h x)).val.2≠0 := by
  rw [corrected_left]
  exact scaled_nonzero _ _ (left_scale_pos x)

theorem right_first_ne (x : Torus) :
    (correctedSphere (right h x)).val.1≠0 := by
  rw [corrected_right]
  exact scaled_nonzero _ _ (right_scale_pos x)

theorem right_ratio_inner (x : Inner) :
    ‖‖(correctedSphere (rightInner h x)).val.1‖⁻¹ •
      (correctedSphere (rightInner h x)).val.2‖<1 := by
  change ‖‖(correctedSphere (right h x.val)).val.1‖⁻¹ •
    (correctedSphere (right h x.val)).val.2‖<1
  rw [corrected_right]
  change ‖‖(KnotGeometry.radius (x.val.2.val,radial x.val.1.val))⁻¹ • x.val.2.val‖⁻¹ •
    ((KnotGeometry.radius (x.val.2.val,radial x.val.1.val))⁻¹ • radial x.val.1.val)‖<1
  rw [recover_scaled _ _ _ (right_scale_pos x.val)]
  exact (diskHomeo_inner x.val.1).2 x.property

theorem seam_t_pos (p : Strip) : 0<1-p.val.2 := by
  have hh := (abs_lt.mp (show |p.val.2|<(1/2:ℝ) from p.property)).2
  linarith

theorem seam_scale_pos (p : Strip) :
    0<(Real.sqrt ((1-p.val.2)^2+1))⁻¹ := by
  apply inv_pos.mpr
  apply Real.sqrt_pos.2
  positivity

theorem seam_recover (p : Strip) (hp : -(1/4:ℝ)≤p.val.2) :
    seamInverse (correctedSphere (fromStripRaw h p)).val=p.val := by
  rw [corrected_strip_explicit p hp]
  let s := (Real.sqrt ((1-p.val.2)^2+1))⁻¹
  have hs : 0<s := seam_scale_pos p
  have ht := seam_t_pos p
  change ((direction (s • p.val.1.1.val),
    direction (s • ((1-p.val.2) • p.val.1.2.val))),
    1-‖s • ((1-p.val.2) • p.val.1.2.val)‖/‖s • p.val.1.1.val‖)=p.val
  apply Prod.ext
  · apply Prod.ext
    · exact direction_scaled _ _ hs
    · rw [smul_smul,direction_scaled _ _ (mul_pos hs ht)]
  · rw [smul_smul,scale_norm _ _ (mul_nonneg hs.le ht.le),scale_norm _ _ hs.le]
    field_simp [hs.ne']
    <;> ring

theorem seam_nonzero (p : Strip) (hp : -(1/4:ℝ)≤p.val.2) :
    (correctedSphere (fromStripRaw h p)).val.1≠0 ∧
    (correctedSphere (fromStripRaw h p)).val.2≠0 := by
  rw [corrected_strip_explicit p hp]
  let s := (Real.sqrt ((1-p.val.2)^2+1))⁻¹
  have hs : 0<s := seam_scale_pos p
  change s • ((1-p.val.2) • p.val.1.2.val)≠0 ∧ s • p.val.1.1.val≠0
  rw [smul_smul]
  exact ⟨scaled_nonzero _ _ (mul_pos hs (seam_t_pos p)),scaled_nonzero _ _ hs⟩

theorem left_patch_recover (q : Q h) (hq : q∈(leftPatch h).source) :
    leftInverse (correctedSphere q).val=leftPatch h q := by
  rw [leftPatch_source] at hq
  obtain ⟨x,rfl⟩ := hq
  rw [leftPatch_apply]
  exact left_recover x.val

theorem right_patch_recover (q : Q h) (hq : q∈(rightPatch h).source) :
    rightInverse (correctedSphere q).val=rightPatch h q := by
  rw [rightPatch_source] at hq
  obtain ⟨x,rfl⟩ := hq
  rw [rightPatch_apply]
  exact right_recover x.val

theorem seam_patch_actual (q : Q h) (hq : q∈(seamPatch h).source) :
    seamPatch h q=signed h q := by
  rw [seamPatch_source] at hq
  exact seamPatch_apply h ⟨q,hq⟩

theorem seam_patch_recover (q : Q h) (hq : q∈(seamPatch h).source)
    (ht : -(1/4:ℝ)≤(seamPatch h q).2) :
    seamInverse (correctedSphere q).val=seamPatch h q := by
  have hq' : q∈collarSet h := (seamPatch_source h) ▸ hq
  let p := toStrip h ⟨q,hq'⟩
  have he : fromStripRaw h p=q := congrArg Subtype.val (collar_inverse h ⟨q,hq'⟩)
  have hp : p.val=seamPatch h q := (seam_patch_actual q hq).symm
  have ht' : -(1/4:ℝ)≤p.val.2 := by rw [hp]; exact ht
  have hv := seam_recover p ht'
  rwa [he,hp] at hv

theorem seam_patch_nonzero (q : Q h) (hq : q∈(seamPatch h).source)
    (ht : -(1/4:ℝ)≤(seamPatch h q).2) :
    (correctedSphere q).val.1≠0 ∧ (correctedSphere q).val.2≠0 := by
  have hq' : q∈collarSet h := (seamPatch_source h) ▸ hq
  let p := toStrip h ⟨q,hq'⟩
  have he : fromStripRaw h p=q := congrArg Subtype.val (collar_inverse h ⟨q,hq'⟩)
  have hp : p.val=seamPatch h q := (seam_patch_actual q hq).symm
  have ht' : -(1/4:ℝ)≤p.val.2 := by rw [hp]; exact ht
  have hv := seam_nonzero p ht'
  rwa [he] at hv

#print axioms scale_norm
#print axioms direction_scaled
#print axioms recover_scaled
#print axioms left_recover
#print axioms right_recover
#print axioms left_second_ne
#print axioms right_first_ne
#print axioms right_ratio_inner
#print axioms seam_recover
#print axioms seam_nonzero
#print axioms left_patch_recover
#print axioms right_patch_recover
#print axioms seam_patch_recover
#print axioms seam_patch_nonzero
end KnotGeometry.MeridionalInverseCoordinates
