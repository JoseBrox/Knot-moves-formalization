import KnotGeometry.PlanarAngleGerm
import KnotGeometry.PolarProfileOrder

/-! Compose the exact planar stereographic, radial compression and
polar angle germs. The result extends the entire restricted normal
section by a disk homeomorphism fixing the complete boundary. -/
noncomputable section
namespace KnotGeometry.PolarSectionExtension
open Set FramedTubes FramingCoordinates StereographicExterior CoreTubeFilling
open PlanarGermExtension PlanarStereographicGerm PlanarAngleGerm DiskPointTransport
set_option maxHeartbeats 1500000

variable (f : ℝ × ℝ → ℝ)

def center : ℝ := f (1,0)
def compressed (z : ℂ) : ℂ := ⟨f (1+z.re,z.im)-center f,z.im⟩

theorem compressed_continuous (hf : Continuous f) : Continuous (compressed f) :=
  Complex.equivRealProdCLM.symm.continuous.comp (((hf.comp (by fun_prop)).sub continuous_const).prodMk Complex.continuous_im)

theorem compressed_zero : compressed f 0=0 := by apply Complex.ext <;> simp [compressed,center]

/-- The radial coordinate has positive orientation, including through
any piecewise-defined breakpoints. -/
theorem compressed_realized (hf : Continuous f) (η : ℝ) (hη : 0<η)
    (hm : ∀ h : ℝ,|h|≤η → StrictMonoOn (fun x => f (1+x,h)) (Icc (-η) η)) : Realized (compressed f) := by
  apply fibre_re (fun p => f (1+p.2,p.1)-center f) (by exact (hf.comp (by fun_prop)).sub continuous_const) (by simp [center]) η hη
  intro h hh x hx y hy hxy
  exact sub_lt_sub_right (hm h hh hx hy hxy) _

variable (κ : ℝ) (w : _root_.Circle)

def sectionGerm (z : ℂ) : ℂ :=
  f (1+(stereographic z).re,(stereographic z).im) • (w*Circle.exp (κ*(stereographic z).im)).val

/-- An explicit supported ambient extension, obtained by composing
five coordinate germs and a supported rotation and translation. -/
theorem section_realized (hf : Continuous f) (η : ℝ) (hη : 0<η)
    (hm : ∀ h : ℝ,|h|≤η → StrictMonoOn (fun x => f (1+x,h)) (Icc (-η) η))
    (hr : 0<center f) (hr' : center f<1) (hκ : 0<κ) : Realized (sectionGerm f κ w) := by
  let A := compressed f ∘ stereographic
  have hA := realized_comp stereographic_realized (compressed_realized f hf η hη hm) stereographic_continuous.continuousAt stereographic_zero
  have hAc : Continuous A := (compressed_continuous f hf).comp stereographic_continuous
  have hA0 : A 0=0 := by change compressed f (stereographic 0)=0; rw [stereographic_zero,compressed_zero]
  let B := polar (center f) κ ∘ A
  have hB := realized_comp hA (polar_realized (center f) κ hr hκ) hAc.continuousAt hA0
  have hBc : Continuous B := (polar_continuous (center f) κ).comp hAc
  have hB0 : B 0=0 := by change polar (center f) κ (A 0)=0; rw [hA0,polar_zero]
  let D := fun z : ℂ => w.val*B z
  have hD := realized_comp hB (rotation_realized w) hBc.continuousAt hB0
  have hDc : Continuous D := continuous_const.mul hBc
  have hD0 : D 0=0 := by change w.val*B 0=0; rw [hB0,mul_zero]
  let p : ℂ := (center f) • w.val
  have hp : ‖p‖<1 := by unfold p; rw [norm_smul,Real.norm_of_nonneg hr.le,circleNorm,mul_one]; exact hr'
  have he := realized_comp hD (translation_realized p hp) hDc.continuousAt hD0
  apply realized_congr he 1 zero_lt_one
  intro z hz
  change D z+p=sectionGerm f κ w z
  unfold D B A p sectionGerm polar compressed
  simp only [Function.comp_apply,add_sub_cancel,Complex.real_smul,Circle.coe_mul]
  ring

/-- Exact compatibility with a smaller radial restriction of the
original product tube. -/
theorem rad_scaled (k a : ℝ) (ha : 0<a) (ha' : a<1) (z : Disk) :
    BluePolarTube.rad k (scaledDisk a ha ha' z)=BluePolarTube.rad (k*a) z := by
  unfold BluePolarTube.rad normalRadius
  change Real.sqrt (1-‖k • (a • z.val)‖^2)/(1-k*(a • z.val).re)=_
  rw [smul_smul,Complex.smul_re,smul_eq_mul,mul_assoc]

theorem ht_scaled (k a : ℝ) (ha : 0<a) (ha' : a<1) (z : Disk) :
    BluePolarTube.ht k (scaledDisk a ha ha' z)=BluePolarTube.ht (k*a) z := by
  unfold BluePolarTube.ht
  change k*(a • z.val).im/(1-k*(a • z.val).re)=_
  rw [Complex.smul_im,Complex.smul_re,smul_eq_mul,smul_eq_mul,mul_assoc,mul_assoc]

/-- The sought boundary-relative disk homeomorphism, with exact
parametrization (not merely image equality) on a smaller disk. -/
theorem disk_extension (hf : Continuous f) (η : ℝ) (hη : 0<η)
    (hm : ∀ h : ℝ,|h|≤η → StrictMonoOn (fun x => f (1+x,h)) (Icc (-η) η))
    (hr : 0<center f) (hr' : center f<1) (hκ : 0<κ)
    (k : ℝ) (hk : 0<k) (hk' : k<1) (P : Disk → Disk)
    (hP : ∀ z,(P z).val=f (BluePolarTube.rad k z,BluePolarTube.ht k z) • (w*Circle.exp (κ*BluePolarTube.ht k z)).val) :
    ∃ (a : ℝ) (ha : 0<a) (ha' : a<1) (s : ℝ) (hs : 0<s) (hs' : s<1) (H : Disk ≃ₜ Disk),
      (∀ w : _root_.Circle,H (asDisk w)=asDisk w) ∧
      (∀ z,H (scaledDisk s hs hs' z)=P (scaledDisk a ha ha' z)) := by
  obtain ⟨F,hF,d,hd,he⟩ := section_realized f κ w hf η hη hm hr hr' hκ
  let a := min (d/2) (1/4)
  have ha : 0<a := lt_min (by positivity) (by norm_num)
  have ha' : a<1 := (min_le_right _ _).trans_lt (by norm_num)
  let s := k*a
  have hs : 0<s := mul_pos hk ha
  have hs_lt : s<a := by exact mul_lt_of_lt_one_left ha hk'
  have hs' : s<1 := hs_lt.trans ha'
  refine ⟨a,ha,ha',s,hs,hs',restrictDisk F hF,restrictDisk_boundary F hF,?_⟩
  intro z
  apply Subtype.ext
  change F (s • z.val)=(P (scaledDisk a ha ha' z)).val
  have hz : ‖s • z.val‖<d := by
    rw [norm_smul,Real.norm_of_nonneg hs.le]
    exact (mul_le_of_le_one_right hs.le (diskNorm z)).trans_lt (hs_lt.trans ((min_le_left _ _).trans_lt (by linarith)))
  rw [he _ hz,hP,rad_scaled,ht_scaled]
  have hx : s*z.val.re≤1/2 := by
    have hz := (abs_le.mp ((Complex.abs_re_le_norm z.val).trans (diskNorm z))).2
    have hh := mul_le_of_le_one_right hs.le hz
    exact hh.trans (hs_lt.le.trans ((min_le_right _ _).trans (by norm_num)))
  unfold sectionGerm
  rw [exact_stereographic s hs hs' z hx]
  change f (1+(BluePolarTube.rad s z-1),BluePolarTube.ht s z) • (w*Circle.exp (κ*BluePolarTube.ht s z)).val=_
  rw [show 1+(BluePolarTube.rad s z-1)=BluePolarTube.rad s z by ring]

#print axioms compressed_realized
#print axioms section_realized
#print axioms rad_scaled
#print axioms ht_scaled
#print axioms disk_extension
end KnotGeometry.PolarSectionExtension
