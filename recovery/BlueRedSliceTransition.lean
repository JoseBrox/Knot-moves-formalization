import KnotGeometry.BlueRedNormalGeometry

/-! Read the actual nested-tube meridian on the oriented red midpoint
slice, using the full transported tube and the independently normalized
B reference. No annular-product or normal-slice isotopy is assumed. -/
noncomputable section
namespace KnotGeometry.BlueRedSliceTransition
open Set PolygonRealization FramedTubes FramingCoordinates
open BlueReferenceSystem BluePreferredSystem BlueMeridianCharacter BlueRedNormalGeometry BlueRedMeshSlice
open BlueRoundCoordinates CoreExteriorFraming NestedPeripheralComparison CoreTubeFilling
open SolidTorusExtension GlobalFraming BoundaryDegree

private theorem adjust_inverse (n : ℤ) (z : Disk) (w : Circle) :
    ((adjust n).symm (z,w)).1.val=((adjustment n w)⁻¹ : Circle).val*z.val ∧
    ((adjust n).symm (z,w)).2=w := by
  let t := (adjust n).symm (z,w)
  have he := adjust_coords n t
  have hw : t.2=w := by rw [← he.2,show adjust n t=(z,w) from Homeomorph.apply_symm_apply _ _]
  have hz := he.1
  rw [show adjust n t=(z,w) from Homeomorph.apply_symm_apply _ _,hw] at hz
  change z.val=(adjustment n w).val*t.1.val at hz
  refine ⟨?_,hw⟩
  rw [Circle.coe_inv,hz,← mul_assoc,inv_mul_cancel₀ (Circle.coe_ne_zero _),one_mul]

private theorem unit_mul (v : Circle) (z : ℂ) (hz : z≠0) (h : v.val*z≠0) :
    unitFactor (v.val*z) h=v*unitFactor z hz := by
  apply Subtype.ext
  change v.val*z/(‖v.val*z‖:ℂ)=v.val*(z/(‖z‖:ℂ))
  rw [norm_mul,circleNorm,one_mul,mul_div_assoc]

variable (ρ σ : ℝ) (hρ : 0<ρ) (hσ : 0<σ)
variable (D : R2 → ℝ) (hD : Continuous D) (hD0 : D (125,130)=0)

def Z (r : ℝ) (w : Circle) : ℂ :=
  ⟨bend (σ*r*w.val.re)/ρ,(σ*r*w.val.im-D (125,130-bend (σ*r*w.val.re)))/ρ⟩

include hD in
private theorem Z_cont : Continuous (fun p : ℝ × Circle => Z ρ σ D p.1 p.2) := by
  have h₀ : Continuous (fun p : ℝ × Circle => σ*p.1*p.2.val.re) := by fun_prop
  have h₁ : Continuous (fun p : ℝ × Circle => σ*p.1*p.2.val.im) := by fun_prop
  have h₂ := bend_continuous.comp h₀
  have h₃ : Continuous (fun p : ℝ × Circle => D (125,130-bend (σ*p.1*p.2.val.re))) :=
    hD.comp (continuous_const.prodMk (continuous_const.sub h₂))
  exact Complex.equivRealProdCLM.symm.continuous.comp ((h₂.div_const _).prodMk ((h₁.sub h₃).div_const _))

include hD hD0 in
theorem normal_small : ∃ ε : ℝ,0<ε ∧ ∀ r : ℝ,|r|<ε → ∀ w : Circle,‖Z ρ σ D r w‖<1 := by
  let bad : Set (ℝ × Circle) := {p | 1≤‖Z ρ σ D p.1 p.2‖}
  have hb : IsClosed bad := isClosed_le continuous_const (Z_cont ρ σ D hD).norm
  have h0 (w : Circle) : (0,w)∉bad := by
    change ¬1≤‖Z ρ σ D 0 w‖
    have he : Z ρ σ D 0 w=0 := by apply Complex.ext <;> simp [Z,bend_zero,hD0]
    rw [he,norm_zero]; norm_num
  obtain ⟨ε,hε,he⟩ := MiterTube.small_parameter bad hb h0
  exact ⟨ε,hε,fun r hr w => lt_of_not_ge (he r hr w)⟩

include hρ hσ in
private theorem re_sign (r : ℝ) (hr : 0<r) (w : Circle) (hw : w.val.re≠0) :
    0<w.val.re*(Z ρ σ D r w).re := by
  have hm : 0<σ*r := mul_pos hσ hr
  have hs := bend_sign (σ*r*w.val.re) (mul_ne_zero hm.ne' hw)
  change 0<w.val.re*(bend (σ*r*w.val.re)/ρ)
  have ht : 0<σ*r*(w.val.re*bend (σ*r*w.val.re)) := by linear_combination hs
  rw [← mul_div_assoc]
  exact div_pos (pos_of_mul_pos_right ht hm.le) hρ

include hρ hσ hD0 in
private theorem im_sign (r : ℝ) (hr : 0<r) (w : Circle) (hw : w.val.re=0) :
    0<w.val.im*(Z ρ σ D r w).im := by
  have hn : w.val.im≠0 := by
    intro hi
    exact Circle.coe_ne_zero w (Complex.ext hw hi)
  change 0<w.val.im*((σ*r*w.val.im-D (125,130-bend (σ*r*w.val.re)))/ρ)
  rw [hw,mul_zero,bend_zero,sub_zero,hD0,sub_zero,← mul_div_assoc]
  apply div_pos _ hρ
  calc
    w.val.im*(σ*r*w.val.im)=σ*r*w.val.im^2 := by ring
    _>0 := mul_pos (mul_pos hσ hr) (sq_pos_of_ne_zero hn)

include hρ hσ hD0 in
private theorem normal_ne (r : ℝ) (hr : 0<r) (w : Circle) : Z ρ σ D r w≠0 := by
  intro he
  by_cases hw : w.val.re=0
  · have h := im_sign ρ σ hρ hσ D hD0 r hr w hw
    rw [he,Complex.zero_im,mul_zero] at h; exact (lt_irrefl 0 h)
  · have h := re_sign ρ σ hρ hσ D r hr w hw
    rw [he,Complex.zero_re,mul_zero] at h; exact (lt_irrefl 0 h)

variable (L Q : FramedTubes Sphere3 Unit) (G : R3 ≃ₜ R3) (P : R2 ≃ₜ R2)
variable (ns nt : ℤ)
variable (hL : ∀ t : Torus,L.tube () t=blueSphere (G (MiterTube.tube (frames 2) ρ (adjust ns t))))
variable (hQ : ∀ t : Torus,Q.tube () t=blueSphere (MiterTube.tube targetFrames σ (adjust nt t)))
variable (hG : ∀ p : R3,40<p.1 → G p=((P (projection p)).1,(P (projection p)).2,p.2.2+D (projection p)))
variable (hline : ∀ u : ℝ,|u|≤1 → P (125,130-bend u)=(100-u,105))
variable (hcore : coreSet L=coreSet Q)

include hρ hL hQ hG hline in
private theorem slice_value (r : ℝ) (hr : 0<r) (hr' : r<1) (w : Circle)
    (hu : |σ*r*w.val.re|≤1) (hz : ‖Z ρ σ D r w‖≤1) :
    L.tube () ((adjust ns).symm (diskOf (Z ρ σ D r w) hz,ws))=
      Q.tube () (coreMap r hr hr' (asDisk ((adjustment nt wt)⁻¹*w),wt)) := by
  rw [hL,Homeomorph.apply_symm_apply,source_mid,hQ,adjust_radial]
  change _=blueSphere (MiterTube.tube targetFrames σ ((coreMap r hr hr' (asDisk w,wt)).1,wt))
  rw [target_mid]
  congr 1
  let u := σ*r*w.val.re
  have hre : ρ*(Z ρ σ D r w).re=bend u := by change ρ*(bend u/ρ)=bend u; field_simp [hρ.ne']
  have him : ρ*(Z ρ σ D r w).im=σ*r*w.val.im-D (125,130-bend u) := by
    change ρ*((σ*r*w.val.im-D (125,130-bend u))/ρ)=_; field_simp [hρ.ne']
  change G (125,130-ρ*(Z ρ σ D r w).re,1+ρ*(Z ρ σ D r w).im)=(100-σ*(r • w.val).re,105,1+σ*(r • w.val).im)
  rw [hre,him,hG _ (by norm_num)]
  change ((P (125,130-bend u)).1,(P (125,130-bend u)).2,1+(σ*r*w.val.im-D (125,130-bend u))+D (125,130-bend u))=_
  rw [hline u hu]
  simp [Complex.real_smul,Complex.mul_re,Complex.mul_im,u]; ring_nf <;> simp

include hρ hσ hD hD0 hL hQ hG hline hcore in
/-- A sufficiently small actual independent B tube lies inside the
transported red tube and has positive meridional exponent there. -/
theorem positive : ∃ (r : ℝ) (hr : 0<r) (hr' : r<1)
    (hfit : ∀ x : Torus,Q.tube () (coreMap r hr hr' x)∈L.removed),
    ∀ a b : ℤ,BoundaryCharacter (fun x => (transition L Q hcore r hr hr' hfit x).1) a b → a=1 := by
  obtain ⟨ε,hε,he⟩ := normal_small ρ σ D hD hD0
  obtain ⟨r,hr,hr',hrb,hfit⟩ := fit_below L Q hcore (min ε (1/σ)) (lt_min hε (by positivity))
  have hz (w : Circle) : ‖Z ρ σ D r w‖≤1 := (he r (by rw [abs_of_pos hr]; exact hrb.trans_le (min_le_left _ _)) w).le
  have hu (w : Circle) : |σ*r*w.val.re|≤1 := by
    rw [abs_mul,abs_of_pos (mul_pos hσ hr)]
    have hh : σ*r≤1 := by nlinarith [(lt_div_iff₀ hσ).mp (hrb.trans_le (min_le_right _ _))]
    have hw : |w.val.re|≤1 := by simpa [circleNorm] using Complex.abs_re_le_norm w.val
    exact (mul_le_mul hh hw (abs_nonneg _) zero_le_one).trans (by norm_num)
  let n := normal_ne ρ σ hρ hσ D hD0 r hr
  obtain ⟨p,hp,hphase⟩ := MeridianSliceDegree.positive_normal (Z ρ σ D r)
    ((Z_cont ρ σ D hD).comp (continuous_const.prodMk continuous_id)) n
    (re_sign ρ σ hρ hσ D r hr) (im_sign ρ σ hρ hσ D hD0 r hr)
  refine ⟨r,hr,hr',hfit,?_⟩
  intro a b c
  apply MeridianSliceDegree.rotated_slice _ a b c wt (adjustment nt wt) (adjustment ns ws) p hp
  intro w
  let v : Boundary := ((adjustment nt wt)⁻¹*w,wt)
  let t : Torus := (adjust ns).symm (diskOf (Z ρ σ D r w) (hz w),ws)
  have ht : coord L (inner L Q hcore r hr hr' hfit v)=t := by
    apply L.injective_tube ()
    rw [coord_value]
    exact (slice_value ρ σ hρ D L Q G P ns nt hL hQ hG hline r hr hr' w (hu w) (hz w)).symm
  have hv := (adjust_inverse ns (diskOf (Z ρ σ D r w) (hz w)) ws).1
  have hval : (coord L (inner L Q hcore r hr hr' hfit v)).1.val=((adjustment ns ws)⁻¹ : Circle).val*Z ρ σ D r w := ht ▸ hv
  change unitFactor (coord L (inner L Q hcore r hr hr' hfit v)).1.val (coord_ne L _)=(adjustment ns ws)⁻¹*w*unitExp (p w)
  rw [show unitFactor (coord L (inner L Q hcore r hr hr' hfit v)).1.val (coord_ne L _)=
    unitFactor (((adjustment ns ws)⁻¹ : Circle).val*Z ρ σ D r w) (mul_ne_zero (Circle.coe_ne_zero _) (n w)) from by congr 1]
  rw [unit_mul _ _ (n w),hphase w,mul_assoc]

#print axioms normal_small
#print axioms positive
end KnotGeometry.BlueRedSliceTransition
