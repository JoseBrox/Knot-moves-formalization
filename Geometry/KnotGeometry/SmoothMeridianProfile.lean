import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! A smooth positive radial reparametrization for the standard
meridional gluing. The ordinary max-norm radial homeomorphism of the
bidisk sphere need not be smooth in the signed collar 1-r. On the
right torus use the identity near the core and the profile 1/(2-r)
near the boundary. In signed seam coordinates the ratio of the two
sphere radii is then exactly 1-t on both sides. The strict positive
derivative is proved, so this is not just a continuous reparametrization. -/
noncomputable section
namespace KnotGeometry.SmoothMeridianProfile
open Set Filter
open scoped Topology ContDiff

theorem expGlue_mono : Monotone expNegInvGlue := by
  intro x y hxy
  by_cases hx : x≤0
  · rw [expNegInvGlue.zero_of_nonpos hx]
    exact expNegInvGlue.nonneg y
  · have hx' : 0<x := lt_of_not_ge hx
    have hy : 0<y := hx'.trans_le hxy
    rw [expNegInvGlue,if_neg hx,expNegInvGlue,if_neg (not_le_of_gt hy)]
    apply Real.exp_le_exp.mpr
    have hh := one_div_le_one_div_of_le hx' hxy
    simpa only [one_div,neg_le_neg_iff] using hh

theorem transition_mono : Monotone Real.smoothTransition := by
  intro x y hxy
  unfold Real.smoothTransition
  apply (div_le_div_iff₀ (Real.smoothTransition.pos_denom x)
    (Real.smoothTransition.pos_denom y)).2
  have ha := expGlue_mono hxy
  have hb := expGlue_mono (show 1-y≤1-x by linarith)
  have hc := mul_le_mul ha hb (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
  nlinarith only [hc]

def cutoff (r : ℝ) : ℝ := Real.smoothTransition (4*r-2)

theorem cutoff_mono : Monotone cutoff := by
  intro x y h
  exact transition_mono (show 4*x-2≤4*y-2 by linarith)

theorem cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem cutoff_zero (r : ℝ) (h : r≤1/2) : cutoff r=0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem cutoff_one (r : ℝ) (h : 3/4≤r) : cutoff r=1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoff_nonneg (r : ℝ) : 0≤cutoff r := Real.smoothTransition.nonneg _
theorem cutoff_le_one (r : ℝ) : cutoff r≤1 := Real.smoothTransition.le_one _

/-- Monotonicity gives the derivative sign, via the actual right
difference quotients. The pinned mathlib version supplies the limit. -/
theorem derivative_nonneg_of_mono {f : ℝ → ℝ} (hm : Monotone f)
    {r d : ℝ} (hd : HasDerivAt f d r) : 0≤d := by
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0<t := ht
  have hf : f r≤f (r+t) := hm (by linarith)
  change 0≤t⁻¹*(f (r+t)-f r)
  exact mul_nonneg (inv_nonneg.mpr hp.le) (sub_nonneg.mpr hf)

def profile (r : ℝ) : ℝ := r+cutoff r*((2-r)⁻¹-r)

theorem profile_near_core (r : ℝ) (h : r≤1/2) : profile r=r := by
  simp [profile,cutoff_zero r h]

theorem profile_near_seam (r : ℝ) (h : 3/4≤r) : profile r=(2-r)⁻¹ := by
  rw [profile,cutoff_one r h,one_mul]
  ring

theorem profile_zero : profile 0=0 := profile_near_core 0 (by norm_num)
theorem profile_one : profile 1=1 := by rw [profile_near_seam 1 (by norm_num)]; norm_num

theorem profile_smoothAt (r : ℝ) (hr : r<2) : ContDiffAt ℝ ∞ profile r := by
  have h : ContDiffAt ℝ ∞ (fun x : ℝ => (2-x)⁻¹) r :=
    (contDiffAt_const.sub contDiffAt_id).inv (by linarith : 2-r≠0)
  exact contDiffAt_id.add (cutoff_smooth.contDiffAt.mul (h.sub contDiffAt_id))

theorem reciprocal_ge (r : ℝ) (hr : r<2) : r≤(2-r)⁻¹ := by
  rw [← one_div]
  apply (le_div_iff₀ (show 0<2-r by linarith)).2
  nlinarith [sq_nonneg (r-1)]

theorem profile_derivative_pos (r : ℝ) (hr : r<2) : 0<deriv profile r := by
  have hc : HasDerivAt cutoff (deriv cutoff r) r :=
    (cutoff_smooth.differentiable (by simp) r).hasDerivAt
  have hcn := derivative_nonneg_of_mono cutoff_mono hc
  have hd : HasDerivAt (fun x : ℝ => (2-x)⁻¹) (1/(2-r)^2) r := by
    convert ((hasDerivAt_const r (2:ℝ)).sub (hasDerivAt_id r)).inv
      (show 2-r≠0 by linarith) using 1 <;> norm_num
  have hf : HasDerivAt profile
      (1+deriv cutoff r*((2-r)⁻¹-r)+cutoff r*(1/(2-r)^2-1)) r := by
    convert (hasDerivAt_id r).add (hc.mul (hd.sub (hasDerivAt_id r))) using 1 <;>
      simp only [profile,id_eq] <;> ring
  rw [hf.deriv]
  have hp : 0<1/(2-r)^2 :=
    div_pos zero_lt_one (pow_pos (sub_pos.mpr hr) 2)
  have hm : 0<(1-cutoff r)+cutoff r*(1/(2-r)^2) := by
    by_cases h : cutoff r=1
    · simpa [h] using hp
    · exact add_pos_of_pos_of_nonneg
        (sub_pos.mpr (lt_of_le_of_ne (cutoff_le_one r) h))
        (mul_nonneg (cutoff_nonneg r) hp.le)
  have hn := mul_nonneg hcn (sub_nonneg.mpr (reciprocal_ge r hr))
  nlinarith only [hm,hn]

theorem profile_continuousOn : ContinuousOn profile (Icc (0:ℝ) 1) :=
  fun r hr => (profile_smoothAt r (by linarith [hr.2])).continuousAt.continuousWithinAt

theorem profile_strictMono : StrictMonoOn profile (Icc (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) profile_continuousOn
  intro r hr
  have h := interior_subset hr
  exact profile_derivative_pos r (by linarith [h.2])

theorem profile_image : profile '' Icc (0:ℝ) 1 = Icc (0:ℝ) 1 := by
  apply Subset.antisymm
  · rintro y ⟨r,hr,rfl⟩
    have hm := profile_strictMono.monotoneOn
    have hl := hm (show (0:ℝ)∈Icc (0:ℝ) 1 by simp) hr hr.1
    have hu := hm hr (show (1:ℝ)∈Icc (0:ℝ) 1 by simp) hr.2
    rw [profile_zero] at hl
    rw [profile_one] at hu
    exact ⟨hl,hu⟩
  · have h := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) profile_continuousOn
    rw [profile_zero,profile_one] at h
    exact h

/-- In a collar of the seam the signed radial coordinate is the
same smooth ratio from both halves, including at the seam. -/
theorem seam_ratio (t : ℝ) (ht : -(1/4:ℝ)≤t) (ht' : t≤0) :
    (profile (1+t))⁻¹=1-t := by
  rw [profile_near_seam (1+t) (by linarith),inv_inv]
  ring

#print axioms expGlue_mono
#print axioms transition_mono
#print axioms cutoff_mono
#print axioms cutoff_smooth
#print axioms derivative_nonneg_of_mono
#print axioms profile_near_core
#print axioms profile_near_seam
#print axioms profile_smoothAt
#print axioms profile_derivative_pos
#print axioms profile_strictMono
#print axioms profile_image
#print axioms seam_ratio
end KnotGeometry.SmoothMeridianProfile
