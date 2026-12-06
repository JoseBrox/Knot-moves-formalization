import KnotGeometry.SmoothRadialDisk
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! The inverse of the actual disk radial correction is smooth on
the ordinary open complex disk. A uniquely determined inverse
radius on [0,1] agrees locally with mathlib's inverse function
theorem; near the core both ambient formulas are the identity. -/
noncomputable section
namespace KnotGeometry.SmoothRadialInverse
open Set Filter
open scoped Topology ContDiff
open SmoothMeridianProfile SmoothRadialDisk

theorem profile_preimage (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    ∃ r : ℝ, r∈Icc (0:ℝ) 1 ∧ profile r=s := by
  have h : s∈profile '' Icc (0:ℝ) 1 := by rwa [profile_image]
  exact h

def invProfile (s : ℝ) : ℝ :=
  if h : s∈Icc (0:ℝ) 1 then Classical.choose (profile_preimage s h) else s

theorem invProfile_spec (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    invProfile s∈Icc (0:ℝ) 1 ∧ profile (invProfile s)=s := by
  rw [invProfile,dif_pos hs]
  exact Classical.choose_spec (profile_preimage s hs)

theorem invProfile_profile (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
    invProfile (profile r)=r := by
  have h := invProfile_spec (profile r) (profile_mem r hr)
  exact profile_strictMono.injOn h.1 hr h.2

theorem inverse_core (s : ℝ) (hs : 0≤s) (hs' : s≤1/2) : invProfile s=s := by
  have h := invProfile_profile s ⟨hs,by linarith⟩
  rwa [profile_near_core s hs'] at h

theorem invProfile_smoothAt (s : ℝ) (hs : 0<s) (hs' : s<1) :
    ContDiffAt ℝ ∞ invProfile s := by
  let r := invProfile s
  have h := invProfile_spec s ⟨hs.le,hs'.le⟩
  have hr : r∈Icc (0:ℝ) 1 := h.1
  have he : profile r=s := h.2
  have hp : 0<r := by
    by_contra hn
    have hh : r=0 := le_antisymm (le_of_not_gt hn) hr.1
    rw [hh,profile_zero] at he
    exact hs.ne' he.symm
  have hl : r<1 := by
    by_contra hn
    have hh : r=1 := le_antisymm hr.2 (le_of_not_gt hn)
    rw [hh,profile_one] at he
    exact hs'.ne he.symm
  have hc := profile_smoothAt r (by linarith)
  have hd : HasDerivAt profile (deriv profile r) r :=
    (hc.differentiableAt (by simp)).hasDerivAt
  have hf := hd.hasFDerivAt_equiv (profile_derivative_pos r (by linarith)).ne'
  have hn : (1:WithTop ℕ∞)≤∞ := by simp
  have hleft : ∀ᶠ x in 𝓝 r, invProfile (profile x)=x := by
    filter_upwards [Ioo_mem_nhds hp hl] with x hx
    exact invProfile_profile x ⟨hx.1.le,hx.2.le⟩
  have hEq := (hc.hasStrictFDerivAt' hf hn).localInverse_unique hleft
  have hSmooth := (hc.to_localInverse hf hn).congr_of_eventuallyEq hEq
  change ContDiffAt ℝ ∞ invProfile (profile r) at hSmooth
  rwa [he] at hSmooth

def unradial (z : ℂ) : ℂ := (invProfile ‖z‖/‖z‖) • z

theorem unradial_core (z : ℂ) (h : ‖z‖≤1/2) : unradial z=z := by
  by_cases hz : z=0
  · simp [unradial,hz]
  · rw [unradial,inverse_core _ (norm_nonneg _) h,
      div_self (norm_ne_zero_iff.mpr hz),one_smul]

theorem unradial_smoothAt (z : ℂ) (hz : ‖z‖<1) : ContDiffAt ℝ ∞ unradial z := by
  by_cases h : z=0
  · subst z
    apply (contDiffAt_id : ContDiffAt ℝ ∞ (fun w : ℂ => w) 0).congr_of_eventuallyEq
    have hh : {w : ℂ | ‖w‖<1/2} ∈ 𝓝 (0:ℂ) :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
    filter_upwards [hh] with w hw
    exact unradial_core w hw.le
  · have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ h
    exact (((invProfile_smoothAt ‖z‖ (norm_pos_iff.mpr h) hz).comp z hn).div hn
      (norm_ne_zero_iff.mpr h)).smul contDiffAt_id

theorem unradial_radial (z : ℂ) (hz : ‖z‖≤1) : unradial (radial z)=z := by
  by_cases h : z=0
  · simp [unradial,radial,h]
  · have hr := norm_pos_iff.mpr h
    have hp := profile_positive _ hr hz
    rw [unradial,radial_norm z hz,invProfile_profile ‖z‖ ⟨hr.le,hz⟩,radial,smul_smul]
    have he : ‖z‖/profile ‖z‖*(profile ‖z‖/‖z‖)=1 := by field_simp [hr.ne',hp.ne']
    rw [he,one_smul]

theorem inverse_value (y : Disk) : (diskHomeo.symm y).val=unradial y.val := by
  let x := diskHomeo.symm y
  have he : radial x.val=y.val := congrArg Subtype.val (diskHomeo.apply_symm_apply y)
  change x.val=unradial y.val
  rw [← he,unradial_radial _ (diskNorm x)]

#print axioms profile_preimage
#print axioms invProfile_spec
#print axioms invProfile_profile
#print axioms inverse_core
#print axioms invProfile_smoothAt
#print axioms unradial_core
#print axioms unradial_smoothAt
#print axioms unradial_radial
#print axioms inverse_value
end KnotGeometry.SmoothRadialInverse
