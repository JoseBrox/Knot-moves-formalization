import KnotGeometry.SmoothMeridianProfile
import KnotGeometry.SphereFilling
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The radial correction of the right solid torus, as an actual
self-homeomorphism of its complex disk. Its ambient formula is smooth
at the core because it is exactly the identity there, and away from
the core by the smoothness of the norm and positive radial profile.
The smooth inverse and comparison of the full sphere atlases are
separate obligations. -/
noncomputable section
namespace KnotGeometry.SmoothRadialDisk
open Set Filter
open scoped Topology ContDiff
open SmoothMeridianProfile

theorem profile_mem (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
    profile r∈Icc (0:ℝ) 1 := by
  have h : profile r∈profile '' Icc (0:ℝ) 1 := ⟨r,hr,rfl⟩
  rwa [profile_image] at h

theorem profile_positive (r : ℝ) (hr : 0<r) (hr' : r≤1) :
    0<profile r := by
  have h := profile_strictMono (show (0:ℝ)∈Icc (0:ℝ) 1 by simp)
    (show r∈Icc (0:ℝ) 1 from ⟨hr.le,hr'⟩) hr
  rwa [profile_zero] at h

def radial (z : ℂ) : ℂ := (profile ‖z‖/‖z‖) • z

theorem radial_core (z : ℂ) (h : ‖z‖≤1/2) : radial z=z := by
  by_cases hz : z=0
  · simp [radial,hz]
  · rw [radial,profile_near_core _ h,div_self (norm_ne_zero_iff.mpr hz),one_smul]

theorem radial_norm (z : ℂ) (hz : ‖z‖≤1) :
    ‖radial z‖=profile ‖z‖ := by
  by_cases h : z=0
  · simp [radial,h,profile_zero]
  · have hp := profile_mem ‖z‖ ⟨norm_nonneg _,hz⟩
    rw [radial,norm_smul,Real.norm_of_nonneg (div_nonneg hp.1 (norm_nonneg _))]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)

theorem radial_boundary (u : Circle) : radial u.val=u.val := by
  rw [radial,circleNorm,profile_one,div_self one_ne_zero,one_smul]

theorem radial_smoothAt (z : ℂ) (hz : ‖z‖<2) : ContDiffAt ℝ ∞ radial z := by
  by_cases h : z=0
  · subst z
    apply (contDiffAt_id : ContDiffAt ℝ ∞ (fun w : ℂ => w) 0).congr_of_eventuallyEq
    have hh : {w : ℂ | ‖w‖<1/2} ∈ 𝓝 (0:ℂ) :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
    filter_upwards [hh] with w hw
    exact radial_core w hw.le
  · have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ h
    exact (((profile_smoothAt ‖z‖ hz).comp z hn).div hn
      (norm_ne_zero_iff.mpr h)).smul contDiffAt_id

def diskMap (z : Disk) : Disk :=
  diskOf (radial z.val) (by
    rw [radial_norm _ (diskNorm z)]
    exact (profile_mem ‖z.val‖ ⟨norm_nonneg _,diskNorm z⟩).2)

theorem diskMap_continuous : Continuous diskMap := by
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro z
  exact (radial_smoothAt z.val (lt_of_le_of_lt (diskNorm z) (by norm_num))).continuousAt.comp
    continuous_subtype_val.continuousAt

theorem diskMap_norm (z : Disk) : ‖(diskMap z).val‖=profile ‖z.val‖ :=
  radial_norm _ (diskNorm z)

theorem diskMap_boundary (u : Circle) : diskMap (asDisk u)=asDisk u := by
  apply Subtype.ext
  exact radial_boundary u

theorem diskMap_injective : Function.Injective diskMap := by
  intro z w h
  have hn : ‖z.val‖=‖w.val‖ := profile_strictMono.injOn
    ⟨norm_nonneg _,diskNorm z⟩ ⟨norm_nonneg _,diskNorm w⟩ (by
      rw [← diskMap_norm,← diskMap_norm,h])
  apply Subtype.ext
  by_cases hz : z.val=0
  · have hw : w.val=0 := norm_eq_zero.mp (by rw [← hn,hz,norm_zero])
    exact hz.trans hw.symm
  · have hr := norm_pos_iff.mpr hz
    have hp := profile_positive _ hr (diskNorm z)
    have hc : profile ‖z.val‖/‖z.val‖≠0 := (div_pos hp hr).ne'
    have hh : radial z.val=radial w.val := congrArg Subtype.val h
    change (profile ‖z.val‖/‖z.val‖) • z.val =
      (profile ‖w.val‖/‖w.val‖) • w.val at hh
    rw [← hn] at hh
    have hh' := congrArg (fun x : ℂ => (profile ‖z.val‖/‖z.val‖)⁻¹ • x) hh
    simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using hh'

theorem diskMap_surjective : Function.Surjective diskMap := by
  intro y
  by_cases hy : y.val=0
  · refine ⟨diskOf 0 (by simp),?_⟩
    apply Subtype.ext
    change radial 0=y.val
    simp [radial,hy]
  · have hypos := norm_pos_iff.mpr hy
    have hmem : ‖y.val‖∈profile '' Icc (0:ℝ) 1 := by
      rw [profile_image]
      exact ⟨norm_nonneg _,diskNorm y⟩
    obtain ⟨r,hr,he⟩ := hmem
    have hrpos : 0<r := by
      by_contra hn
      have hh : r=0 := le_antisymm (le_of_not_gt hn) hr.1
      rw [hh,profile_zero] at he
      exact hypos.ne' he.symm
    let z : ℂ := (r/‖y.val‖) • y.val
    have hz : ‖z‖=r := by
      rw [show z=(r/‖y.val‖) • y.val from rfl,norm_smul,
        Real.norm_of_nonneg (div_nonneg hr.1 (norm_nonneg _))]
      exact div_mul_cancel₀ _ hypos.ne'
    refine ⟨diskOf z (by rw [hz]; exact hr.2),?_⟩
    apply Subtype.ext
    change radial z=y.val
    rw [radial,hz,he]
    change (‖y.val‖/r) • ((r/‖y.val‖) • y.val)=y.val
    rw [smul_smul]
    have hc : ‖y.val‖/r*(r/‖y.val‖)=1 := by field_simp [hrpos.ne',hypos.ne']
    rw [hc,one_smul]

def diskHomeo : Disk ≃ₜ Disk :=
  (Equiv.ofBijective diskMap ⟨diskMap_injective,diskMap_surjective⟩).toHomeomorphOfContinuousClosed
    diskMap_continuous diskMap_continuous.isClosedMap

theorem diskHomeo_boundary (u : Circle) : diskHomeo (asDisk u)=asDisk u :=
  diskMap_boundary u

theorem diskHomeo_inner (z : Disk) :
    ‖(diskHomeo z).val‖<1 ↔ ‖z.val‖<1 := by
  change ‖(diskMap z).val‖<1 ↔ ‖z.val‖<1
  rw [diskMap_norm]
  constructor
  · intro h
    by_contra hn
    have he := le_antisymm (diskNorm z) (le_of_not_gt hn)
    rw [he,profile_one] at h
    exact (lt_irrefl _ h)
  · intro hz
    have h := profile_strictMono (show ‖z.val‖∈Icc (0:ℝ) 1 from ⟨norm_nonneg _,diskNorm z⟩)
      (show (1:ℝ)∈Icc (0:ℝ) 1 by simp) hz
    rwa [profile_one] at h

#print axioms profile_mem
#print axioms profile_positive
#print axioms radial_core
#print axioms radial_norm
#print axioms radial_boundary
#print axioms radial_smoothAt
#print axioms diskMap_continuous
#print axioms diskMap_injective
#print axioms diskMap_surjective
#print axioms diskHomeo
#print axioms diskHomeo_boundary
#print axioms diskHomeo_inner
end KnotGeometry.SmoothRadialDisk
