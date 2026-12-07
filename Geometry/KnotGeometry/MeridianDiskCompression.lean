import KnotGeometry.RelativeChartMotion
import KnotGeometry.DiskPointTransport
import KnotGeometry.PolygonSphereCharacter
import Mathlib.Topology.MetricSpace.Thickening

/-! A radial homeomorphism of the closed unit disk, fixed on the
boundary and scaling a smaller concentric disk. -/
noncomputable section
namespace KnotGeometry.MeridianDiskCompression
open Set FramedTubes FramingCoordinates StereographicExterior
open scoped Topology
set_option maxHeartbeats 3000000

/-- The factor on a ray: multiplication by `a` inside radius `b`,
and linear interpolation of the resulting radius to 1 outside. -/
def factor (a b r : ℝ) : ℝ :=
  (a*b + (1-a*b)/(1-b)*max 0 (r-b))/max b r

def radial (a b r : ℝ) : ℝ := a*min r b + (1-a*b)/(1-b)*max 0 (r-b)

theorem factor_small (a b r : ℝ) (hb : 0<b) (hr : r≤b) : factor a b r=a := by
  unfold factor
  rw [max_eq_left (sub_nonpos.mpr hr),max_eq_left hr]
  field_simp

theorem factor_radius (a b r : ℝ) (hb : 0<b) : factor a b r*r=radial a b r := by
  by_cases h : r≤b
  · rw [factor_small _ _ _ hb h]
    simp [radial,min_eq_left h,max_eq_left (sub_nonpos.mpr h)]
  · have hr := lt_of_not_ge h
    unfold factor radial
    rw [max_eq_right hr.le,min_eq_right hr.le]
    exact div_mul_cancel₀ _ (ne_of_gt (hb.trans hr))

theorem factor_pos (a b r : ℝ) (ha : 0<a) (ha' : a≤1) (hb : 0<b) (hb' : b<1) : 0<factor a b r := by
  have h : 0<1-a*b := by nlinarith [mul_le_mul_of_nonneg_right ha' hb.le]
  exact div_pos (add_pos_of_pos_of_nonneg (mul_pos ha hb)
    (mul_nonneg (div_nonneg h.le (sub_nonneg.mpr hb'.le)) (le_max_left _ _)))
    (hb.trans_le (le_max_left _ _))

theorem radial_strict (a b : ℝ) (ha : 0<a) (ha' : a≤1) (hb : 0<b) (hb' : b<1) :
    StrictMono (radial a b) := by
  have hc : 0<(1-a*b)/(1-b) := div_pos (by nlinarith [mul_le_mul_of_nonneg_right ha' hb.le]) (by linarith)
  intro x y hxy
  unfold radial
  by_cases hy : y≤b
  · rw [min_eq_left (hxy.le.trans hy),min_eq_left hy,max_eq_left (by linarith : x-b≤0),max_eq_left (by linarith : y-b≤0)]
    nlinarith
  · by_cases hx : b≤x
    · rw [min_eq_right hx,min_eq_right (hx.trans hxy.le),max_eq_right (by linarith : 0≤x-b),max_eq_right (by linarith : 0≤y-b)]
      exact add_lt_add_left (mul_lt_mul_of_pos_left (by linarith) hc) _
    · rw [min_eq_left (le_of_not_ge hx),min_eq_right (le_of_not_ge hy),max_eq_left (by linarith : x-b≤0),max_eq_right (by linarith : 0≤y-b)]
      have hp := mul_pos hc (show 0<y-b by linarith)
      have hq := mul_lt_mul_of_pos_left (lt_of_not_ge hx) ha
      linarith

theorem radial_zero (a b : ℝ) (hb : 0<b) : radial a b 0=0 := by simp [radial,min_eq_left hb.le,max_eq_left (by linarith : 0-b≤0),hb.le]

theorem radial_one (a b : ℝ) (hb : b<1) : radial a b 1=1 := by
  unfold radial
  rw [min_eq_right hb.le,max_eq_right (by linarith : 0≤1-b)]
  field_simp [show 1-b ≠ 0 by linarith]
  <;> ring

def diskMap (a b : ℝ) (ha : 0<a) (ha' : a≤1) (hb : 0<b) (hb' : b<1) (z : Disk) : Disk :=
  diskOf (factor a b ‖z.val‖ • z.val) (by
    rw [norm_smul,Real.norm_of_nonneg (factor_pos a b _ ha ha' hb hb').le,factor_radius _ _ _ hb]
    exact (radial_strict a b ha ha' hb hb').monotone (diskNorm z) |>.trans_eq (radial_one a b hb'))

theorem diskMap_norm (a b : ℝ) (ha : 0<a) (ha' : a≤1) (hb : 0<b) (hb' : b<1) (z : Disk) :
    ‖(diskMap a b ha ha' hb hb' z).val‖=radial a b ‖z.val‖ := by
  change ‖factor a b ‖z.val‖ • z.val‖=_
  rw [norm_smul,Real.norm_of_nonneg (factor_pos a b _ ha ha' hb hb').le,factor_radius _ _ _ hb]

theorem diskMap_injective (a b : ℝ) (ha : 0<a) (ha' : a≤1) (hb : 0<b) (hb' : b<1) :
    Function.Injective (diskMap a b ha ha' hb hb') := by
  intro x y h
  have hn := congrArg (fun z : Disk => ‖z.val‖) h
  change ‖(diskMap a b ha ha' hb hb' x).val‖=‖(diskMap a b ha ha' hb hb' y).val‖ at hn
  rw [diskMap_norm,diskMap_norm] at hn
  have he := (radial_strict a b ha ha' hb hb').injective hn
  have hv := congrArg Subtype.val h
  change factor a b ‖x.val‖ • x.val=factor a b ‖y.val‖ • y.val at hv
  rw [he] at hv
  exact Subtype.ext (smul_right_injective ℂ (ne_of_gt (factor_pos a b _ ha ha' hb hb')) hv)

theorem diskMap_surjective (a b : ℝ) (ha : 0<a) (ha' : a≤1) (hb : 0<b) (hb' : b<1) :
    Function.Surjective (diskMap a b ha ha' hb hb') := by
  intro y
  have hc : Continuous (radial a b) := by unfold radial; fun_prop
  have hm : ‖y.val‖∈Icc (radial a b 0) (radial a b 1) := by rw [radial_zero _ _ hb,radial_one _ _ hb']; exact ⟨norm_nonneg _,diskNorm y⟩
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) hc.continuousOn hm
  let c := factor a b r
  have hp : 0<c := factor_pos a b r ha ha' hb hb'
  have hcr : c*r=‖y.val‖ := (factor_radius _ _ _ hb).trans he
  let x : Disk := diskOf (c⁻¹ • y.val) (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),← hcr,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
    exact hr.2)
  have hx : ‖x.val‖=r := by
    change ‖c⁻¹ • y.val‖=_
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),← hcr,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
  refine ⟨x,Subtype.ext ?_⟩
  change factor a b ‖x.val‖ • (c⁻¹ • y.val)=y.val
  rw [hx,← smul_assoc]
  change (c*c⁻¹) • y.val=y.val
  rw [mul_inv_cancel₀ hp.ne',one_smul]

theorem diskMap_continuous (a b : ℝ) (ha : 0<a) (ha' : a≤1) (hb : 0<b) (hb' : b<1) :
    Continuous (diskMap a b ha ha' hb hb') := by
  apply Continuous.subtype_mk
  change Continuous (fun z : Disk => factor a b ‖z.val‖ • z.val)
  unfold factor
  exact ((by fun_prop : Continuous (fun z : Disk => a*b+(1-a*b)/(1-b)*max 0 (‖z.val‖-b))).div
    (by fun_prop) (fun z => ne_of_gt (hb.trans_le (le_max_left _ _)))).smul continuous_subtype_val

def diskHomeo (a b : ℝ) (ha : 0<a) (ha' : a≤1) (hb : 0<b) (hb' : b<1) : Disk ≃ₜ Disk :=
  (Equiv.ofBijective _ ⟨diskMap_injective a b ha ha' hb hb',diskMap_surjective a b ha ha' hb hb'⟩).toHomeomorphOfContinuousClosed
    (diskMap_continuous a b ha ha' hb hb') (diskMap_continuous a b ha ha' hb hb').isClosedMap

theorem diskMap_small (a b : ℝ) (ha : 0<a) (ha' : a≤1) (hb : 0<b) (hb' : b<1) (z : Disk) (hz : ‖z.val‖≤b) :
    (diskMap a b ha ha' hb hb' z).val=a • z.val := by
  change factor a b ‖z.val‖ • z.val=_
  rw [factor_small _ _ _ hb hz]

theorem diskMap_boundary (a b : ℝ) (ha : 0<a) (ha' : a≤1) (hb : 0<b) (hb' : b<1) (z : Disk) (hz : ‖z.val‖=1) :
    diskMap a b ha ha' hb hb' z=z := by
  apply Subtype.ext
  change factor a b ‖z.val‖ • z.val=z.val
  have he := factor_radius a b 1 hb
  rw [radial_one _ _ hb',mul_one] at he
  rw [hz,he,one_smul]

theorem diskMap_one (b : ℝ) (hb : 0<b) (hb' : b<1) (z : Disk) :
    diskMap 1 b (by norm_num) (by norm_num) hb hb' z=z := by
  apply Subtype.ext
  change factor 1 b ‖z.val‖ • z.val=z.val
  by_cases h : ‖z.val‖≤b
  · rw [factor_small _ _ _ hb h,one_smul]
  · have hr : b<‖z.val‖ := lt_of_not_ge h
    have he : factor 1 b ‖z.val‖=1 := by
      unfold factor
      rw [one_mul,div_self (by linarith : 1-b≠0),one_mul,max_eq_right (by linarith : 0≤‖z.val‖-b),max_eq_right hr.le]
      field_simp [show ‖z.val‖ ≠ 0 by linarith]
      <;> ring
    rw [he,one_smul]

#print axioms factor_radius
#print axioms radial_strict
#print axioms diskMap_injective
#print axioms diskMap_surjective
#print axioms diskHomeo
#print axioms diskMap_small
#print axioms diskMap_boundary
#print axioms diskMap_one
end KnotGeometry.MeridianDiskCompression
