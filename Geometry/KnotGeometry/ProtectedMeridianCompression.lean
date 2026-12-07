import KnotGeometry.MeridianCompressionAmbient

/-! Compose two radial compressions of different radii, with the
second one inverted. This retains a full neighborhood of the axis,
not just the axis itself. -/
noncomputable section
namespace KnotGeometry.ProtectedMeridianCompression
open Set FramedTubes FramingCoordinates StereographicExterior PolygonCycle
open MeridianDiskCompression MeridianCompressionCylinder MeridianCompressionAmbient
open scoped Topology
set_option maxHeartbeats 1000000

variable (a b c : ℝ) (ha : 0<a) (ha' : a≤1) (hb : 0<b) (hb' : b<1)
    (hc : 0<c) (hc' : c<b)

/-- The two maps agree at every height on the entire smaller disk. -/
def motion : K ≃ₜ K :=
  (cylHomeo a b ha ha' hb hb').trans (cylHomeo a c ha ha' hc (hc'.trans hb')).symm

theorem motion_inner (p : K) (hp : ‖p.1.val‖≤c) :
    motion a b c ha ha' hb hb' hc hc' p=p := by
  change (cylHomeo a c ha ha' hc (hc'.trans hb')).symm
    (cylHomeo a b ha ha' hb hb' p)=p
  apply (cylHomeo a c ha ha' hc (hc'.trans hb')).injective
  rw [Homeomorph.apply_symm_apply]
  apply Prod.ext
  · apply Subtype.ext
    change (diskMap (amount a p.2) b (amount_bounds a ha ha' p.2).1 (amount_bounds a ha ha' p.2).2 hb hb' p.1).val=
      (diskMap (amount a p.2) c (amount_bounds a ha ha' p.2).1 (amount_bounds a ha ha' p.2).2 hc (hc'.trans hb') p.1).val
    rw [diskMap_small _ _ _ _ _ _ _ (hp.trans hc'.le),diskMap_small _ _ _ _ _ _ _ hp]
  · rfl

theorem motion_boundary (p : K) (hp : p∉MeridianCompressionCylinder.inside) :
    motion a b c ha ha' hb hb' hc hc' p=p := by
  change (cylHomeo a c ha ha' hc (hc'.trans hb')).symm
    (cylHomeo a b ha ha' hb hb' p)=p
  apply (cylHomeo a c ha ha' hc (hc'.trans hb')).injective
  rw [Homeomorph.apply_symm_apply,cyl_boundary _ _ _ _ _ _ _ hp,cyl_boundary _ _ _ _ _ _ _ hp]

theorem motion_height (p : K) : (motion a b c ha ha' hb hb' hc hc' p).2=p.2 := by
  let q := motion a b c ha ha' hb hb' hc hc' p
  have h : cylHomeo a c ha ha' hc (hc'.trans hb') q=cylHomeo a b ha ha' hb hb' p := by
    change cylHomeo a c ha ha' hc (hc'.trans hb')
      ((cylHomeo a c ha ha' hc (hc'.trans hb')).symm (cylHomeo a b ha ha' hb hb' p))=_
    rw [Homeomorph.apply_symm_apply]
  have hh := congrArg Prod.snd h
  change q.2=p.2 at hh
  exact hh

/- Inverting the second compression increases the radius by at most
its small cutoff radius. -/
include ha ha' hb' hc hc' in
theorem radial_lower (r : ℝ) : r-c≤radial a c r := by
  by_cases h : r≤c
  · rw [radial,min_eq_left h,max_eq_left (sub_nonpos.mpr h),mul_zero,add_zero]
    by_cases hr : 0≤r
    · linarith [mul_nonneg ha.le hr]
    · have hp := mul_le_mul_of_nonpos_right ha' (le_of_not_ge hr)
      linarith
  · have hcr := lt_of_not_ge h
    rw [radial,min_eq_right hcr.le,max_eq_right (sub_nonneg.mpr hcr.le)]
    have hden : 0<1-c := by linarith
    have hcoef : 1≤(1-a*c)/(1-c) := by
      apply (le_div_iff₀ hden).2
      nlinarith [mul_le_mul_of_nonneg_right ha' hc.le]
    have hh := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hcr.le)
    linarith [mul_nonneg ha.le hc.le]

theorem motion_middle_bound (z : Disk) (hz : ‖z.val‖≤b) :
    ‖(motion a b c ha ha' hb hb' hc hc' (z,mid)).1.val‖≤a*b+c := by
  let q := motion a b c ha ha' hb hb' hc hc' (z,mid)
  have h : cylHomeo a c ha ha' hc (hc'.trans hb') q=cylHomeo a b ha ha' hb hb' (z,mid) := by
    change cylHomeo a c ha ha' hc (hc'.trans hb')
      ((cylHomeo a c ha ha' hc (hc'.trans hb')).symm (cylHomeo a b ha ha' hb hb' (z,mid)))=_
    rw [Homeomorph.apply_symm_apply]
  have ht : q.2=mid := motion_height a b c ha ha' hb hb' hc hc' _
  have hv := congrArg (fun p : K => ‖p.1.val‖) h
  change ‖(cylHomeo a c ha ha' hc (hc'.trans hb') q).1.val‖=‖(cylHomeo a b ha ha' hb hb' (z,mid)).1.val‖ at hv
  rw [cyl_middle _ _ _ _ _ _ _ hz,norm_smul,Real.norm_of_nonneg ha.le] at hv
  change ‖(diskMap (amount a q.2) c (amount_bounds a ha ha' q.2).1 (amount_bounds a ha ha' q.2).2 hc (hc'.trans hb') q.1).val‖=_ at hv
  rw [diskMap_norm,ht,show amount a mid=a by norm_num [amount,weight,mid]] at hv
  change ‖q.1.val‖≤a*b+c
  have hl := radial_lower a b c ha ha' hb' hc hc' ‖q.1.val‖
  have hu := mul_le_mul_of_nonneg_left hz ha.le
  linarith

#print axioms motion
#print axioms motion_inner
#print axioms motion_boundary
#print axioms motion_height
#print axioms radial_lower
#print axioms motion_middle_bound
end KnotGeometry.ProtectedMeridianCompression
