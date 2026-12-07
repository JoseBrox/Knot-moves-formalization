import KnotGeometry.PolarCompression

/-! The two-scale radial compression is strictly increasing on every
positive radial fibre of its unclipped physical cylinder. This is the
monotonicity needed to extend the exchanged normal disk. -/
noncomputable section
namespace KnotGeometry.PolarProfileOrder
open Set FramedTubes FramingCoordinates PolygonCycle
open MeridianDiskCompression MeridianCompressionCylinder MeridianCompressionAmbient
open ProtectedMeridianCompression ProtectedCompressionAmbient PolarCompression
set_option maxHeartbeats 1500000

variable (a c : ℝ) (ha : 0<a) (ha' : a≤1) (hc : 0<c)
variable (e : ℝ) (he : 0<e) (hc' : c<baseRadius e)

/-- The output radial coordinate is strictly increasing even across
the compression's piecewise affine breakpoints. -/
theorem profile_strict (h : ℝ) (hl : -e≤h) (hu : h≤e) :
    StrictMonoOn (fun r : ℝ => profile a c ha ha' hc e he hc' r h) (Icc 0 (1+e)) := by
  intro x hx y hy hxy
  let b := baseRadius e
  let X := sample e x h
  let Y := sample e y h
  let M := motion a b c ha ha' (base_pos e he) (base_lt e he) hc hc'
  have hpos : 0<1+e := by linarith
  obtain ⟨hxv,hxt⟩ := sample_value e he x h hx.1 hx.2 hl hu
  obtain ⟨hyv,hyt⟩ := sample_value e he y h hy.1 hy.2 hl hu
  have ht : X.2=Y.2 := Subtype.ext (hxt.trans hyt.symm)
  have hxnorm : ‖X.1.val‖=x/(1+e) := by change ‖(sample e x h).1.val‖=_; rw [hxv,Complex.norm_real,Real.norm_of_nonneg (div_nonneg hx.1 hpos.le)]
  have hynorm : ‖Y.1.val‖=y/(1+e) := by change ‖(sample e y h).1.val‖=_; rw [hyv,Complex.norm_real,Real.norm_of_nonneg (div_nonneg hy.1 hpos.le)]
  have hnorm : ‖X.1.val‖<‖Y.1.val‖ := by rw [hxnorm,hynorm]; exact (div_lt_div_iff_of_pos_right hpos).mpr hxy
  let A := amount a X.2
  have hA := amount_bounds a ha ha' X.2
  have hx_eq : radial A c ‖(M X).1.val‖=radial A b ‖X.1.val‖ := by
    have h : cylHomeo a c ha ha' hc (hc'.trans (base_lt e he)) (M X)=cylHomeo a b ha ha' (base_pos e he) (base_lt e he) X := by
      change cylHomeo a c ha ha' hc (hc'.trans (base_lt e he)) ((cylHomeo a c ha ha' hc (hc'.trans (base_lt e he))).symm (cylHomeo a b ha ha' (base_pos e he) (base_lt e he) X))=_
      rw [Homeomorph.apply_symm_apply]
    have heq := congrArg (fun p : K => ‖p.1.val‖) h
    change ‖(diskMap (amount a (M X).2) c (amount_bounds a ha ha' (M X).2).1 (amount_bounds a ha ha' (M X).2).2 hc (hc'.trans (base_lt e he)) (M X).1).val‖=‖(diskMap (amount a X.2) b (amount_bounds a ha ha' X.2).1 (amount_bounds a ha ha' X.2).2 (base_pos e he) (base_lt e he) X.1).val‖ at heq
    rw [diskMap_norm,diskMap_norm,motion_height] at heq
    exact heq
  have hy_eq : radial A c ‖(M Y).1.val‖=radial A b ‖Y.1.val‖ := by
    have h : cylHomeo a c ha ha' hc (hc'.trans (base_lt e he)) (M Y)=cylHomeo a b ha ha' (base_pos e he) (base_lt e he) Y := by
      change cylHomeo a c ha ha' hc (hc'.trans (base_lt e he)) ((cylHomeo a c ha ha' hc (hc'.trans (base_lt e he))).symm (cylHomeo a b ha ha' (base_pos e he) (base_lt e he) Y))=_
      rw [Homeomorph.apply_symm_apply]
    have heq := congrArg (fun p : K => ‖p.1.val‖) h
    change ‖(diskMap (amount a (M Y).2) c (amount_bounds a ha ha' (M Y).2).1 (amount_bounds a ha ha' (M Y).2).2 hc (hc'.trans (base_lt e he)) (M Y).1).val‖=‖(diskMap (amount a Y.2) b (amount_bounds a ha ha' Y.2).1 (amount_bounds a ha ha' Y.2).2 (base_pos e he) (base_lt e he) Y.1).val‖ at heq
    rw [diskMap_norm,diskMap_norm,motion_height,← ht] at heq
    exact heq
  have hc'' := hc'.trans (base_lt e he)
  have hq : ‖(M X).1.val‖<‖(M Y).1.val‖ := by
    apply (radial_strict A c hA.1 hA.2 hc hc'').lt_iff_lt.mp
    rw [hx_eq,hy_eq]
    exact radial_strict A b hA.1 hA.2 (base_pos e he) (base_lt e he) hnorm
  exact mul_lt_mul_of_pos_left hq hpos

#print axioms profile_strict
end KnotGeometry.PolarProfileOrder
