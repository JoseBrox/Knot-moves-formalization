import KnotGeometry.DiskPointTransport
import KnotGeometry.RelativeChartMotion
import KnotGeometry.FramingCoordinates

/-! A disk section in a parametrized solid torus can be moved to its
central core relative to the entire boundary. The section can wind
arbitrarily in the normal disk. On each outward radial ray the
motion is exactly affine. This is a relative ambient motion, not an
assertion that arbitrary tubes with the same core have equal framings. -/
noncomputable section
namespace KnotGeometry.FibreSectionTransport
open Set Metric DiskPointTransport FramingCoordinates
open scoped Topology
set_option maxHeartbeats 1500000

variable {B : Type*} [TopologicalSpace B] [CompactSpace B] [T2Space B]
variable (a : B → ℂ) (ha : Continuous a) (hsmall : ∀ b, ‖a b‖ < 1)

def fibre (b : B) : ℂ ≃ₜ ℂ := pointMove 0 1 (by norm_num) (a b) (hsmall b)

theorem fibre_supported (b : B) : Supported unitOpen (fibre a hsmall b) := by
  intro z hz
  apply pointMove_off
  change ¬dist z 0 < 1 at hz
  rw [dist_zero_right,not_lt] at hz
  simpa only [sub_zero] using hz

def disk (b : B) : Disk ≃ₜ Disk := restrictDisk (fibre a hsmall b) (fibre_supported a hsmall b)

theorem disk_value (b : B) (z : Disk) :
    (disk a hsmall b z).val = z.val + (1-‖z.val‖) • a b := by
  change z.val + bump 0 1 z.val • a b = _
  unfold bump
  rw [sub_zero,div_one,max_eq_right (sub_nonneg.mpr (diskNorm z))]

def map (x : Disk × B) : Disk × B := (disk a hsmall x.2 x.1,x.2)

include ha in
theorem map_continuous : Continuous (map a hsmall) := by
  apply Continuous.prodMk _ continuous_snd
  apply Continuous.subtype_mk _ _
  change Continuous (fun x : Disk × B => (disk a hsmall x.2 x.1).val)
  simp only [disk_value]
  exact (continuous_subtype_val.comp continuous_fst).add
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst).norm).smul (ha.comp continuous_snd))

theorem map_bijective : Function.Bijective (map a hsmall) := by
  constructor
  · rintro ⟨z,b⟩ ⟨w,c⟩ h
    have hb : b=c := congrArg Prod.snd h
    subst c
    exact Prod.ext ((disk a hsmall b).injective (congrArg Prod.fst h)) rfl
  · rintro ⟨z,b⟩
    exact ⟨((disk a hsmall b).symm z,b),Prod.ext ((disk a hsmall b).apply_symm_apply z) rfl⟩

def homeo : Disk × B ≃ₜ Disk × B :=
  (Equiv.ofBijective (map a hsmall) (map_bijective a hsmall)).toHomeomorphOfContinuousClosed
    (map_continuous a ha hsmall) (map_continuous a ha hsmall).isClosedMap

theorem homeo_value (z : Disk) (b : B) :
    ((homeo a ha hsmall (z,b)).1).val = z.val+(1-‖z.val‖) • a b := disk_value a hsmall b z

theorem homeo_base (z : Disk) (b : B) : (homeo a ha hsmall (z,b)).2=b := rfl

theorem homeo_center (b : B) :
    homeo a ha hsmall (zeroDisk,b)=(diskOf (a b) (hsmall b).le,b) := by
  apply Prod.ext
  · apply Subtype.ext
    rw [homeo_value]
    simp [zeroDisk,diskOf]
  · rfl

theorem homeo_boundary (z : Disk) (b : B) (hz : ‖z.val‖=1) :
    homeo a ha hsmall (z,b)=(z,b) := by
  apply Prod.ext
  · apply Subtype.ext
    rw [homeo_value,hz,sub_self,zero_smul,add_zero]
  · rfl

/-- The affine outward ray formula, valid even when the section's
phase depends nontrivially on the base point. -/
theorem homeo_ray (b : B) (u : Circle) (r s : ℝ) (hr : 0≤r) (hrs : r<1)
    (hs : 0≤s) (hs' : s≤1) (he : a b=r • u.val) :
    homeo a ha hsmall (diskOf (s • u.val) (by rw [norm_smul,Real.norm_of_nonneg hs,circleNorm,mul_one]; exact hs'),b) =
      (diskOf ((r+(1-r)*s) • u.val) (by rw [norm_smul,circleNorm,mul_one,Real.norm_of_nonneg (add_nonneg hr (mul_nonneg (sub_nonneg.mpr hrs.le) hs))]; nlinarith),b) := by
  apply Prod.ext
  · apply Subtype.ext
    rw [homeo_value]
    change s • u.val+(1-‖s • u.val‖) • a b=(r+(1-r)*s) • u.val
    rw [norm_smul,Real.norm_of_nonneg hs,circleNorm,mul_one,he,smul_smul,← add_smul]
    congr 1
    ring
  · rfl

section Ambient
variable {X : Type*} [TopologicalSpace X] [T2Space X]
variable (L : FramedTubes X Unit)

def chart : RelativeChartMotion.Chart (X := X) (K := Torus) :=
  ⟨L.tube (),L.continuous_tube (),L.injective_tube (),tubeInterior,L.interior_open ()⟩

variable (v : Circle → ℂ) (hv : Continuous v) (hv' : ∀ w, ‖v w‖<1)

theorem fixed (p : Torus) (hp : p∉(chart L).inside) : homeo v hv hv' p=p := by
  obtain ⟨z,w⟩ := p
  apply homeo_boundary
  exact le_antisymm (diskNorm z) (le_of_not_gt hp)

def ambient : X ≃ₜ X := RelativeChartMotion.ambient (chart L) (homeo v hv hv') (fixed L v hv hv')

theorem ambient_center (w : Circle) :
    ambient L v hv hv' (L.tube () (zeroDisk,w))=L.tube () (diskOf (v w) (hv' w).le,w) := by
  change RelativeChartMotion.ambient (chart L) (homeo v hv hv') (fixed L v hv hv')
    ((chart L).map (zeroDisk,w)) = (chart L).map (diskOf (v w) (hv' w).le,w)
  rw [RelativeChartMotion.ambient_on,homeo_center]

theorem ambient_section (w : Circle) :
    (ambient L v hv hv').symm (L.tube () (diskOf (v w) (hv' w).le,w))=L.tube () (zeroDisk,w) := by
  rw [← ambient_center L v hv hv' w,Homeomorph.symm_apply_apply]

theorem ambient_fixed (x : X) (hx : x∉L.tube () '' tubeInterior) :
    ambient L v hv hv' x=x := RelativeChartMotion.ambient_fixed _ _ _ x hx

theorem inverse_fixed (x : X) (hx : x∉L.tube () '' tubeInterior) :
    (ambient L v hv hv').symm x=x := by
  apply (ambient L v hv hv').injective
  rw [Homeomorph.apply_symm_apply,ambient_fixed L v hv hv' x hx]

end Ambient
#print axioms map_bijective
#print axioms homeo
#print axioms homeo_center
#print axioms homeo_ray
#print axioms ambient_section
#print axioms inverse_fixed
end KnotGeometry.FibreSectionTransport
