import KnotGeometry.FibreSectionTransport
import KnotGeometry.BlueRadialCollarChart

/-! Recenter the actual preferred upper parallel of the band sum.
Use the enlarged actual A tube, including its globally normalized
longitude. The red and lower source tubes remain fixed. On the
marked radial rays, this gives exact affine coordinate transport.
The two legs outside the chart still have to be compared with the
independent polygonal splice. -/
noncomputable section
namespace KnotGeometry.BlueUpperParallelTransport
open Set FramedTubes FramingCoordinates CoreTubeFilling
open BlueEnlargedUpper BlueActualDetour BlueFilledCollar
open FibreSectionTransport
open scoped Topology
set_option maxHeartbeats 1500000

abbrev scale := BlueRadialCollarChart.scale

def centre : Circle → ℂ := fun _ => scale • (-1 : Circle).val

theorem centre_continuous : Continuous centre := continuous_const

theorem centre_small (w : Circle) : ‖centre w‖<1 := by
  unfold centre
  rw [norm_smul,Real.norm_of_nonneg BlueRadialCollarChart.scale_pos.le,circleNorm,mul_one]
  exact BlueRadialCollarChart.scale_lt

variable (E : Enlarged)

def move : Sphere3 ≃ₜ Sphere3 :=
  (ambient (bigUpper E) centre centre_continuous centre_small).symm

theorem parallel_to_core (w : Circle) :
    move E ((bigUpper E).tube () (radialDisk scale BlueRadialCollarChart.scale_pos.le
      BlueRadialCollarChart.scale_lt.le,w))=(upper E.D).tube () (zeroDisk,w) := by
  have h := ambient_section (bigUpper E) centre centre_continuous centre_small w
  change move E ((bigUpper E).tube () (radialDisk scale BlueRadialCollarChart.scale_pos.le BlueRadialCollarChart.scale_lt.le,w))=(bigUpper E).tube () (zeroDisk,w) at h
  rw [h]
  symm
  have he := small_big E 0 (zeroDisk,w)
  change (upper E.D).tube () (zeroDisk,w)=(bigUpper E).tube () (halfMap (zeroDisk,w)) at he
  have hh : halfMap (zeroDisk,w)=(zeroDisk,w) := by
    apply Prod.ext
    · apply Subtype.ext
      simp [halfMap,coreMap,scaledDisk,zeroDisk,diskOf]
    · rfl
  rwa [hh] at he

theorem fixed_other (i : Fin 3) (hi : i≠0) (t : Torus) :
    move E ((actual E.D).tube (.inr i) t)=(actual E.D).tube (.inr i) t := by
  apply inverse_fixed
  rintro ⟨p,hp,he⟩
  exact big_avoids_other E i hi p t he

theorem fixed_exterior (x : Sphere3) (hx : x∉(bigUpper E).tube () '' tubeInterior) :
    move E x=x := inverse_fixed _ _ _ _ _ hx

/-- The portion of a marked leg in the enlarged tube is mapped by
an exact affine reparametrization, not a phase interpolation. -/
theorem radial_leg (w : Circle) (s : ℝ) (hs : 0≤s) (hs' : s≤1) :
    move E ((bigUpper E).tube ()
      (radialDisk (scale+(1-scale)*s) (by dsimp [scale,BlueRadialCollarChart.scale]; linarith)
        (by dsimp [scale,BlueRadialCollarChart.scale]; linarith),w))=
      (bigUpper E).tube () (radialDisk s hs hs',w) := by
  let H := ambient (bigUpper E) centre centre_continuous centre_small
  have h := homeo_ray centre centre_continuous centre_small w (-1:Circle) scale s
    BlueRadialCollarChart.scale_pos.le BlueRadialCollarChart.scale_lt hs hs' rfl
  have h' : H ((bigUpper E).tube () (radialDisk s hs hs',w)) =
      (bigUpper E).tube () (radialDisk (scale+(1-scale)*s) (by dsimp [scale,BlueRadialCollarChart.scale]; linarith)
        (by dsimp [scale,BlueRadialCollarChart.scale]; linarith),w) := by
    change RelativeChartMotion.ambient (chart (bigUpper E)) (homeo centre centre_continuous centre_small)
      (fixed (bigUpper E) centre centre_continuous centre_small)
      ((chart (bigUpper E)).map (radialDisk s hs hs',w)) = _
    rw [RelativeChartMotion.ambient_on]
    exact congrArg ((bigUpper E).tube ()) h
  change H.symm _ = _
  rw [← h',Homeomorph.symm_apply_apply]

#print axioms move
#print axioms parallel_to_core
#print axioms fixed_other
#print axioms radial_leg
end KnotGeometry.BlueUpperParallelTransport
