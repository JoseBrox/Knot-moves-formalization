import KnotGeometry.BlueDiskNeighborhood
import KnotGeometry.BlueProtectedCompression

/-! Exact peripheral data of both original tubes. The blue normalization
is literally the identity, not merely an unframed core equality. The
marked upper edge has the original normal coordinates on its entire
longitude interval. -/
noncomputable section
namespace KnotGeometry.BluePeripheralSource
open Set FramedTubes FramingCoordinates StereographicExterior PolygonCycle
open BlueActualDetour BlueRadialAdmissible BlueSlideExterior BlueDiskNeighborhood
open BlueRoundCoordinates BluePreferredSystem SphericalRedTube IntrinsicFraming
open scoped Topology
set_option maxHeartbeats 1500000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

variable (D : Data)

theorem reference_blue : single (reference D) (.inl ())=productTube D.R := by
  apply tubes_eq_of_map
  rfl

theorem blue_correction_zero : D.n (.inl ())=0 := by
  have hk : HasCoefficient (single (reference D) (.inl ())) 0 := by
    rw [reference_blue]
    exact BlueZeroFilling.zero_preferred D.R
  have h := normalized_coefficient (reference D) D.n (.inl ()) 0 hk
  rw [zero_add] at h
  exact coefficient_unique _ (restoredHomeo _) _ _ h (D.coefficient (.inl ()))

theorem adjust_zero (t : Torus) : adjust 0 t=t := by
  change rotation 0 (RelativePreferredFraming.phase (RelativePreferredFraming.correction 0 1 2) _ t)=t
  rw [rotation_zero]
  apply Prod.ext
  · apply Subtype.ext
    change (GlobalFraming.unitExp (RelativePreferredFraming.correction 0 1 2 t.2)).val*t.1.val=t.1.val
    simp [RelativePreferredFraming.correction,GlobalFraming.unitExp]
  · rfl

theorem actual_blue (t : Torus) : (actual D).tube (.inl ()) t=tubeMap D.R t := by
  change (reference D).tube (.inl ()) (adjust (D.n (.inl ())) t)=_
  rw [blue_correction_zero D,adjust_zero]
  rfl

variable {E : Admissible} {R : Restriction E} (C : ClearSystem E R)

theorem blue_exact_product (t : Torus) : C.L.tube blueIndex t=tubeMap E.D.R t := by
  rw [C.blue_exact,actual_blue]

theorem upper_section (z : Disk) (t : Time) :
    C.L.tube BlueDiskNeighborhood.upperIndex (z,BlueParallelBand.longitude t)=
      blueSphere (20+20*t.val,200+E.D.ρ*z.val.re,-1+2*t.val+E.D.ρ*z.val.im) := by
  rw [C.upper_exact]
  have he : (upper E.D).tube () (z,BlueParallelBand.longitude t)=
      (reference E.D).tube (.inr 0) (z,BlueParallelBand.longitude t) := by
    rw [BlueParallelBand.longitude_value]
    exact normalized_fixed (reference E.D) E.D.n (.inr 0) _
      (BlueParallelBand.longitudeArc_bounds t).1 (Or.inl (BlueParallelBand.longitudeArc_bounds t).2) z
  rw [he]
  change blueSphere (E.D.Q.tube 0 (z,BlueParallelBand.longitude t))=_
  rw [E.D.reference]
  unfold MiterTube.tube BlueParallelBand.longitude
  rw [Homeomorph.symm_apply_apply]
  exact congrArg blueSphere (BlueParallelBand.section_coords E.D.ρ z t)

#print axioms reference_blue
#print axioms blue_correction_zero
#print axioms adjust_zero
#print axioms actual_blue
#print axioms blue_exact_product
#print axioms upper_section
end KnotGeometry.BluePeripheralSource
