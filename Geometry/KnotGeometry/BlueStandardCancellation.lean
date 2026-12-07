import KnotGeometry.BlueStandardSurvivor
import KnotGeometry.BlueMutualZero

/-! Combine the unconditional actual cancellation with the fixed
geometric representative. Both surviving framed tubes, not merely
their cores, are transported by the same sphere homeomorphism. -/
noncomputable section
namespace KnotGeometry.BlueStandardCancellation
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open BlueActualDetour BlueRadialAdmissible BlueSlideExterior BlueSlideCore
open BlueDiskNeighborhood BlueActualCancellation BlueNestedAssembly
open BlueBandSphereComparison BlueStandardSurvivor BlueStandardBandCore
open BluePreferredSystem IntrinsicFraming
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

variable {E : Admissible} {R : Restriction E} (C : ClearSystem E R)

def standardized : FramedTubes Sphere3 J := (survivors C).push (standardMotion E)

theorem lower_core_value (w : Circle) :
    (standardized C).tube (.inl ()) (zeroDisk,w)=standardMotion E (restoredLower E R w) := by
  change standardMotion E (C.L.tube lowerIndex (zeroDisk,w))=_
  rw [C.core_exact]
  rfl

theorem red_core_value (w : Circle) :
    (standardized C).tube (.inr ()) (zeroDisk,w)= (actual E.D).tube (.inr 2) (zeroDisk,w) := by
  change standardMotion E (C.L.tube redIndex (zeroDisk,w))=_
  rw [C.core_exact]
  exact standard_red E R w

theorem lower_core : range (fun w : Circle => (standardized C).tube (.inl ()) (zeroDisk,w))=
    flatSphere '' standardBlack := by
  rw [show (fun w : Circle => (standardized C).tube (.inl ()) (zeroDisk,w))=standardMotion E ∘ restoredLower E R from funext (lower_core_value C)]
  rw [Set.range_comp]
  exact standard_core E R

theorem red_core : range (fun w : Circle => (standardized C).tube (.inr ()) (zeroDisk,w))=
    flatSphere '' trace 2 := by
  rw [show (fun w : Circle => (standardized C).tube (.inr ()) (zeroDisk,w))=flatSphere ∘ traceParam 2 from funext (fun w => (red_core_value C w).trans (actual_core E 2 w))]
  rw [Set.range_comp]
  rfl

theorem standard_filling : Nonempty (Filled (actual E.D) ≃ₜ Filled (standardized C)) := by
  obtain ⟨H⟩ := cancellation C
  exact ⟨H.trans (filledPush (survivors C) (standardMotion E))⟩

theorem standard_lower_coefficient (h : HasCoefficient (single C.L lowerIndex) 0) :
    HasCoefficient (single (standardized C) (.inl ())) 0 := by
  have he : single (standardized C) (.inl ()) = (single C.L lowerIndex).push (standardMotion E) := by
    apply tubes_eq_of_map
    rfl
  rw [he]
  exact CoreExteriorFraming.coefficient_push _ _ _ h

theorem standard_red_coefficient (h : HasCoefficient (single C.L redIndex) 1) :
    HasCoefficient (single (standardized C) (.inr ())) 1 := by
  have he : single (standardized C) (.inr ()) = (single C.L redIndex).push (standardMotion E) := by
    apply tubes_eq_of_map
    rfl
  rw [he]
  exact CoreExteriorFraming.coefficient_push _ _ _ h

/-- Actual A surgery at m=0 is homeomorphic to surgery on a genuine
framed tube system with the fixed explicit standard cores and the
correct intrinsic coefficients. No independently chosen target tubes
or assumed isotopy between unrelated tube systems enter this result. -/
theorem actual_standard_cancellation_exists : ∃ (E : Admissible) (L : FramedTubes Sphere3 J),
    Nonempty (Filled (actual E.D) ≃ₜ Filled L) ∧
    range (fun w : Circle => L.tube (.inl ()) (zeroDisk,w))=flatSphere '' standardBlack ∧
    range (fun w : Circle => L.tube (.inr ()) (zeroDisk,w))=flatSphere '' trace 2 ∧
    HasCoefficient (single L (.inl ())) 0 ∧ HasCoefficient (single L (.inr ())) 1 := by
  obtain ⟨E,R,C,h,hred,hlow⟩ := BlueMutualZero.actual_framed_cancellation_exists
  exact ⟨E,standardized C,standard_filling C,lower_core C,red_core C,
    standard_lower_coefficient C hlow,standard_red_coefficient C hred⟩

#print axioms lower_core_value
#print axioms red_core_value
#print axioms lower_core
#print axioms red_core
#print axioms standard_filling
#print axioms standard_lower_coefficient
#print axioms standard_red_coefficient
#print axioms actual_standard_cancellation_exists
end KnotGeometry.BlueStandardCancellation
