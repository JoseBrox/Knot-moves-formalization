import KnotGeometry.BluePanelBTransport
import KnotGeometry.BlueMeshAmbient

/-! Concrete composition with the generated global marked mesh proof.
This module is built in the separate mesh audit. -/
noncomputable section
namespace KnotGeometry.BluePanelBAssembly
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates Figure2Realizations
open BlueActualDetour BlueRadialAdmissible BluePreferredSystem BlueNestedAssembly
open BlueRoundCoordinates IntrinsicFraming BlueSourceExhaustion BlueSpliceCancellation
theorem actual_B_transported_exists :
    ∃ (E : Admissible) (L : FramedTubes Sphere3 J),
    Nonempty (Filled (actual E.D) ≃ₜ Filled L) ∧
    coreSet L (.inl ())=blueSphere '' component panelB ⟨0,by decide +kernel⟩ ∧
    coreSet L (.inr ())=blueSphere '' component panelB ⟨1,by decide +kernel⟩ ∧
    HasCoefficient (single L (.inl ())) 0 ∧ HasCoefficient (single L (.inr ())) 1 :=
  BluePanelBTransport.from_exists BlueMeshAmbient.spatial_comparison
#print axioms actual_B_transported_exists
end KnotGeometry.BluePanelBAssembly
