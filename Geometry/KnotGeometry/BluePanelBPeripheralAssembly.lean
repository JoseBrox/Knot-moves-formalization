import KnotGeometry.BluePanelBPeripheral
import KnotGeometry.BlueMeshAmbient

/-! Concrete composition of the independent peripheral comparison
with the generated marked mesh theorem. Checked by the separate
global mesh audit, not the generic local checkpoint. -/
noncomputable section
namespace KnotGeometry.BluePanelBPeripheralAssembly
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates Figure2Realizations
open BlueActualDetour BlueRadialAdmissible BluePreferredSystem BlueNestedAssembly
open BlueRoundCoordinates IntrinsicFraming BlueSourceExhaustion
open Figure2IndependentTubes CoreExteriorFraming BluePanelBPeripheral
theorem actual_B_peripheral_exists :
    ∃ (E : Admissible) (L M : FramedTubes Sphere3 J),
      Nonempty (Filled (actual E.D) ≃ₜ Filled L) ∧
      (∀ i,coreSet (single L i)=blueSphere '' component panelB (idxB i)) ∧
      (∀ i,coreSet (single M i)=blueSphere '' component panelB (idxB i)) ∧
      (∀ i,HasCoefficient (single L i) (coeffB i)) ∧
      (∀ i,HasCoefficient (single M i) (coeffB i)) ∧
      Comparison L M :=
  BluePanelBPeripheral.from_marked BlueMeshAmbient.spatial_comparison
#print axioms actual_B_peripheral_exists
end KnotGeometry.BluePanelBPeripheralAssembly
