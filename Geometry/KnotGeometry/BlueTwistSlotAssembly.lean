import KnotGeometry.BlueTwistSlotMarks
import KnotGeometry.BlueMeshAmbient

/-! Concrete marked-core comparison after the generated global mesh.
This does not identify a three-strand product box or its collar. -/
noncomputable section
namespace KnotGeometry.BlueTwistSlotAssembly
open Set PolygonCycle PolygonRealization Figure2Realizations
open BlueSeparatedCore BlueSourceExhaustion BlueTwistSlotMarks

theorem actual_marked_cores :
    ∃ G : R3 ≃ₜ R3,
      G '' physicalBlack=component panelB ⟨0,by decide +kernel⟩ ∧
      G '' original 2=component panelB ⟨1,by decide +kernel⟩ ∧
      ∀ i : Slot,∀ t : Time,G (linkMap panelA (sampleLink panelA (slotA i) t))=linkMap panelB (sampleLink panelB (slotB i) t) := by
  obtain ⟨H,hH⟩ := BlueMeshAmbient.spatial_comparison
  exact from_marked H hH

#print axioms actual_marked_cores
end KnotGeometry.BlueTwistSlotAssembly
