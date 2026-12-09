import KnotGeometry.BlueTwistInsertion
import KnotGeometry.BlueMeshAmbient

/-! Concrete compatible topological boxes and their integer core insertions. -/
noncomputable section
namespace KnotGeometry.BlueTwistProductAssembly
open Set PolygonCycle PolygonRealization Figure2Realizations
open BlueTwistBox BlueTwistSlotMarks BlueSourceExhaustion BlueSeparatedCore
open GeometricBraid GeometricBraidBox BlueTwistProduct BlueTwistInsertion

theorem actual_compatible_boxes :
    ∃ G : R3 ≃ₜ R3,∃ B : R3 ≃ₜ R3,
      G '' physicalBlack=component panelB ⟨0,by decide +kernel⟩ ∧
      G '' original 2=component panelB ⟨1,by decide +kernel⟩ ∧
      (∀ p,B (G p)=chart p) ∧
      B '' (component panelB ⟨0,by decide +kernel⟩ ∪ component panelB ⟨1,by decide +kernel⟩) ∩ modelBox=straight ∧
      ∀ i : Slot,∀ t : Time,B (linkMap panelB (sampleLink panelB (slotB i) (time i t)))=(t.val,lane (laneOf i),0) := by
  obtain ⟨H,hH⟩ := BlueMeshAmbient.spatial_comparison
  exact compatible_boxes H hH

theorem actual_compatible_insertions :
    ∃ G : R3 ≃ₜ R3,∃ B : R3 ≃ₜ R3,
      (∀ p,B (G p)=chart p) ∧
      B '' (component panelB ⟨0,by decide +kernel⟩ ∪ component panelB ⟨1,by decide +kernel⟩) ∩ modelBox=straight ∧
      ∀ m : ℤ,G '' inserted chart allSource m=
        inserted B (component panelB ⟨0,by decide +kernel⟩ ∪ component panelB ⟨1,by decide +kernel⟩) m := by
  obtain ⟨H,hH⟩ := BlueMeshAmbient.spatial_comparison
  exact compatible_insertions H hH

#print axioms actual_compatible_boxes
#print axioms actual_compatible_insertions
end KnotGeometry.BlueTwistProductAssembly
