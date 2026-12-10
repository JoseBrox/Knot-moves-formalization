import KnotGeometry.BlueIndependentMarks
import KnotGeometry.BlueMeshAmbient

/-! Concrete wrapper for the independent lane and complementary-core
comparison using the separately generated global mesh certificate. -/
noncomputable section
namespace KnotGeometry.BlueIndependentMarksAssembly
open Set PolygonCycle PolygonRealization Figure2Realizations
open BlueSourceExhaustion BlueSeparatedCore BlueTwistSlotMarks BlueTwistBox GeometricBraid
open BlueIndependentMarks

theorem actual_independent_marks :
    ∃ G : R3 ≃ₜ R3,
      G '' physicalBlack=component panelB ⟨0,by decide +kernel⟩ ∧
      G '' original 2=component panelB ⟨1,by decide +kernel⟩ ∧
      (∀ i : Slot,∀ s : Time,G (BlueSmoothBoxes.A (s.val,lane (laneOf i),0))=BlueSmoothBoxes.B (s.val,lane (laneOf i),0)) ∧
      G '' (allSource \ (BlueSmoothBoxes.A '' SmoothThreeLane.box))=
        IndependentBStrip.allB \ (BlueSmoothBoxes.B '' SmoothThreeLane.box) := by
  obtain ⟨H,hH⟩ := BlueMeshAmbient.spatial_comparison
  obtain ⟨G,hb,hr,hm⟩ := BlueIndependentMarks.from_marked H hH
  exact ⟨G,hb,hr,hm,complementary_cores G hb hr hm⟩

#print axioms actual_independent_marks
end KnotGeometry.BlueIndependentMarksAssembly
