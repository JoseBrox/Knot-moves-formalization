import KnotGeometry.BlueMarkedRedTransport
import KnotGeometry.BlueBoxMeshAssembly

/-! Concrete red peripheral assembly; audited only after the full augmented mesh. -/
noncomputable section
namespace KnotGeometry.BlueMarkedRedTransport
open Set PolygonCycle PolygonRealization Figure2Realizations FramedTubes FramingCoordinates
open BlueActualDetour BlueRadialAdmissible BluePreferredSystem BlueNestedAssembly
open BlueStandardCancellation BlueSeparatedCore BlueRoundCoordinates SphereAmbientExtension
open BlueSpliceCancellation BlueBandSphereComparison BlueReferenceSystem IntrinsicFraming
open BlueRedCoreMarks BlueBoxRefinedParameters BlueBoxSpatialComparison
open BlueIndependentStripCharts SmoothStripChart CoreExteriorFraming NestedPeripheralComparison GlobalFraming

theorem actual_red_degrees : ∃ (E : Admissible) (L M : FramedTubes Sphere3 J),
    Nonempty (Filled (actual E.D) ≃ₜ Filled L) ∧
    (∀ i,CoreExteriorFraming.coreSet (single L i)=CoreExteriorFraming.coreSet (single M i)) ∧
    (∀ i,HasCoefficient (single L i) (Figure2IndependentTubes.coeffB i)) ∧
    (∀ i,HasCoefficient (single M i) (Figure2IndependentTubes.coeffB i)) ∧
    ∃ (hc : CoreExteriorFraming.coreSet (single L (.inr ()))=CoreExteriorFraming.coreSet (single M (.inr ()))),
      ∃ (r : ℝ) (hr : 0<r) (hr' : r<1)
      (hfit : ∀ x : Torus,(single M (.inr ())).tube () (CoreTubeFilling.coreMap r hr hr' x)∈(single L (.inr ())).removed),
      ∃ a : ℤ,(a=1 ∨ a= -1) ∧
        Nonempty (BoundaryCharacter (fun b => (transition (single L (.inr ())) (single M (.inr ())) hc r hr hr' hfit b).1) a (a-1)) ∧
        Nonempty (BoundaryCharacter (fun b => (transition (single L (.inr ())) (single M (.inr ())) hc r hr hr' hfit b).2) 0 1) := by
  obtain ⟨P,hP,hC⟩ := BlueBoxMeshAssembly.actual_planar
  exact BlueMarkedRedTransport.red_degrees P hP hC

#print axioms actual_red_degrees
end KnotGeometry.BlueMarkedRedTransport
