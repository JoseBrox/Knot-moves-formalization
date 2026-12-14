import KnotGeometry.BlueRedPositiveTransport
import KnotGeometry.BlueBoxMeshAssembly

/-! Instantiate the positive red peripheral theorem using the complete
augmented mesh and the two exact adjacent normal-slice faces. -/
noncomputable section
namespace KnotGeometry.BlueRedPositiveAssembly
open Set PolygonCycle PolygonRealization Figure2Realizations FramedTubes FramingCoordinates
open BlueActualDetour BlueRadialAdmissible BluePreferredSystem BlueNestedAssembly
open BlueRoundCoordinates IntrinsicFraming CoreExteriorFraming NestedPeripheralComparison GlobalFraming
open BlueBoxMeshData BlueBoxMeshArcs BlueBoxMeshMembership BlueBoxMeshAssembly
open BlueBoxRefinedParameters BlueIndependentStripCharts SmoothStripChart
open PlanarMeshGluing PlanarMeshIntegerCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem actual_red_degrees_positive : ∃ (E : Admissible) (L M : FramedTubes Sphere3 J),
    Nonempty (Filled (actual E.D) ≃ₜ Filled L) ∧
    (∀ i,CoreExteriorFraming.coreSet (single L i)=CoreExteriorFraming.coreSet (single M i)) ∧
    (∀ i,HasCoefficient (single L i) (Figure2IndependentTubes.coeffB i)) ∧
    (∀ i,HasCoefficient (single M i) (Figure2IndependentTubes.coeffB i)) ∧
    ∃ (hc : CoreExteriorFraming.coreSet (single L (.inr ()))=CoreExteriorFraming.coreSet (single M (.inr ()))),
      ∃ (r : ℝ) (hr : 0<r) (hr' : r<1)
      (hfit : ∀ x : Torus,(single M (.inr ())).tube () (CoreTubeFilling.coreMap r hr hr' x)∈(single L (.inr ())).removed),
      Nonempty (BoundaryCharacter (fun b => (transition (single L (.inr ())) (single M (.inr ())) hc r hr hr' hfit b).1) 1 0) ∧
        Nonempty (BoundaryCharacter (fun b => (transition (single L (.inr ())) (single M (.inr ())) hc r hr hr' hfit b).2) 0 1) := by
  have hE : SquareEmbedding (250:ℝ) faces RP := by
    simpa using (PlanarMeshRational.certificate_sound 250 faces SP BlueBoxMeshSource.meshCertificate)
  have hF : SquareEmbedding (250:ℝ) faces RQ := by
    simpa using (PlanarMeshRational.certificate_sound 250 faces TP BlueBoxMeshTarget.meshCertificate)
  obtain ⟨G,_,hG⟩ := ambient_exists 250 (by norm_num) faces RP RQ hE hF fixed_boundary
  obtain ⟨P,hP,hC,hoff⟩ := BlueBoxMeshPlanar.comparison_off faces strip_membership marked_membership G hG
  have hp : ((17,36,35) : Face BlueBoxMeshData.V)∈faces := by decide +kernel
  have hn : ((36,17,18) : Face BlueBoxMeshData.V)∈faces := by decide +kernel
  exact BlueRedPositiveTransport.red_degrees_positive P hP hC (BlueRedMeshSlice.amended_normal_line faces hp hn G hG P hoff)

#print axioms actual_red_degrees_positive
end KnotGeometry.BlueRedPositiveAssembly
