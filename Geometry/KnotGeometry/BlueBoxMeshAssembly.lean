import KnotGeometry.BlueBoxMeshSource
import KnotGeometry.BlueBoxMeshTarget
import KnotGeometry.BlueBoxMeshMembership
import KnotGeometry.BlueBoxPhysicalComparison

/-! Concrete independent-box instantiation of the full augmented mesh.
The complete global embedding certificates are generated separately. -/
noncomputable section
namespace KnotGeometry.BlueBoxMeshAssembly
open Set PolygonCycle PolygonRealization Figure2Realizations
open BlueBoxMeshData BlueBoxMeshArcs BlueBoxMeshMembership
open BlueBoxRefinedParameters BlueIndependentStripCharts SmoothStripChart
open BlueBoxSpatialComparison BlueSeparatedCore BlueTwistBox
open PlanarMeshGluing PlanarMeshIntegerCertificate
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

theorem fixed_boundary (v : BlueBoxMeshData.V) (h : RP v ∉ PlanarMeshSquare.openSquare 250) : RQ v=RP v := by
  by_cases h0 : v=139
  · subst v; exact congrArg PlanarMeshRational.realPoint (show TP 139=SP 139 by decide +kernel)
  by_cases h1 : v=140
  · subst v; exact congrArg PlanarMeshRational.realPoint (show TP 140=SP 140 by decide +kernel)
  by_cases h2 : v=141
  · subst v; exact congrArg PlanarMeshRational.realPoint (show TP 141=SP 141 by decide +kernel)
  by_cases h3 : v=142
  · subst v; exact congrArg PlanarMeshRational.realPoint (show TP 142=SP 142 by decide +kernel)
  exfalso
  apply h
  obtain ⟨hx0,hx1,hy0,hy1⟩ := BlueBoxMeshSource.interior_check v h0 h1 h2 h3
  have hd : (0:ℚ)<BlueBoxMeshSource.denominator := by decide +kernel
  unfold PlanarMeshSquare.openSquare
  simp only [Set.mem_prod,Set.mem_Ioo,RP,Function.comp_apply,actualPoint,PlanarMeshInteger.unscale,PlanarMeshRational.realPoint]
  exact ⟨⟨by exact_mod_cast div_pos (show (0:ℚ)<(BlueBoxMeshSource.p v).1 by exact_mod_cast hx0) hd,
    by exact_mod_cast (div_lt_iff₀ hd).mpr (show ((BlueBoxMeshSource.p v).1:ℚ)<250*(BlueBoxMeshSource.denominator:ℚ) by exact_mod_cast hx1)⟩,
    ⟨by exact_mod_cast div_pos (show (0:ℚ)<(BlueBoxMeshSource.p v).2 by exact_mod_cast hy0) hd,
    by exact_mod_cast (div_lt_iff₀ hd).mpr (show ((BlueBoxMeshSource.p v).2:ℚ)<250*(BlueBoxMeshSource.denominator:ℚ) by exact_mod_cast hy1)⟩⟩

theorem actual_planar : ∃ P : R2 ≃ₜ R2,
    (∀ x : K,P (MarkedProjectionMatching.projected BlueSpliceData.splice A x)=MarkedProjectionMatching.projected panelB B x) ∧
    ∀ q : Rect,q.1.val∈Icc (-1/80:ℝ) (81/80) → P (chartA.map q)=chartB.map q := by
  have hE : SquareEmbedding (250:ℝ) faces RP := by
    simpa using (PlanarMeshRational.certificate_sound 250 faces SP BlueBoxMeshSource.meshCertificate)
  have hF : SquareEmbedding (250:ℝ) faces RQ := by
    simpa using (PlanarMeshRational.certificate_sound 250 faces TP BlueBoxMeshTarget.meshCertificate)
  obtain ⟨G,_,hG⟩ := ambient_exists 250 (by norm_num) faces RP RQ hE hF fixed_boundary
  exact BlueBoxMeshPlanar.comparison faces strip_membership marked_membership G hG

theorem actual_independent_insertions : ∃ G : R3 ≃ₜ R3,
    G '' physicalBlack=BlueSourceExhaustion.component panelB ⟨0,by decide +kernel⟩ ∧
    G '' original 2=BlueSourceExhaustion.component panelB ⟨1,by decide +kernel⟩ ∧
    (∀ p∈SmoothThreeLane.box,G (BlueSmoothBoxes.A p)=BlueSmoothBoxes.B p) ∧
    ∀ m : ℤ,G '' ((allSource \ (BlueSmoothBoxes.A '' SmoothThreeLane.box))∪BlueSmoothBoxes.A '' BlueTwistInsertion.braided m)=
      (IndependentBStrip.allB \ (BlueSmoothBoxes.B '' SmoothThreeLane.box))∪BlueSmoothBoxes.B '' BlueTwistInsertion.braided m := by
  obtain ⟨P,hP,hC⟩ := actual_planar
  exact BlueBoxPhysicalComparison.independent_insertions P hP hC

#print axioms fixed_boundary
#print axioms actual_planar
#print axioms actual_independent_insertions
end KnotGeometry.BlueBoxMeshAssembly
