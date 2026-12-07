import KnotGeometry.BlueMeshSource
import KnotGeometry.BlueMeshTarget
import KnotGeometry.BlueMeshArcAll

/-! Concrete ambient equivalence of the certified near-source splice
with independent B. This is a topological comparison of unframed
polygonal embeddings, not the actual band-sum or smooth surgery result. -/
noncomputable section
namespace KnotGeometry.BlueMeshAmbient
open Set PolygonCycle PolygonRealization MarkedProjectionMatching Figure2Realizations
open BlueSpliceData BlueSpliceGraphMatching BlueMeshData BlueMeshArc
open PlanarMeshGluing PlanarMeshArcTransport PlanarMeshIntegerCertificate
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

/-- The two concrete realizations coincide on the boundary of the square. -/
theorem fixed_boundary (v : BlueMeshData.V) (h : RP v ∉ PlanarMeshSquare.openSquare 250) : RQ v=RP v := by
  by_cases h0 : v=133
  · subst v; exact congrArg PlanarMeshRational.realPoint (show TP 133=SP 133 by decide +kernel)
  by_cases h1 : v=134
  · subst v; exact congrArg PlanarMeshRational.realPoint (show TP 134=SP 134 by decide +kernel)
  by_cases h2 : v=135
  · subst v; exact congrArg PlanarMeshRational.realPoint (show TP 135=SP 135 by decide +kernel)
  by_cases h3 : v=136
  · subst v; exact congrArg PlanarMeshRational.realPoint (show TP 136=SP 136 by decide +kernel)
  exfalso
  apply h
  obtain ⟨hx0,hx1,hy0,hy1⟩ := BlueMeshSource.interior_check v h0 h1 h2 h3
  have hd : (0:ℚ)<BlueMeshSource.denominator := by decide +kernel
  unfold PlanarMeshSquare.openSquare
  simp only [Set.mem_prod,Set.mem_Ioo,RP,Function.comp_apply,actualPoint,PlanarMeshInteger.unscale,PlanarMeshRational.realPoint]
  exact ⟨⟨by exact_mod_cast div_pos (show (0:ℚ)<(BlueMeshSource.p v).1 by exact_mod_cast hx0) hd,
    by exact_mod_cast (div_lt_iff₀ hd).mpr (show ((BlueMeshSource.p v).1:ℚ)<250*(BlueMeshSource.denominator:ℚ) by exact_mod_cast hx1)⟩,
    ⟨by exact_mod_cast div_pos (show (0:ℚ)<(BlueMeshSource.p v).2 by exact_mod_cast hy0) hd,
    by exact_mod_cast (div_lt_iff₀ hd).mpr (show ((BlueMeshSource.p v).2:ℚ)<250*(BlueMeshSource.denominator:ℚ) by exact_mod_cast hy1)⟩⟩

/-- The genuine plane homeomorphism agrees on the entire marked graph,
not only at crossings and subdivision points. -/
theorem planar_comparison : ∃ H : R2 ≃ₜ R2,
    (∀ x,x∉PlanarMeshSquare.openSquare 250 → H x=x) ∧
    ∀ x : K,H (projected splice A x)=projected panelB B x := by
  have hE : SquareEmbedding (250:ℝ) faces RP := by
    simpa using (PlanarMeshRational.certificate_sound 250 faces SP BlueMeshSource.meshCertificate)
  have hF : SquareEmbedding (250:ℝ) faces RQ := by
    simpa using (PlanarMeshRational.certificate_sound 250 faces TP BlueMeshTarget.meshCertificate)
  obtain ⟨H,hfixed,hH⟩ := ambient_affine_edges 250 (by norm_num) faces RP RQ hE hF fixed_boundary
  refine ⟨H,hfixed,?_⟩
  rintro ⟨c,q⟩
  obtain ⟨i,t,_,rfl⟩ := halfOpen q
  exact all_arcs H hH c i t

/-- The spatial height shear completes the topological ambient map. -/
theorem spatial_comparison : ∃ H : R3 ≃ₜ R3,
    ∀ x : K,H (linkMap splice (A x))=linkMap panelB (B x) := by
  obtain ⟨H,_,hH⟩ := planar_comparison
  exact BlueSpliceHeightComparison.ambient_from_planar H hH

#print axioms fixed_boundary
#print axioms planar_comparison
#print axioms spatial_comparison
end KnotGeometry.BlueMeshAmbient
