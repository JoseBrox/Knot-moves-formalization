import KnotGeometry.BlueBoxRefinedEdges
import KnotGeometry.BlueBoxMeshSourcePoints
import KnotGeometry.BlueBoxMeshTargetPoints

/-! Read all paired marked subarcs of the augmented mesh, using the
independent rational parametrizations rather than the old marked times. -/
noncomputable section
namespace KnotGeometry.BlueBoxMeshArcs
open Set PolygonCycle PolygonRealization RationalPolygonRefinement
open Figure2Realizations BlueSpliceData MarkedProjectionMatching
open PlanarMeshGluing PlanarMeshIntegerCertificate PlanarMeshArcTransport PlanarMeshArcCoverage
open BlueBoxRefinedParameters BlueBoxMeshData
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev SP := actualPoint BlueBoxMeshSource.denominator BlueBoxMeshSource.p
abbrev TP := actualPoint BlueBoxMeshTarget.denominator BlueBoxMeshTarget.p
abbrev RP := PlanarMeshRational.realPoint ∘ SP
abbrev RQ := PlanarMeshRational.realPoint ∘ TP
abbrev ids := BlueBoxRefinedEdges.edge

theorem source_points (c : Fin 2) : ∀ i : Edge (count c),
    SP (ids c i).1=edgePoint (splice.get c) ((source c).row i).edge ((source c).row i).lo ∧
    SP (ids c i).2=edgePoint (splice.get c) ((source c).row i).edge ((source c).row i).hi := by
  fin_cases c <;> decide +kernel

theorem target_points (c : Fin 2) : ∀ i : Edge (count c),
    TP (ids c i).1=edgePoint (panelB.get c) ((target c).row i).edge ((target c).row i).lo ∧
    TP (ids c i).2=edgePoint (panelB.get c) ((target c).row i).edge ((target c).row i).hi := by
  fin_cases c <;> decide +kernel

theorem source_arc (c : Fin 2) (i : Edge (count c)) (t : Time) :
    projected splice A ⟨c,sample i t⟩=mix (RP (ids c i).1) (RP (ids c i).2) t.val := by
  change projection (polygonMap (splice.get c) ((source c).curve (sample i t)))=_
  rw [(source c).projected_arc,← (source_points c i).1,← (source_points c i).2]; rfl

theorem target_arc (c : Fin 2) (i : Edge (count c)) (t : Time) :
    projected panelB B ⟨c,sample i t⟩=mix (RQ (ids c i).1) (RQ (ids c i).2) t.val := by
  change projection (polygonMap (panelB.get c) ((target c).curve (sample i t)))=_
  rw [(target c).projected_arc,← (target_points c i).1,← (target_points c i).2]; rfl

/-- The full graph comparison follows from affine action on the marked
edges; all points, including seams, are accounted for. -/
theorem graph_comparison (G : R2 → R2)
    (hG : ∀ c i (t : Time),G (mix (RP (ids c i).1) (RP (ids c i).2) t.val)=mix (RQ (ids c i).1) (RQ (ids c i).2) t.val) :
    ∀ x : K,G (projected splice A x)=projected panelB B x := by
  rintro ⟨c,q⟩
  obtain ⟨i,t,_,rfl⟩ := halfOpen q
  rw [source_arc,target_arc]; exact hG c i t

#print axioms source_points
#print axioms target_points
#print axioms source_arc
#print axioms target_arc
#print axioms graph_comparison
end KnotGeometry.BlueBoxMeshArcs
