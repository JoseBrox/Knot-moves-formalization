import KnotGeometry.BlueBoxPhysicalComparison
import KnotGeometry.MarkedCircleOrientation
import KnotGeometry.BluePanelBPeripheral

/-! The red component has not been cut or reversed by the blue
cancellation. Its original indexed polygon is the doubled-height
splice red polygon, with the same cyclic starting point. -/
noncomputable section
namespace KnotGeometry.BlueRedCoreMarks
open Set PolygonCycle PolygonRealization Figure2Realizations BlueReferenceSystem BlueSpliceData
open BlueExteriorEdges BlueSourceExhaustion BlueSeparatedCore
open BlueBoxRefinedParameters BlueBoxSpatialComparison BlueBoxRefinedHeight
open GlobalFraming MarkedCircleOrientation RationalPolygonRefinement

abbrev src : Component panelA := idx 2
abbrev spl : Component splice := ⟨1,by decide +kernel⟩
abbrev tgt : Component panelB := ⟨1,by decide +kernel⟩

/-- The order, not merely the set, of all thirty red edges agrees. -/
theorem edge_order (j : Edge 29) :
    pair panelA 2 ⟨src,j⟩=pair splice 1 ⟨spl,j⟩ := by revert j; decide +kernel

theorem original_red (q : Domain 29) :
    linkMap panelA ⟨src,q⟩=half (linkMap splice ⟨spl,q⟩) := by
  obtain ⟨i,t,_,rfl⟩ := halfOpen q
  change linkMap panelA (sampleLink panelA ⟨src,i⟩ t)=half (linkMap splice (sampleLink splice ⟨spl,i⟩ t))
  rw [← arc_source,← arc_target,edge_order]

def srcCircle (q : Domain 37) : Circle := domainHomeo 29 (sourceRed.curve q)
def tgtCircle (q : Domain 37) : Circle := domainHomeo (panelB.get tgt).n (targetRed.curve q)

theorem src_value (q : Domain 37) :
    LinkReferenceTubes.core idx 2 (srcCircle q)=half (linkMap splice (A ⟨spl,q⟩)) := by
  change linkMap panelA ⟨src,(domainHomeo 29).symm (domainHomeo 29 (sourceRed.curve q))⟩=half (linkMap splice (A ⟨spl,q⟩))
  rw [Homeomorph.symm_apply_apply]
  exact original_red _

theorem tgt_value (q : Domain 37) :
    LinkReferenceTubes.core Figure2IndependentTubes.idxB (.inr ()) (tgtCircle q)=linkMap panelB (B ⟨tgt,q⟩) := by
  change linkMap panelB ⟨tgt,(domainHomeo (panelB.get tgt).n).symm (domainHomeo (panelB.get tgt).n (targetRed.curve q))⟩=linkMap panelB (B ⟨tgt,q⟩)
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- The transition in the red longitude parameter has positive degree. -/
def changeCircle : Circle ≃ₜ Circle :=
  ((domainHomeo (panelB.get tgt).n).symm.trans targetRed.curve.symm).trans
    (sourceRed.curve.trans (domainHomeo 29))

theorem changeCircle_value (q : Domain 37) : changeCircle (tgtCircle q)=srcCircle q := by
  change domainHomeo 29 (sourceRed.curve (targetRed.curve.symm ((domainHomeo (panelB.get tgt).n).symm (domainHomeo (panelB.get tgt).n (targetRed.curve q)))))=_
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
  rfl

theorem changeCircle_degree : ∃ c : Circle → ℝ,Continuous c ∧ ∀ w,changeCircle w=w*unitExp (c w) :=
  paired_degree sourceRed.times targetRed.times

#print axioms edge_order
#print axioms original_red
#print axioms src_value
#print axioms tgt_value
#print axioms changeCircle_value
#print axioms changeCircle_degree
end KnotGeometry.BlueRedCoreMarks
