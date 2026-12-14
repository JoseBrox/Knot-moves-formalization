import KnotGeometry.BlueRedCoreMarks
import KnotGeometry.BlueRedMeshSlice
import KnotGeometry.BlueRedTubeGerm
import KnotGeometry.MeridianSliceDegree

/-! Concrete midpoint normal sections of the two independently
parametrized red polygons. Both miters are zero at this edge. -/
noncomputable section
namespace KnotGeometry.BlueRedNormalGeometry
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open BlueExteriorEdges Figure2Realizations BlueSpliceData BlueRedCoreMarks BlueBoxRefinedParameters BlueRedMeshSlice
open BluePreferredSystem BlueNestedAssembly BlueReferenceSystem BlueMeridianCharacter
open GlobalFraming SolidTorusExtension CoreTubeFilling

abbrev mid : Time := ⟨1/2,by constructor <;> norm_num⟩
def ws : Circle := domainHomeo 29 (sample (1:Edge 29) mid)
def wt : Circle := domainHomeo (panelB.get tgt).n (sample 1 mid)

def targetFrames := PolygonFramedSystem.frames Figure2IndependentTubes.idxB Figure2IndependentTubes.goodB (.inr ())

theorem source_mid (ρ : ℝ) (z : Disk) : MiterTube.tube (frames 2) ρ (z,ws)=(125,130-ρ*z.val.re,1+ρ*z.val.im) := by
  have h : ((BlueReferenceSystem.P 2).at (1:Edge 29)).x=130 ∧ ((BlueReferenceSystem.P 2).at (1:Edge 29)).y=130 ∧ ((BlueReferenceSystem.P 2).at (1:Edge 29)).z=1 ∧ ((BlueReferenceSystem.P 2).at (next (1:Edge 29))).z=1 ∧
      (RectilinearFrames.raw (BlueReferenceSystem.P 2) (1:Edge 29)).dx= -1 ∧ (RectilinearFrames.raw (BlueReferenceSystem.P 2) (1:Edge 29)).dy=0 ∧ (RectilinearFrames.raw (BlueReferenceSystem.P 2) (1:Edge 29)).L=10 ∧ (RectilinearFrames.raw (BlueReferenceSystem.P 2) (1:Edge 29)).a=0 ∧ (RectilinearFrames.raw (BlueReferenceSystem.P 2) (1:Edge 29)).b=0 := by decide +kernel
  rcases h with ⟨hx,hy,hz,hz',hdx,hdy,hL,ha,hb⟩
  change MiterTube.spatial (frames 2) ρ z ((domainHomeo 29).symm (domainHomeo 29 (sample (1:Edge 29) mid)))=_
  rw [Homeomorph.symm_apply_apply,MiterTube.spatial_sample]
  let he := (frames 2).edge (1:Edge 29)
  have hx' : he.x=130 ∧ he.y=130 ∧ he.z0=1 ∧ he.z1=1 ∧ he.dx= -1 ∧ he.dy=0 ∧ he.L=10 ∧ he.a=0 ∧ he.b=0 := by
    change ((BlueReferenceSystem.P 2).at (1:Edge 29)).x = (130:ℝ) ∧ ((BlueReferenceSystem.P 2).at (1:Edge 29)).y = (130:ℝ) ∧ ((BlueReferenceSystem.P 2).at (1:Edge 29)).z = (1:ℝ) ∧ ((BlueReferenceSystem.P 2).at (next (1:Edge 29))).z = (1:ℝ) ∧ ((RectilinearFrames.raw (BlueReferenceSystem.P 2) 1).dx:ℝ)= -1 ∧ ((RectilinearFrames.raw (BlueReferenceSystem.P 2) 1).dy:ℝ)=0 ∧ ((RectilinearFrames.raw (BlueReferenceSystem.P 2) 1).L:ℝ)=10 ∧ ((RectilinearFrames.raw (BlueReferenceSystem.P 2) 1).a:ℝ)=0 ∧ ((RectilinearFrames.raw (BlueReferenceSystem.P 2) 1).b:ℝ)=0
    norm_num [hx,hy,hz,hz',hdx,hdy,hL,ha,hb]
  rcases hx' with ⟨a,b,c,d,e,f,g,h,i⟩
  change he.forward (MiterTube.samplePoint ρ z mid)=_
  norm_num [MiterEdge.Data.forward,MiterEdge.Data.xi,MiterTube.samplePoint,a,b,c,d,e,f,g,h,i,mid] <;> ring

theorem target_mid (ρ : ℝ) (z : Disk) : MiterTube.tube targetFrames ρ (z,wt)=(100-ρ*z.val.re,105,1+ρ*z.val.im) := by
  let E := targetFrames.edge (1:Edge (panelB.get tgt).n)
  have h : E.x=100 ∧ E.y=100 ∧ E.z0=1 ∧ E.z1=1 ∧ E.dx=0 ∧ E.dy=1 ∧ E.L=10 ∧ E.a=0 ∧ E.b=0 := by
    have h' : ((panelB.get tgt).at 1).x=100 ∧ ((panelB.get tgt).at 1).y=100 ∧ ((panelB.get tgt).at 1).z=1 ∧ ((panelB.get tgt).at (next 1)).z=1 ∧ (RectilinearFrames.raw (panelB.get tgt) 1).dx=0 ∧ (RectilinearFrames.raw (panelB.get tgt) 1).dy=1 ∧ (RectilinearFrames.raw (panelB.get tgt) 1).L=10 ∧ (RectilinearFrames.raw (panelB.get tgt) 1).a=0 ∧ (RectilinearFrames.raw (panelB.get tgt) 1).b=0 := by decide +kernel
    rcases h' with ⟨a,b,c,d,e,f,g,h,i⟩
    change ((panelB.get tgt).at 1).x=(100:ℝ) ∧ ((panelB.get tgt).at 1).y=(100:ℝ) ∧ ((panelB.get tgt).at 1).z=(1:ℝ) ∧ ((panelB.get tgt).at (next 1)).z=(1:ℝ) ∧ ((RectilinearFrames.raw (panelB.get tgt) 1).dx:ℝ)=0 ∧ ((RectilinearFrames.raw (panelB.get tgt) 1).dy:ℝ)=1 ∧ ((RectilinearFrames.raw (panelB.get tgt) 1).L:ℝ)=10 ∧ ((RectilinearFrames.raw (panelB.get tgt) 1).a:ℝ)=0 ∧ ((RectilinearFrames.raw (panelB.get tgt) 1).b:ℝ)=0
    norm_num [a,b,c,d,e,f,g,h,i]
  rcases h with ⟨a,b,c,d,e,f,g,h,i⟩
  change MiterTube.spatial targetFrames ρ z ((domainHomeo (panelB.get tgt).n).symm (domainHomeo (panelB.get tgt).n (sample 1 mid)))=_
  rw [Homeomorph.symm_apply_apply,MiterTube.spatial_sample]
  change E.forward (MiterTube.samplePoint ρ z mid)=_
  norm_num [MiterEdge.Data.forward,MiterEdge.Data.xi,MiterTube.samplePoint,a,b,c,d,e,f,g,h,i,mid] <;> ring

def markedMid : Domain 37 := sample 1 mid

theorem midpoint_mark : srcCircle markedMid=ws ∧ tgtCircle markedMid=wt := by
  have hs : sourceRed.curve markedMid=sample (1:Edge 29) mid := by
    unfold markedMid; rw [RationalPolygonRefinement.Data.sample_time]
    have he : (sourceRed.row 1).edge=1 ∧ (sourceRed.row 1).lo=0 ∧ (sourceRed.row 1).hi=1 := by decide +kernel
    rcases he with ⟨he,h0,h1⟩
    congr 1
    apply Subtype.ext
    change lerp ((sourceRed.row 1).lo:ℝ) ((sourceRed.row 1).hi:ℝ) mid.val=mid.val
    rw [h0,h1]; norm_num [lerp,mid]
  have ht : targetRed.curve markedMid=sample (1:Edge (panelB.get tgt).n) mid := by
    unfold markedMid; rw [RationalPolygonRefinement.Data.sample_time]
    have he : (targetRed.row 1).edge=1 ∧ (targetRed.row 1).lo=0 ∧ (targetRed.row 1).hi=1 := by decide +kernel
    rcases he with ⟨he,h0,h1⟩
    congr 1
    apply Subtype.ext
    change lerp ((targetRed.row 1).lo:ℝ) ((targetRed.row 1).hi:ℝ) mid.val=mid.val
    rw [h0,h1]; norm_num [lerp,mid]
  constructor
  · unfold srcCircle ws; rw [hs]
  · unfold tgtCircle wt; rw [ht]

theorem core_midpoints : half (linkMap splice (A ⟨spl,markedMid⟩))=(125,130,1) ∧
    linkMap panelB (B ⟨tgt,markedMid⟩)=(100,105,1) := by
  constructor
  · rw [← src_value,midpoint_mark.1]
    have h := source_mid 0 zeroDisk
    rw [MiterTube.tube_core] at h
    simpa [LinkReferenceTubes.core] using h
  · rw [← tgt_value,midpoint_mark.2]
    have h := target_mid 0 zeroDisk
    rw [MiterTube.tube_core] at h
    simpa [LinkReferenceTubes.core] using h

#print axioms midpoint_mark
#print axioms core_midpoints
#print axioms source_mid
#print axioms target_mid
end KnotGeometry.BlueRedNormalGeometry
