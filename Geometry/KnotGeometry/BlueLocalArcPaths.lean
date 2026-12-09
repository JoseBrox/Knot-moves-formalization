import KnotGeometry.BlueLocalMeshAmbient
import KnotGeometry.BlueSeparatedCore
import KnotGeometry.MeshVertexHeight
import KnotGeometry.RelativeHeightLift

/-! Read the marked paths of the local mesh as entire real-parametric
arcs, with a continuous graph height on each. Source heights are
measured in the exact flattened graph-disk chart; target heights are
half the splice heights. This module does not yet assert exhaustion
of the independently defined complete link cores. -/
noncomputable section
namespace KnotGeometry.BlueLocalArcPaths
open Set PolygonCycle PolygonRealization
open BlueLocalMeshData BlueLocalMeshAmbient PlanarMeshGluing PlanarMeshArcTransport
open GraphDisks PanelDisks
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

abbrev J := Fin 12
def edge (i : J) : BlueLocalMeshData.V×BlueLocalMeshData.V := [(7,8),(8,9),(9,10),(10,11),(11,1),
  (4,12),(12,13),(13,14),(14,15),(15,16),(16,17),(17,3)].getD i.val (0,0)

def a (i : J) : BlueLocalMeshData.V := (edge i).1
def b (i : J) : BlueLocalMeshData.V := (edge i).2

theorem edge_mem (i : J) : ∃ f∈faces,a i∈vertices f ∧ b i∈vertices f := by
  have h : ∀ i : J,faces.any (fun f => decide (a i∈vertices f ∧ b i∈vertices f))=true := by decide +kernel
  obtain ⟨f,hf,h⟩ := List.any_eq_true.mp (h i)
  exact ⟨f,hf,of_decide_eq_true h⟩

def sourcePoint (v : BlueLocalMeshData.V) : R2 := toSquare.symm (SP v)
def targetPoint (v : BlueLocalMeshData.V) : R2 := toSquare.symm (TP v)

def sourceCoords (v : BlueLocalMeshData.V) : R2 := [(20,90),(30,90),(40,90),(40,100),(40,200),(40,210),(20,210),(20,200),
  (119/4,200),(115/4,190),(115/4,2234/23),(30,2188/23),(121/4,200),(117/4,190),
  (117/4,150),(117/4,2258/23),(30,2212/23),(30,100),(20+253/28,190)].getD v.val (0,0)

def targetCoords (v : BlueLocalMeshData.V) : R2 := [(20,90),(30,90),(40,90),(40,100),(40,200),(40,210),(20,210),(20,200),
  (25,200),(25,190),(25,94),(30,94),(35,200),(35,190),(28,190),(28,96),(30,96),(30,100),(20+44/7,90+6*(370/21))].getD v.val (0,0)

theorem source_point (v : BlueLocalMeshData.V) : sourcePoint v=sourceCoords v := by
  fin_cases v <;> norm_num [sourcePoint,sourceCoords,toSquare,PlanarMeshLocalCertificate.realPoint,
    PlanarMeshIntegerCertificate.actualPoint,PlanarMeshInteger.unscale,PlanarMeshRational.realPoint,
    BlueLocalMeshSource.p,BlueLocalMeshSource.den]

theorem target_point (v : BlueLocalMeshData.V) : targetPoint v=targetCoords v := by
  fin_cases v <;> norm_num [targetPoint,targetCoords,toSquare,PlanarMeshLocalCertificate.realPoint,
    PlanarMeshIntegerCertificate.actualPoint,PlanarMeshInteger.unscale,PlanarMeshRational.realPoint,
    BlueLocalMeshTarget.p,BlueLocalMeshTarget.den]

def sourceZ (v : BlueLocalMeshData.V) : ℝ := [0,-13/24,0,2,2,0,0,-2,-1/20,-1/20,-1/20,-1/20,
  1/20,1/20,1/20,1/20,1/20,5/12,0].getD v.val 0

def targetZ (v : BlueLocalMeshData.V) : ℝ := [0,0,0,1,1,0,0,-1,-1/2,-24/53,0,0,1/2,1/2,0,0,0,0,0].getD v.val 0

def xy (p : BlueLocalMeshData.V → R2) (i : J) (t : Time) : R2 := PlanarMeshArcTransport.mix (p (a i)) (p (b i)) t.val

def z (h : BlueLocalMeshData.V → ℝ) (i : J) (t : Time) : ℝ := PolygonRealization.lerp (h (a i)) (h (b i)) t.val

def lift (p : BlueLocalMeshData.V → R2) (h : BlueLocalMeshData.V → ℝ) (i : J) (t : Time) : R3 := ((xy p i t).1,(xy p i t).2,z h i t)

def sourceArc (i : J) (t : Time) : R3 := (flatten gridA).symm (lift sourcePoint sourceZ i t)
def targetArc (i : J) (t : Time) : R3 := lift targetPoint targetZ i t

def sourceLocal : Set R3 := range (fun q : J×Time => sourceArc q.1 q.2)
def targetLocal : Set R3 := range (fun q : J×Time => targetArc q.1 q.2)
def sourceProjection : Set R2 := range (fun q : J×Time => xy sourcePoint q.1 q.2)
def targetProjection : Set R2 := range (fun q : J×Time => xy targetPoint q.1 q.2)

theorem source_proj (i : J) (t : Time) : projection (sourceArc i t)=xy sourcePoint i t := rfl

theorem target_proj (i : J) (t : Time) : projection (targetArc i t)=xy targetPoint i t := rfl

theorem source_projection : projection '' sourceLocal=sourceProjection := by rw [sourceLocal,← range_comp]; rfl

theorem target_projection : projection '' targetLocal=targetProjection := by rw [targetLocal,← range_comp]; rfl

theorem xy_continuous (p : BlueLocalMeshData.V → R2) (i : J) : Continuous (xy p i) := by
  unfold xy PlanarMeshArcTransport.mix
  fun_prop

theorem projection_compact (p : BlueLocalMeshData.V → R2) : IsCompact (range (fun q : J×Time => xy p q.1 q.2)) := by
  have he : range (fun q : J×Time => xy p q.1 q.2)=⋃ i : J,range (xy p i) := by
    ext x; constructor
    · rintro ⟨⟨i,t⟩,rfl⟩; exact mem_iUnion.mpr ⟨i,t,rfl⟩
    · intro h; obtain ⟨i,t,rfl⟩ := mem_iUnion.mp h; exact ⟨(i,t),rfl⟩
  rw [he]
  exact isCompact_iUnion (fun i => isCompact_range (xy_continuous p i))

theorem source_height : ∃ h : R2 → ℝ,Continuous h ∧ ∀ i : J,∀ t : Time,
    h (xy sourcePoint i t)=(sourceArc i t).2.2 := by
  obtain ⟨f,hf,h⟩ := MeshVertexHeight.interpolation 20 faces SP source_cover sourceZ
  refine ⟨fun p => f (toSquare p)+heightR gridA.terms p,(hf.comp toSquare.continuous).add (height_continuous _),?_⟩
  intro i t
  have he : toSquare (xy sourcePoint i t)=PlanarMeshArcTransport.mix (SP (a i)) (SP (b i)) t.val := by
    unfold xy sourcePoint; rw [← unsquare_mix,Homeomorph.apply_symm_apply]
  change f (toSquare (xy sourcePoint i t))+heightR gridA.terms (xy sourcePoint i t)=_
  rw [he,h _ _ (edge_mem i) t]
  rfl

theorem target_height : ∃ h : R2 → ℝ,Continuous h ∧ ∀ i : J,∀ t : Time,
    h (xy targetPoint i t)=(targetArc i t).2.2 := by
  obtain ⟨f,hf,h⟩ := MeshVertexHeight.interpolation 20 faces TP target_cover targetZ
  refine ⟨f ∘ toSquare,hf.comp toSquare.continuous,?_⟩
  intro i t
  have he : toSquare (xy targetPoint i t)=PlanarMeshArcTransport.mix (TP (a i)) (TP (b i)) t.val := by
    unfold xy targetPoint; rw [← unsquare_mix,Homeomorph.apply_symm_apply]
  change f (toSquare (xy targetPoint i t))=_
  rw [he,h _ _ (edge_mem i) t]
  rfl

theorem source_graph (f : R2 → ℝ) (hf : ∀ i : J,∀ t : Time,f (xy sourcePoint i t)=(sourceArc i t).2.2) :
    sourceLocal=RelativeHeightLift.graph f sourceProjection := by
  ext p; constructor
  · rintro ⟨⟨i,t⟩,rfl⟩
    refine ⟨_,⟨(i,t),rfl⟩,?_⟩
    dsimp only
    rw [hf]
    rfl
  · rintro ⟨_,⟨⟨i,t⟩,rfl⟩,rfl⟩
    exact ⟨(i,t),by dsimp only; rw [hf]; rfl⟩

theorem target_graph (f : R2 → ℝ) (hf : ∀ i : J,∀ t : Time,f (xy targetPoint i t)=(targetArc i t).2.2) :
    targetLocal=RelativeHeightLift.graph f targetProjection := by
  ext p; constructor
  · rintro ⟨⟨i,t⟩,rfl⟩
    refine ⟨_,⟨(i,t),rfl⟩,?_⟩
    dsimp only
    rw [hf]; rfl
  · rintro ⟨_,⟨⟨i,t⟩,rfl⟩,rfl⟩
    exact ⟨(i,t),by dsimp only; rw [hf]; rfl⟩

#print axioms edge_mem
#print axioms source_point
#print axioms target_point
#print axioms projection_compact
#print axioms source_height
#print axioms target_height
#print axioms source_graph
#print axioms target_graph
end KnotGeometry.BlueLocalArcPaths
