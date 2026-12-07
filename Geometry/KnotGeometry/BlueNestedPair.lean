import KnotGeometry.BlueProtectedCompression
import KnotGeometry.EmbeddedMeridianCancellation

/-! Actual nested upper/blue framed system. The upper tube is radially
restricted and remains literally concentric in the original preferred
upper torus; the entire transported blue tube lies in its interior.
Neither of the retained tubes is changed. -/
noncomputable section
namespace KnotGeometry.BlueNestedPair
open Set FramedTubes FramingCoordinates StereographicExterior PolygonCycle
open BlueRoundCoordinates BlueSlideDisk BlueSlideExterior BlueRadialAdmissible BlueDiskNeighborhood
open BlueProtectedCompression CoreTubeFilling ExteriorTubePullback FramedTubeRestrictionAt
open scoped Topology
set_option maxHeartbeats 2000000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

variable {E : Admissible} {R : Restriction E} (C : ClearSystem E R)

def Q : FramedTubes Sphere3 Unit := BluePreferredSystem.single C.L BlueDiskNeighborhood.upperIndex

def V : Set Sphere3 := C.L.tube BlueDiskNeighborhood.upperIndex '' tubeInterior

theorem V_open : IsOpen (V C) := C.L.interior_open _

theorem puncture_interior : sphereEmbed (blueDiskPoint 0,0)∈V C := by
  refine ⟨(zeroDisk,BlueParallelBand.longitude middleTime),?_,puncture_value C⟩
  change ‖zeroDisk.val‖<1
  norm_num [zeroDisk,diskOf]

structure Nested where
  L : FramedTubes Sphere3 Ind
  r : ℝ
  pos : 0<r
  lt_one : r<1
  upper_concentric : ∀ t : Torus,L.tube BlueDiskNeighborhood.upperIndex t=(Q C).tube () (coreMap r pos lt_one t)
  blue_inside : ∀ t : Torus,L.tube BlueDiskNeighborhood.blueIndex t∈V C
  lower_exact : ∀ t : Torus,L.tube BlueDiskNeighborhood.lowerIndex t=C.L.tube BlueDiskNeighborhood.lowerIndex t
  red_exact : ∀ t : Torus,L.tube BlueDiskNeighborhood.redIndex t=C.L.tube BlueDiskNeighborhood.redIndex t
  filling : Filled (BlueActualDetour.actual E.D) ≃ₜ Filled L

/-- Genuine full-tube nesting, preserving the original simultaneous
surgery, not merely an isotopy of unframed cores. -/
theorem nested_exists : Nonempty (Nested C) := by
  obtain ⟨H,U,hU,hl,hr,hu,hfixed,hcompress⟩ := relative_open_fixed C (V_open C) (puncture_interior C)
  obtain ⟨r,hpos,hlt,hfit⟩ := restrict_core (C.L.tube BlueDiskNeighborhood.upperIndex)
    (C.L.continuous_tube _) U hU hu
  let A := restrictAt C.L BlueDiskNeighborhood.upperIndex r hpos hlt
  have hb (w : Circle) : H (A.tube BlueDiskNeighborhood.blueIndex (zeroDisk,w))∈V C := by
    change H ((restrictAt C.L BlueDiskNeighborhood.upperIndex r hpos hlt).tube BlueDiskNeighborhood.blueIndex (zeroDisk,w))∈V C
    rw [other _ _ _ _ _ _ (by decide : BlueDiskNeighborhood.blueIndex≠BlueDiskNeighborhood.upperIndex)]
    exact hcompress ⟨_,blue_core_disk C w,rfl⟩
  obtain ⟨s,hs,hs',hbfit⟩ := restrict_core (H ∘ A.tube BlueDiskNeighborhood.blueIndex)
    (H.continuous.comp (A.continuous_tube _)) (V C) (V_open C) hb
  let B := restrictAt A BlueDiskNeighborhood.blueIndex s hs hs'
  let L := B.push H
  refine ⟨⟨L,r,hpos,hlt,?_,?_,?_,?_,C.filling.trans ((FramedTubeRestrictionAt.filling C.L BlueDiskNeighborhood.upperIndex r hpos hlt).symm.trans
    ((FramedTubeRestrictionAt.filling A BlueDiskNeighborhood.blueIndex s hs hs').symm.trans (B.filledPush H)))⟩⟩
  · intro t
    change H (B.tube BlueDiskNeighborhood.upperIndex t)=C.L.tube BlueDiskNeighborhood.upperIndex (coreMap r hpos hlt t)
    change H ((restrictAt A BlueDiskNeighborhood.blueIndex s hs hs').tube BlueDiskNeighborhood.upperIndex t)=_
    rw [other _ _ _ _ _ _ (by decide : BlueDiskNeighborhood.upperIndex≠BlueDiskNeighborhood.blueIndex)]
    change H ((restrictAt C.L BlueDiskNeighborhood.upperIndex r hpos hlt).tube BlueDiskNeighborhood.upperIndex t)=_
    rw [chosen,hfixed _ (hfit t)]
  · intro t
    change H ((restrictAt A BlueDiskNeighborhood.blueIndex s hs hs').tube BlueDiskNeighborhood.blueIndex t)∈V C
    rw [chosen]
    exact hbfit t
  · intro t
    change H ((restrictAt A BlueDiskNeighborhood.blueIndex s hs hs').tube BlueDiskNeighborhood.lowerIndex t)=C.L.tube BlueDiskNeighborhood.lowerIndex t
    rw [other _ _ _ _ _ _ (by decide : BlueDiskNeighborhood.lowerIndex≠BlueDiskNeighborhood.blueIndex)]
    change H ((restrictAt C.L BlueDiskNeighborhood.upperIndex r hpos hlt).tube BlueDiskNeighborhood.lowerIndex t)=_
    rw [other _ _ _ _ _ _ (by decide : BlueDiskNeighborhood.lowerIndex≠BlueDiskNeighborhood.upperIndex),hfixed _ (hl t)]
  · intro t
    change H ((restrictAt A BlueDiskNeighborhood.blueIndex s hs hs').tube BlueDiskNeighborhood.redIndex t)=C.L.tube BlueDiskNeighborhood.redIndex t
    rw [other _ _ _ _ _ _ (by decide : BlueDiskNeighborhood.redIndex≠BlueDiskNeighborhood.blueIndex)]
    change H ((restrictAt C.L BlueDiskNeighborhood.upperIndex r hpos hlt).tube BlueDiskNeighborhood.redIndex t)=_
    rw [other _ _ _ _ _ _ (by decide : BlueDiskNeighborhood.redIndex≠BlueDiskNeighborhood.upperIndex),hfixed _ (hr t)]

variable (N : Nested C)

theorem retained_avoids (j : Ind) (hj : j=BlueDiskNeighborhood.lowerIndex ∨ j=BlueDiskNeighborhood.redIndex) (t u : Torus) :
    (Q C).tube () t≠N.L.tube j u := by
  rcases hj with rfl|rfl
  · rw [N.lower_exact]
    intro h
    exact (by decide : BlueDiskNeighborhood.upperIndex≠BlueDiskNeighborhood.lowerIndex) (C.L.component_of_eq h)
  · rw [N.red_exact]
    intro h
    exact (by decide : BlueDiskNeighborhood.upperIndex≠BlueDiskNeighborhood.redIndex) (C.L.component_of_eq h)

#print axioms Q
#print axioms puncture_interior
#print axioms nested_exists
#print axioms retained_avoids
end KnotGeometry.BlueNestedPair
