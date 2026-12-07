import KnotGeometry.BlueSlideCore

/-! Read the exact restored band-sum core as the union of the upper
preferred-parallel complement, the two full legs, and the unchanged
lower remainder. Both inclusions follow from the actual output map. -/
noncomputable section
namespace KnotGeometry.BlueSlideCoreUnion
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates CoreTubeFilling
open SlabMoves (Space)
open BlueActualDetour BlueRadialAdmissible BlueTwoStageMotion BlueSlideExterior BlueSlideCore
open BlueStagedTransport BlueFilledCollar BlueEnlargedUpper
open TwoStageDetour CompactDetourMotion ExteriorTubePullback
open BlueRoundCoordinates BlueReferenceSystem BluePreferredSystem
open scoped Topology
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

variable (E : Admissible) (R : Restriction E)
local instance : T2Space (X E) := ClosedSeam.filling_hausdorff (upper E.D)
local notation "L" => upper E.D

def firstLeg (v : Time) : Sphere3 := (bandExterior E ⟨(bottomPoint v).val,(bottomPoint v).property⟩).val
def secondLeg (v : Time) : Sphere3 := (bandExterior E ⟨(topPoint v).val,(topPoint v).property⟩).val
def remainderSet : Set Sphere3 := (fun v : Circle => (actual E.D).tube (.inr 1) (zeroDisk,v)) ''
  {v : Circle | retainedClass E.D (.inr 1) (by decide) (zeroDisk,v)∈remainder E}

theorem output_membership (x : Exterior L)
    (hx : StagedTubeSystem.outside L x∈(alternate (second E)∪legs (first E))∪remainder E) :
    x.val∈range (restoredLower E R) := by
  rw [← output_lower] at hx
  obtain ⟨w,hw⟩ := hx
  exact ⟨w,restored_outside E R w x hw⟩

theorem upper_arc_in_core (p : ↥AmbientDetour.otherEdges) :
    (collarExterior E p).val∈range (restoredLower E R) := by
  apply output_membership
  rw [← collar_surface]
  apply Or.inl ∘ Or.inl
  rw [← TwoStageDetour.other_eq]
  exact ⟨p,rfl⟩

theorem firstLeg_in_core (v : Time) : firstLeg E v∈range (restoredLower E R) := by
  apply output_membership E R (bandExterior E ⟨(bottomPoint v).val,(bottomPoint v).property⟩)
  rw [← band_surface E (bottomPoint v)]
  exact Or.inl (Or.inr (Or.inl ⟨v,rfl⟩))

theorem secondLeg_in_core (v : Time) : secondLeg E v∈range (restoredLower E R) := by
  apply output_membership E R (bandExterior E ⟨(topPoint v).val,(topPoint v).property⟩)
  rw [← band_surface E (topPoint v)]
  exact Or.inl (Or.inr (Or.inr ⟨v,rfl⟩))

theorem remainder_in_core (v : Circle) (hv : retainedClass E.D (.inr 1) (by decide) (zeroDisk,v)∈remainder E) :
    (actual E.D).tube (.inr 1) (zeroDisk,v)∈range (restoredLower E R) := by
  exact output_membership E R (retainedExterior E.D (.inr 1) (by decide) (zeroDisk,v)) (Or.inr hv)

/-- The inverse image of the four actual output pieces, without any
assumption that a planar splice represents the band sum. -/
theorem restored_core_union : range (restoredLower E R)=
    (range (fun p : ↥AmbientDetour.otherEdges => (collarExterior E p).val) ∪
      (range (firstLeg E) ∪ range (secondLeg E))) ∪ remainderSet E := by
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    have hm : (output E).tube ⟨.inr 1,by decide⟩ (zeroDisk,w)∈
        (alternate (second E)∪legs (first E))∪remainder E := by
      rw [← output_lower]
      exact ⟨w,rfl⟩
    rcases hm with (h|h)|h
    · rw [← TwoStageDetour.other_eq] at h
      obtain ⟨p,hp⟩ := h
      exact Or.inl (Or.inl ⟨p, (restored_outside E R w _ (hp.symm.trans (collar_surface E p))).symm⟩)
    · rcases h with ⟨v,hv⟩|⟨v,hv⟩
      · exact Or.inl (Or.inr (Or.inl ⟨v,(restored_outside E R w _ (hv.symm.trans (band_surface E (bottomPoint v)))).symm⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨v,(restored_outside E R w _ (hv.symm.trans (band_surface E (topPoint v)))).symm⟩))
    · obtain ⟨v,hv⟩ := h.1
      refine Or.inr ⟨v,?_,(restored_outside E R w (retainedExterior E.D (.inr 1) (by decide) (zeroDisk,v)) hv.symm).symm⟩
      change retainedClass E.D (.inr 1) (by decide) (zeroDisk,v)=(output E).tube ⟨.inr 1,by decide⟩ (zeroDisk,w) at hv
      change retainedClass E.D (.inr 1) (by decide) (zeroDisk,v)∈remainder E
      rw [hv]
      exact h
  · rintro ((⟨p,rfl⟩|(⟨v,rfl⟩|⟨v,rfl⟩))|⟨v,hv,rfl⟩)
    · exact upper_arc_in_core E R p
    · exact firstLeg_in_core E R v
    · exact secondLeg_in_core E R v
    · exact remainder_in_core E R v hv

#print axioms output_membership
#print axioms restored_core_union
end KnotGeometry.BlueSlideCoreUnion
