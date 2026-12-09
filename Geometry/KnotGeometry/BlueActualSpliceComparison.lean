import KnotGeometry.BlueTargetExhaustion

/-! Compose the full source and target exhaustion theorems with the
relative spatial mesh comparison. The ambient map relates the actual
separated survivor to the independently defined splice, component by
component, and fixes the entire exterior before height doubling. -/
noncomputable section
namespace KnotGeometry.BlueActualSpliceComparison
open Set PolygonCycle PolygonRealization
open BlueLocalMeshAmbient BlueLocalArcPaths BlueLocalArcAmbient BlueExteriorEdges
open BlueSeparatedCore BlueSourceExhaustion BlueTargetExhaustion BlueSpliceData
open BlueSpliceHeightComparison (productCoordinates halfHeight)
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

abbrev black : Component splice := ⟨0,by decide +kernel⟩
abbrev red : Component splice := ⟨1,by decide +kernel⟩

theorem image_fixed (F : R3 ≃ₜ R3) (S : Set R3) (h : ∀ p∈S,F p=p) : F '' S=S := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩; rwa [h q hq]
  · intro hp; exact ⟨p,hp,h p hp⟩

theorem relative_comparison : ∃ F : R3 ≃ₜ R3,
    (∀ p,projection p∉boxInterior → F p=p) ∧
    F '' physicalBlack=half '' component splice black ∧
    F '' original 2=half '' component splice red := by
  obtain ⟨F,hF,h⟩ := spatial_paths
  have hb : F '' geom blackOuter=geom blackOuter := image_fixed F _ (fun p hp => hF p (black_off p hp))
  have hr : F '' geom redOuter=geom redOuter := image_fixed F _ (fun p hp => hF p (red_off p hp))
  refine ⟨F,hF,?_,?_⟩
  · rw [black_exhaustion,Set.image_union,hb,h,target_black]
  · rw [red_exhaustion,hr,target_red]

def halve : R3 ≃ₜ R3 := productCoordinates.trans
  (((Homeomorph.refl R2).prodCongr halfHeight).trans productCoordinates.symm)

theorem halve_value (p : R3) : halve p=half p := rfl

theorem undo_half (S : Set R3) : halve.symm '' (half '' S)=S := by
  rw [Set.image_image]
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    change halve.symm (half q)∈S
    rwa [← halve_value,Homeomorph.symm_apply_apply]
  · intro hp; exact ⟨p,hp,halve.symm_apply_apply p⟩

/-- Actual spatial equivalence of both complete components. -/
theorem spatial_comparison : ∃ H : R3 ≃ₜ R3,
    H '' physicalBlack=component splice black ∧ H '' original 2=component splice red := by
  obtain ⟨F,_,hb,hr⟩ := relative_comparison
  refine ⟨F.trans halve.symm,?_,?_⟩
  · change (halve.symm ∘ F) '' physicalBlack=_
    rw [show (halve.symm ∘ F) '' physicalBlack=halve.symm '' (F '' physicalBlack) from (Set.image_image (halve.symm : R3 → R3) (F : R3 → R3) physicalBlack).symm,hb,undo_half]
  · change (halve.symm ∘ F) '' original 2=_
    rw [show (halve.symm ∘ F) '' original 2=halve.symm '' (F '' original 2) from (Set.image_image (halve.symm : R3 → R3) (F : R3 → R3) (original 2)).symm,hr,undo_half]

#print axioms relative_comparison
#print axioms undo_half
#print axioms spatial_comparison
end KnotGeometry.BlueActualSpliceComparison
