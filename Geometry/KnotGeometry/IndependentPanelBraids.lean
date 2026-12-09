import KnotGeometry.IndependentBraidEmbedding

/-! Independent all-integer embedded A and B cores in their physical
coordinates, including their original complementary arcs. -/
noncomputable section
namespace KnotGeometry.IndependentPanelBraids
open Set PolygonRealization PolygonCycle SmoothThreeLane Figure2Realizations
open IndependentBraidEmbedding BlueGlobalSmoothBoxes GeometricBraid GeometricBraidBox
open BlueTwistProduct (straight)
open BlueTwistInsertion (braided)

theorem normalized_exact (C : R3 ≃ₜ R3) (S : Set R3)
    (h : S∩C '' box=C '' straight) : C.symm '' S ∩ box=straight := by
  apply Set.Subset.antisymm
  · rintro p ⟨⟨q,hq,rfl⟩,hb⟩
    have he : q∈S ∩ C '' box := ⟨hq,⟨C.symm q,hb,C.apply_symm_apply q⟩⟩
    rw [h] at he
    obtain ⟨r,hr,hrq⟩ := he
    rw [← hrq,C.symm_apply_apply]; exact hr
  · intro p hp
    have hc : C p∈S∩C '' box := by rw [h]; exact ⟨p,hp,rfl⟩
    exact ⟨⟨C p,hc.1,C.symm_apply_apply p⟩,BlueSmoothBoxes.straight_box hp⟩

theorem physical_embedding (C : R3 ≃ₜ R3) (S : Set R3) (hc : IsCompact S)
    (h : S∩C '' box=C '' straight) (m : ℤ) :
    ∃ f : ↥(C.symm '' S) → R3, Topology.IsClosedEmbedding f ∧
      range f=(S\(C '' box))∪C '' braided m := by
  let e := replace (C.symm '' S) (normalized_exact C S h) m
  letI : CompactSpace ↥(C.symm '' S) := isCompact_iff_compactSpace.mp (hc.image C.symm.continuous)
  refine ⟨C ∘ e,(C.continuous.comp (replace_continuous _ _ _)).isClosedEmbedding (C.injective.comp (replace_injective _ _ _)),?_⟩
  rw [range_comp,show range e=(C.symm '' S\box)∪braided m from replace_range _ _ _,image_union,image_diff C.injective,image_image]
  simp only [Function.comp_def,C.apply_symm_apply,image_id']

theorem B_range : IndependentBStrip.allB=range (linkMap panelB) := by
  ext p; constructor
  · rintro (⟨q,rfl⟩|⟨q,rfl⟩) <;> exact ⟨⟨_,q⟩,rfl⟩
  · rintro ⟨⟨i,q⟩,rfl⟩
    fin_cases i
    · exact Or.inl ⟨q,rfl⟩
    · exact Or.inr ⟨q,rfl⟩

theorem A_embedding (m : ℤ) : ∃ f : ↥(globalA.symm '' range (linkMap panelA)) → R3,
    Topology.IsClosedEmbedding f ∧ range f=(range (linkMap panelA)\(BlueSmoothBoxes.A '' box))∪BlueSmoothBoxes.A '' braided m := by
  have hb := globalA_image box_germ
  have hs := globalA_image (BlueSmoothBoxes.straight_box.trans box_germ)
  have he := physical_embedding globalA (range (linkMap panelA)) (isCompact_range (continuous_linkMap panelA))
    (by rw [hb,hs]; exact BlueSmoothBoxes.A_original_exact) m
  have hm : braided m⊆box := by rintro _ ⟨q,rfl⟩; exact braid_inside m q.1 q.2
  simpa only [hb,globalA_image (hm.trans box_germ)] using he

theorem B_embedding (m : ℤ) : ∃ f : ↥(globalB.symm '' range (linkMap panelB)) → R3,
    Topology.IsClosedEmbedding f ∧ range f=(range (linkMap panelB)\(BlueSmoothBoxes.B '' box))∪BlueSmoothBoxes.B '' braided m := by
  have hb := globalB_image box_germ
  have hs := globalB_image (BlueSmoothBoxes.straight_box.trans box_germ)
  have he := physical_embedding globalB (range (linkMap panelB)) (isCompact_range (continuous_linkMap panelB))
    (by rw [hb,hs,← B_range]; exact BlueSmoothBoxes.B_exact) m
  have hm : braided m⊆box := by rintro _ ⟨q,rfl⟩; exact braid_inside m q.1 q.2
  simpa only [hb,globalB_image (hm.trans box_germ)] using he

#print axioms normalized_exact
#print axioms physical_embedding
#print axioms B_range
#print axioms A_embedding
#print axioms B_embedding
end KnotGeometry.IndependentPanelBraids
