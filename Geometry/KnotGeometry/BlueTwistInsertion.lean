import KnotGeometry.BlueTwistProduct

/-! Simultaneous fixed-collar braid insertion commutes with the compatible
ambient charts. This is a core-set comparison, not a surgery comparison. -/
noncomputable section
namespace KnotGeometry.BlueTwistInsertion
open Set PolygonCycle PolygonRealization Figure2Realizations
open BlueTwistBox BlueTwistSlotMarks BlueSourceExhaustion BlueSeparatedCore
open GeometricBraid GeometricBraidBox BlueTwistProduct

def braided (m : ℤ) : Set R3 := range (fun q : Lane × Time => boxStrand m q.1 q.2.val)

def inserted (C : R3 ≃ₜ R3) (S : Set R3) (m : ℤ) : Set R3 :=
  (S \ C ⁻¹' modelBox) ∪ C.symm '' braided m

theorem braided_inside (m : ℤ) : braided m ⊆ modelBox := by
  rintro _ ⟨⟨i,t⟩,rfl⟩
  exact (braid_in_box m i t).1

/-- The same replacement is equivariant for any compatible charts. -/
theorem inserted_image (A B G : R3 ≃ₜ R3) (h : ∀ p,B (G p)=A p)
    (S : Set R3) (m : ℤ) : G '' inserted A S m=inserted B (G '' S) m := by
  have hbox : G '' (A ⁻¹' modelBox)=B ⁻¹' modelBox := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      simpa only [mem_preimage,h] using hq
    · intro hp
      refine ⟨G.symm p,?_,G.apply_symm_apply p⟩
      simpa only [mem_preimage,← h (G.symm p),G.apply_symm_apply] using hp
  have hc : (fun x => G (A.symm x))=B.symm := by
    funext p
    apply B.injective
    change B (G (A.symm p))=B (B.symm p)
    rw [h,A.apply_symm_apply,B.apply_symm_apply]
  unfold inserted
  rw [image_union,image_diff G.injective,hbox,image_image,hc]

/-- In particular, one ambient homeomorphism compares the two replaced
core sets for every integer, with the original chart compatibility. -/
theorem compatible_insertions (H : R3 ≃ₜ R3)
    (hH : ∀ x : BlueSpliceGraphMatching.K,H (linkMap BlueSpliceData.splice (BlueSpliceGraphMatching.A x))=
      linkMap panelB (BlueSpliceGraphMatching.B x)) :
    ∃ G : R3 ≃ₜ R3,∃ B : R3 ≃ₜ R3,
      (∀ p,B (G p)=chart p) ∧
      B '' (component panelB ⟨0,by decide +kernel⟩ ∪ component panelB ⟨1,by decide +kernel⟩) ∩ modelBox=straight ∧
      ∀ m : ℤ,G '' inserted chart allSource m=
        inserted B (component panelB ⟨0,by decide +kernel⟩ ∪ component panelB ⟨1,by decide +kernel⟩) m := by
  obtain ⟨G,B,hb,hr,he,hbox,_⟩ := compatible_boxes H hH
  refine ⟨G,B,he,hbox,fun m => ?_⟩
  rw [inserted_image chart B G he,allSource,image_union,hb,hr]

#print axioms braided_inside
#print axioms inserted_image
#print axioms compatible_insertions
end KnotGeometry.BlueTwistInsertion
