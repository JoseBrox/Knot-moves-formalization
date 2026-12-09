import KnotGeometry.VerticalHeightShear
import KnotGeometry.BlueSpliceHeightComparison

/-! Lift a planar comparison of compact local graphs to a spatial
comparison relative to the entire complement of an open region.
No assertion of constant height difference at remote crossings is
needed: every point above the complement is fixed. -/
noncomputable section
namespace KnotGeometry.RelativeHeightLift
open Set PolygonRealization VerticalHeightShear
open BlueSpliceHeightComparison (productCoordinates)

/-- Relative Tietze extension: prescribe a continuous height change
on a closed graph and zero on the exterior, with exact agreement on
their intersection. -/
theorem extend_zero (K O : Set R2) (hK : IsClosed K) (hO : IsOpen O)
    (d : R2 → ℝ) (hd : Continuous d) (hz : ∀ p∈K, p∉O → d p=0) :
    ∃ D : R2 → ℝ, Continuous D ∧ (∀ p∈K,D p=d p) ∧ (∀ p∉O,D p=0) := by
  classical
  let f : R2 → ℝ := K.piecewise d (fun _ => 0)
  have h₁ : ContinuousOn f K := hd.continuousOn.congr (fun p hp => piecewise_eq_of_mem _ _ _ hp)
  have h₂ : ContinuousOn f Oᶜ := continuous_const.continuousOn.congr (by
    intro p hp
    by_cases h : p∈K
    · rw [show f p=d p from piecewise_eq_of_mem _ _ _ h,hz p h hp]
    · exact piecewise_eq_of_not_mem _ _ _ h)
  have hf : ContinuousOn f (K∪Oᶜ) := h₁.union_isClosed hK hO.isClosed_compl h₂
  obtain ⟨D,hD⟩ := ContinuousMap.exists_restrict_eq (hK.union hO.isClosed_compl) ⟨_,hf.restrict⟩
  refine ⟨D,D.continuous,?_,?_⟩
  · intro p hp
    have he := congrArg (fun g : C(↑(K∪Oᶜ),ℝ) => g ⟨p,Or.inl hp⟩) hD
    change D p=f p at he
    exact he.trans (piecewise_eq_of_mem _ _ _ hp)
  · intro p hp
    have he := congrArg (fun g : C(↑(K∪Oᶜ),ℝ) => g ⟨p,Or.inr hp⟩) hD
    change D p=f p at he
    rw [he]
    by_cases h : p∈K
    · rw [show f p=d p from piecewise_eq_of_mem _ _ _ h,hz p h hp]
    · exact piecewise_eq_of_not_mem _ _ _ h

def graph (h : R2 → ℝ) (K : Set R2) : Set R3 := (fun p : R2 => (p.1,p.2,h p)) '' K

/-- Arbitrary continuous height functions over the two local graphs.
The resulting ambient comparison fixes every spatial point above the
complement of O, not only the retained link. -/
theorem ambient (K O : Set R2) (hK : IsClosed K) (hO : IsOpen O)
    (H : R2 ≃ₜ R2) (hH : ∀ p∉O,H p=p) (f g : R2 → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ p∈K,p∉O → g (H p)=f p) :
    ∃ F : R3 ≃ₜ R3, (∀ p,projection p∉O → F p=p) ∧
      F '' graph f K=graph g (H '' K) := by
  obtain ⟨D,hD,hDK,hDoff⟩ := extend_zero K O hK hO (fun p => g (H p)-f p)
    ((hg.comp H.continuous).sub hf) (fun p hp h => sub_eq_zero.mpr (hfg p hp h))
  let F := productCoordinates.trans ((shear D hD).trans ((H.prodCongr (Homeomorph.refl ℝ)).trans productCoordinates.symm))
  have hval (p : R3) : F p=((H (projection p)).1,(H (projection p)).2,p.2.2+D (projection p)) := rfl
  refine ⟨F,?_,?_⟩
  · intro p hp
    rw [hval,hH _ hp,hDoff _ hp,add_zero]
    rfl
  · ext p
    constructor
    · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
      refine ⟨H q,⟨q,hq,rfl⟩,?_⟩
      rw [hval]
      change ((H q).1,(H q).2,g (H q))=((H q).1,(H q).2,f q+D q)
      rw [hDK _ hq]
      congr 1; ring
    · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
      refine ⟨_,⟨q,hq,rfl⟩,?_⟩
      rw [hval]
      change ((H q).1,(H q).2,f q+D q)=((H q).1,(H q).2,g (H q))
      rw [hDK _ hq]
      congr 1; ring

#print axioms extend_zero
#print axioms ambient
end KnotGeometry.RelativeHeightLift
