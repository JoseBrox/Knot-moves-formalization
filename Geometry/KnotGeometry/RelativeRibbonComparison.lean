import KnotGeometry.RelativeChartMotion

/-! Replace the comparison of two compact charts exactly, relative to
all boundary points and all existing marked graph values. No transverse
monotonicity or angular bijectivity of tube coordinates is required. -/
noncomputable section
namespace KnotGeometry.RelativeRibbonComparison
open Set RelativeChartMotion

variable {X K : Type*} [TopologicalSpace X] [T2Space X]
variable [TopologicalSpace K] [CompactSpace K]
variable (A B : Chart (X := X) (K := K)) (G : X ≃ₜ X)
variable (hrange : G '' image A=image B)

def normalized : K ≃ₜ K := (chartHomeo A).trans
  ((G.image (image A)).trans ((Homeomorph.setCongr hrange).trans (chartHomeo B).symm))

theorem normalized_value (q : K) : B.map (normalized A B G hrange q)=G (A.map q) := by
  let E := chartHomeo B
  have h := congrArg Subtype.val (E.apply_symm_apply ((Homeomorph.setCongr hrange) ((G.image (image A)) ((chartHomeo A) q))))
  exact h

include hrange in
/-- The whole-chart replacement retains the previous map on every
marked point in the target chart, and outside its open interior. -/
theorem comparison (hboundary : ∀ q,q∉B.inside → G (A.map q)=B.map q)
    (T : Set X) (hmark : ∀ q,B.map q∈T → G (A.map q)=B.map q) :
    ∃ H : X ≃ₜ X,
      (∀ q,H (A.map q)=B.map q) ∧
      (∀ p,G p∉interiorImage B → H p=G p) ∧
      (∀ p,G p∈T → H p=G p) := by
  let F := normalized A B G hrange
  have fix (q : K) (hq : G (A.map q)=B.map q) : F q=q := B.injective_map ((normalized_value A B G hrange q).trans hq)
  have hf : ∀ q,q∉B.inside → F q=q := fun q hq => fix q (hboundary q hq)
  let E := ambient B F.symm (inv_fixed B F hf)
  refine ⟨G.trans E,?_,?_,?_⟩
  · intro q
    change E (G (A.map q))=B.map q
    rw [← normalized_value A B G hrange q]
    change E (B.map (F q))=B.map q
    rw [ambient_on,F.symm_apply_apply]
  · intro p hp
    exact ambient_fixed B F.symm (inv_fixed B F hf) (G p) hp
  · intro p hp
    change E (G p)=G p
    by_cases h : G p∈image B
    · obtain ⟨q,hq⟩ := h
      rw [← hq,ambient_on]
      have hqT : B.map q∈T := hq ▸ hp
      have he := fix q (hmark q hqT)
      have he' : F.symm q=q := by apply F.injective; rw [F.apply_symm_apply,he]
      rw [he']
    · exact ambient_fixed B F.symm (inv_fixed B F hf) (G p) (fun ⟨q,_,hq⟩ => h ⟨q,hq⟩)

#print axioms normalized_value
#print axioms comparison
end KnotGeometry.RelativeRibbonComparison
