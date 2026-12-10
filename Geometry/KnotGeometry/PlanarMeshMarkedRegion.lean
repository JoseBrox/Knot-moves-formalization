import KnotGeometry.PlanarMeshArcTransport

/-! Read exact regions and affine coordinates from a labelled submesh.
Vertex checks are sufficient on entire faces, not only their vertices. -/
noncomputable section
namespace KnotGeometry.PlanarMeshMarkedRegion
open Set PlanarMeshGluing PolygonRealization
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def region (fs : List (Face V)) (p : V → R2) : Set R2 := evaluate p '' domain fs

theorem domain_mono {fs gs : List (Face V)} (h : ∀ f∈fs,f∈gs) : domain fs⊆domain gs := by
  intro w hw
  obtain ⟨f,hf,hw⟩ := in_face fs ⟨w,hw⟩
  exact mem_iUnion.mpr ⟨f,mem_iUnion.mpr ⟨h f hf,hw⟩⟩

theorem region_image (fs gs : List (Face V)) (h : ∀ f∈fs,f∈gs) (p q : V → R2)
    (H : R2 → R2) (hH : ∀ w : domain gs,H (evaluate p w.val)=evaluate q w.val) :
    H '' region fs p=region fs q := by
  rw [region,region,image_image]
  apply image_congr
  intro w hw
  exact hH ⟨w,domain_mono h hw⟩

def affine (a b c : ℝ) (x : R2) := a*x.1+b*x.2+c

theorem affine_eval (p : V → R2) (a b c : ℝ) {s : Finset V} {w : V → ℝ}
    (hw : w∈faceDomain s) : ∑ v∈s,w v*affine a b c (p v)=affine a b c (evaluate p w) := by
  have hsum : ∑ v∈s,w v=1 := (sum_support hw.2).trans hw.1.2
  rw [← eval_support p hw.2]
  simp only [affine,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  calc
    _ = ∑ v∈s,(a*(w v*(p v).1)+b*(w v*(p v).2)+c*w v) := by
      apply Finset.sum_congr rfl
      intro v _; ring
    _ = _ := by simp only [Finset.sum_add_distrib,← Finset.mul_sum,hsum,mul_one]

theorem affine_region (fs gs : List (Face V)) (h : ∀ f∈fs,f∈gs) (p q : V → R2)
    (H : R2 → R2) (hH : ∀ w : domain gs,H (evaluate p w.val)=evaluate q w.val)
    (a b c d e k : ℝ) (hv : ∀ f∈fs,∀ v∈vertices f,affine a b c (p v)=affine d e k (q v)) :
    ∀ x∈region fs p,affine a b c x=affine d e k (H x) := by
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨f,hf,hface⟩ := in_face fs ⟨w,hw⟩
  rw [hH ⟨w,domain_mono h hw⟩,← affine_eval p a b c hface,← affine_eval q d e k hface]
  apply Finset.sum_congr rfl
  intro v hm
  rw [hv f hf v hm]

#print axioms domain_mono
#print axioms region_image
#print axioms affine_eval
#print axioms affine_region
end KnotGeometry.PlanarMeshMarkedRegion
