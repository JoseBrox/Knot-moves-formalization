import KnotGeometry.PlanarMeshSubdividedBoundary
import KnotGeometry.PlanarMeshIntegerCertificate

/-! A local square certificate with a labelled, possibly subdivided
boundary. The integer hierarchy certifies the actual embedding;
coverage uses the degree of that very boundary. -/
noncomputable section
namespace KnotGeometry.PlanarMeshLocalCertificate
open Set PlanarMeshGluing PlanarMeshInteger PlanarMeshIntegerCertificate
open PlanarMeshSubdividedBoundary
set_option maxHeartbeats 1500000

variable {V : Type*} [Fintype V] [DecidableEq V]

def realPoint (d : ℤ) (p : V → ZPoint) : V → PlanarMeshCover.Point := PlanarMeshRational.realPoint ∘ actualPoint d p

theorem covered (L d : ℤ) (hL : 0<L) (hd : 0<d) (p : V → ZPoint)
    (fs : List (Face V)) (bd : List (V×V)) (t : PlanarMeshInteger.Tree V)
    (hperm : t.faces.Perm fs) (hsep : Separated p t)
    (hdet : ∀ f∈fs,PlanarMeshRational.determinant (p f.1) (p f.2.1) (p f.2.2)≠0)
    (hbound : ∀ v,0≤(p v).1 ∧ (p v).1≤L*d ∧ 0≤(p v).2 ∧ (p v).2≤L*d)
    (hbal : EdgeBalance (labelMeshEdges fs) bd)
    (hdeg : ∀ x∈PlanarMeshSquare.openSquare (L:ℝ),
      (((bd.map (edgeMap (realPoint d p))).map (PlanarMeshCover.angle x)).sum)≠0) :
    CoveredEmbedding (L:ℝ) fs (realPoint d p) := by
  have hdq : (0:ℚ)<d := by exact_mod_cast hd
  have hs := separation_of_tree d hd.ne' p fs t hperm hsep
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro f hf
    apply PlanarMeshRational.independent_det
    change PlanarMeshRational.determinant (PlanarMeshRational.realPoint (unscale d (p f.1)))
      (PlanarMeshRational.realPoint (unscale d (p f.2.1)))
      (PlanarMeshRational.realPoint (unscale d (p f.2.2)))≠0
    rw [PlanarMeshRational.determinant_cast,det_unscale d hd.ne']
    have hn : (↑(PlanarMeshRational.determinant (p f.1) (p f.2.1) (p f.2.2)) : ℚ)≠0 := by exact_mod_cast hdet f hf
    exact_mod_cast div_ne_zero hn (pow_ne_zero 2 hdq.ne')
  · intro f hf g hg hn
    obtain ⟨l,hl⟩ := hs f hf g hg hn
    exact PlanarMeshRational.separator_of_valid _ _ _ l hl
  · intro v
    obtain ⟨a,b,c,e⟩ := hbound v
    simp only [PlanarMeshSquare.square,Set.mem_prod,Set.mem_Icc,realPoint,Function.comp_apply,actualPoint,unscale,PlanarMeshRational.realPoint]
    have h₁ : 0≤((p v).1:ℚ)/(d:ℚ) := div_nonneg (by exact_mod_cast a) hdq.le
    have h₂ : ((p v).1:ℚ)/(d:ℚ)≤(L:ℚ) := (div_le_iff₀ hdq).mpr (by exact_mod_cast b)
    have h₃ : 0≤((p v).2:ℚ)/(d:ℚ) := div_nonneg (by exact_mod_cast c) hdq.le
    have h₄ : ((p v).2:ℚ)/(d:ℚ)≤(L:ℚ) := (div_le_iff₀ hdq).mpr (by exact_mod_cast e)
    exact ⟨⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩,⟨by exact_mod_cast h₃,by exact_mod_cast h₄⟩⟩
  · exact closed_cover_of_degree (L:ℝ) (by exact_mod_cast hL) _ _ (balance_of_labels _ _ _ hbal) hdeg

#print axioms covered
end KnotGeometry.PlanarMeshLocalCertificate
