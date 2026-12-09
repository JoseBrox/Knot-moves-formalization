import KnotGeometry.PlanarMeshSubdividedBoundary
import Mathlib.Topology.TietzeExtension

/-! Piecewise affine scalar interpolation on an actual covered mesh.
It is independent of the incident face, since all faces use the
same barycentric domain. The full affine-edge value is certified. -/
noncomputable section
namespace KnotGeometry.MeshVertexHeight
open Set PlanarMeshGluing PlanarMeshSquare PlanarMeshArcTransport PlanarMeshSubdividedBoundary
open PolygonRealization PolygonCycle
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def value (h : V → ℝ) (w : V → ℝ) : ℝ := ∑ v,w v*h v

theorem value_continuous (h : V → ℝ) : Continuous (value h) :=
  continuous_finset_sum _ (fun v _ => (continuous_apply v).mul continuous_const)

theorem edge_value (h : V → ℝ) (a b : V) (t : ℝ) :
    value h (edgeWeights a b t)=(1-t)*h a+t*h b := by
  simp [value,edgeWeights,add_mul,Finset.sum_add_distrib,Finset.sum_ite_eq']

variable (L : ℝ) (fs : List (Face V)) (p : V → R2) (E : CoveredEmbedding L fs p)

def onSquare (h : V → ℝ) (q : square L) : ℝ := value h ((squareHomeo L fs p E).symm q).val

theorem onSquare_continuous (h : V → ℝ) : Continuous (onSquare L fs p E h) :=
  (value_continuous h).comp (continuous_subtype_val.comp (squareHomeo L fs p E).symm.continuous)

include E in
theorem interpolation (h : V → ℝ) : ∃ f : R2 → ℝ,Continuous f ∧
    ∀ a b : V,(∃ face∈fs,a∈vertices face ∧ b∈vertices face) → ∀ t : Time,
      f (mix (p a) (p b) t.val)=(1-t.val)*h a+t.val*h b := by
  have hclosed : IsClosed (square L) := isClosed_Icc.prod isClosed_Icc
  obtain ⟨f,hf⟩ := ContinuousMap.exists_restrict_eq hclosed ⟨_,onSquare_continuous L fs p E h⟩
  refine ⟨f,f.continuous,?_⟩
  intro a b hab t
  let w : domain fs := ⟨edgeWeights a b t.val,edge_domain fs a b t hab⟩
  let q := squareHomeo L fs p E w
  have hq : q.val=mix (p a) (p b) t.val := evaluate_edge p a b t.val
  rw [← hq]
  have he := congrArg (fun g : C(↑(square L),ℝ) => g q) hf
  change f q.val=onSquare L fs p E h q at he
  rw [he]
  unfold onSquare q
  rw [Homeomorph.symm_apply_apply]
  exact edge_value h a b t.val

#print axioms edge_value
#print axioms interpolation
end KnotGeometry.MeshVertexHeight
