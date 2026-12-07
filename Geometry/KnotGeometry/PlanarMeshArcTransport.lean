import KnotGeometry.PlanarMeshGluing
import KnotGeometry.MarkedPolygonParameters

/-! Read the affine map on an actual mesh edge and identify it with a
subinterval of a marked polygon parametrization. The two lemmas use
whole real intervals, not a finite test of samples. -/
noncomputable section
namespace KnotGeometry.PlanarMeshArcTransport
open Set PlanarMeshGluing PolygonCycle PolygonRealization
open MarkedCircleSubdivision MarkedPolygonParameters
open scoped BigOperators
set_option maxHeartbeats 1500000

variable {V : Type*} [Fintype V] [DecidableEq V]

def edgeWeights (a b : V) (t : ℝ) (v : V) : ℝ :=
  (if v=a then 1-t else 0)+(if v=b then t else 0)

def mix (a b : R2) (t : ℝ) : R2 := (1-t) • a+t • b

theorem edgeWeights_mem (a b : V) (t : Time) (f : Face V) (ha : a∈vertices f) (hb : b∈vertices f) :
    edgeWeights a b t.val∈faceDomain (vertices f) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro v
    unfold edgeWeights
    split <;> split <;> linarith [t.property.1,t.property.2]
  · simp [edgeWeights,Finset.sum_add_distrib]
  · intro v hv
    have hna : v≠a := fun h => hv (h.symm ▸ ha)
    have hnb : v≠b := fun h => hv (h.symm ▸ hb)
    simp [edgeWeights,hna,hnb]

theorem evaluate_edge (p : V → R2) (a b : V) (t : ℝ) :
    evaluate p (edgeWeights a b t)=mix (p a) (p b) t := by
  simp [evaluate,edgeWeights,mix,add_smul,Finset.sum_add_distrib,Finset.sum_ite_eq']

theorem edge_domain (fs : List (Face V)) (a b : V) (t : Time)
    (h : ∃ f∈fs,a∈vertices f ∧ b∈vertices f) : edgeWeights a b t.val∈domain fs := by
  obtain ⟨f,hf,ha,hb⟩ := h
  exact mem_iUnion.mpr ⟨f,mem_iUnion.mpr ⟨hf,edgeWeights_mem a b t f ha hb⟩⟩

/-- The mesh homeomorphism acts affinely on every labelled edge. -/
theorem ambient_affine_edges (L : ℝ) (hL : 0<L) (fs : List (Face V)) (p q : V → R2)
    (E : SquareEmbedding L fs p) (F : SquareEmbedding L fs q)
    (hfixed : ∀ v,p v∉PlanarMeshSquare.openSquare L → q v=p v) :
    ∃ H : R2 ≃ₜ R2, (∀ x,x∉PlanarMeshSquare.openSquare L → H x=x) ∧
      ∀ a b : V, (∃ f∈fs,a∈vertices f ∧ b∈vertices f) → ∀ t : Time,
        H (mix (p a) (p b) t.val)=mix (q a) (q b) t.val := by
  obtain ⟨H,hH,he⟩ := ambient_exists L hL fs p q E F hfixed
  refine ⟨H,hH,?_⟩
  intro a b hab t
  let w : domain fs := ⟨edgeWeights a b t.val,edge_domain fs a b t hab⟩
  have hh := he w
  change H (evaluate p (edgeWeights a b t.val))=evaluate q (edgeWeights a b t.val) at hh
  rwa [evaluate_edge,evaluate_edge] at hh

/-- The marked time map agrees with the actual old polygon sample at
any real time, including the end of the last marked interval. -/
theorem reparam_sample_of_time {k n : ℕ} (T : Times k n) (i : Edge k) (t : Time) (j : Edge n) (u : Time)
    (h : value T i t=timeCoord j u) : reparam T (sample i t)=sample j u := by
  apply (ordinary n).injective
  change ordinary n ((ordinary n).symm (toTarget T (sample i t)))=ordinary n (sample j u)
  rw [Homeomorph.apply_symm_apply,toTarget_sample]
  change (↑(value T i t) : AddCircle (period n))=↑(timeCoord j u)
  rw [h]

def mixTime (a b t : Time) : Time := ⟨lerp a.val b.val t.val,by
  unfold lerp
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) a.property.1) (mul_nonneg t.property.1 b.property.1)
  · nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr a.property.2),mul_nonneg t.property.1 (sub_nonneg.mpr b.property.2)]⟩

theorem mark_mix {k n : ℕ} (T : Times k n) (i : Edge k) (a b t : Time) :
    value T i (mixTime a b t)=lerp (value T i a) (value T i b) t.val := by
  unfold value mixTime lerp
  ring

theorem time_mix {n : ℕ} (j : Edge n) (u v t : Time) :
    timeCoord j (mixTime u v t)=lerp (timeCoord j u) (timeCoord j v) t.val := by
  unfold timeCoord mixTime lerp
  ring

/-- The full marked subarc projects to the affine PolygonRealization.segment between the
actual endpoint projections when both times lie on a single old edge. -/
theorem marked_arc {P : Polygon} {k : ℕ} (M : Marking P k) (i : Edge k) (j : Edge P.n)
    (a b u v : Time) (ha : value (times M) i a=timeCoord j u) (hb : value (times M) i b=timeCoord j v)
    (t : Time) :
    projection (polygonMap P (curve M (sample i (mixTime a b t))))=
      mix (projection (polygonMap P (sample j u))) (projection (polygonMap P (sample j v))) t.val := by
  have h : value (times M) i (mixTime a b t)=timeCoord j (mixTime u v t) := by
    rw [mark_mix,time_mix,ha,hb]
  change projection (polygonMap P (reparam (times M) (sample i (mixTime a b t))))=_
  rw [reparam_sample_of_time _ _ _ _ _ h]
  change projection (PolygonRealization.segment (P.at j) (P.at (next j)) (mixTime u v t))=
    mix (projection (PolygonRealization.segment (P.at j) (P.at (next j)) u)) (projection (PolygonRealization.segment (P.at j) (P.at (next j)) v)) t.val
  apply Prod.ext <;> simp [projection,PolygonRealization.segment,mix,mixTime,lerp,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

#print axioms edgeWeights_mem
#print axioms evaluate_edge
#print axioms ambient_affine_edges
#print axioms reparam_sample_of_time
#print axioms marked_arc
end KnotGeometry.PlanarMeshArcTransport
