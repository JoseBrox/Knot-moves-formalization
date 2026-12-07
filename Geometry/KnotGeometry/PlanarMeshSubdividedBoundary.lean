import KnotGeometry.PlanarMeshRational
import KnotGeometry.PlanarMeshArcTransport

/-! Allow boundary vertices on the sides of the square. Subdividing a
straight boundary edge does not change its circulation about an
interior puncture, by the zero circulation of a degenerate triangle.
Consequently local constrained meshes need not triangulate the rest
of a large diagram in order to fix the outside of their own box. -/
noncomputable section
namespace KnotGeometry.PlanarMeshSubdividedBoundary
open Set PlanarMeshCover PlanarMeshSquare PlanarMeshGluing
open scoped Topology
set_option maxHeartbeats 1500000

theorem angle_split (p a b c : Point) (hb : b∈segment ℝ a c) (hp : p∉segment ℝ a c) :
    angle p (a,b)+angle p (b,c)=angle p (a,c) := by
  have hsub : hull (a,b,c)⊆segment ℝ a c := by
    apply convexHull_min _ (convex_segment (𝕜 := ℝ) a c)
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact left_mem_segment ℝ _ _
    · exact hb
    · exact right_mem_segment ℝ _ _
  have h := triangle_zero p (a,b,c) (fun h => hp (hsub h))
  change angle p (a,b)+(angle p (b,c)+(angle p (c,a)+0))=0 at h
  have hr := angle_reverse p (a,c)
  change angle p (c,a)= -angle p (a,c) at hr
  rw [hr] at h
  linarith

/-- Boundary subdivisions are supplied by an exact directed edge list;
only its nonzero interior circulation is needed for closed coverage. -/
theorem closed_cover_of_degree (L : ℝ) (hL : 0<L) (ts : List Triangle) (bd : List Edge)
    (hbal : balanced ts bd) (hdeg : ∀ p∈openSquare L,(bd.map (angle p)).sum≠0) :
    square L⊆⋃ T ∈ ts,hull T := by
  classical
  let U := ⋃ T ∈ ts,hull T
  have hU : IsClosed U := by
    have he : U=⋃ T ∈ (ts.toFinset : Set Triangle),hull T := by simp [U]
    rw [he]
    exact ((ts.toFinset.finite_toSet).isCompact_biUnion (fun T _ => hull_compact T)).isClosed
  have hi : openSquare L⊆U := by
    intro p hp
    by_contra! hn
    exact hdeg p hp (boundary_zero_if_missed p ts bd hbal (fun T hT h => hn (mem_iUnion.mpr ⟨T,mem_iUnion.mpr ⟨hT,h⟩⟩)))
  have he : closure (openSquare L)=square L := by rw [openSquare,closure_prod_eq,closure_Ioo hL.ne,square]
  rw [← he]
  exact closure_minimal hi hU

variable {V : Type*} [Fintype V] [DecidableEq V]

structure CoveredEmbedding (L : ℝ) (fs : List (Face V)) (p : V → Point) : Prop where
  embedding : Embedding fs p
  inside : ∀ v,p v∈square L
  cover : square L⊆⋃ T ∈ fs.map (physicalTriangle p),hull T

theorem eval_onto (L : ℝ) (fs : List (Face V)) (p : V → Point) (E : CoveredEmbedding L fs p) :
    range (fun w : domain fs => evaluate p w.val)=square L := by
  apply Subset.antisymm
  · rintro _ ⟨w,rfl⟩; exact eval_in_square L p E.inside fs w
  · rw [range_hulls]
    exact E.cover

def squareHomeo (L : ℝ) (fs : List (Face V)) (p : V → Point) (E : CoveredEmbedding L fs p) : domain fs ≃ₜ square L := by
  letI : CompactSpace (domain fs) := isCompact_iff_compactSpace.mp (domain_compact fs)
  let F : domain fs → square L := fun w => ⟨evaluate p w.val,eval_in_square L p E.inside fs w⟩
  have hc : Continuous F := ((evaluate_continuous p).comp continuous_subtype_val).subtype_mk _
  have hbij : Function.Bijective F := by
    constructor
    · intro w z he
      exact evaluate_injective fs p E.embedding (congrArg Subtype.val he)
    · intro x
      have hx : x.val∈range (fun w : domain fs => evaluate p w.val) := by rw [eval_onto L fs p E]; exact x.property
      obtain ⟨w,hw⟩ := hx
      exact ⟨w,Subtype.ext hw⟩
  exact (Equiv.ofBijective F hbij).toHomeomorphOfContinuousClosed hc hc.isClosedMap

theorem boundary_agreement (L : ℝ) (fs : List (Face V)) (p q : V → Point)
    (E : CoveredEmbedding L fs p) (hfixed : ∀ v,p v∉openSquare L → q v=p v)
    (w : domain fs) (hb : evaluate p w.val∉openSquare L) : evaluate q w.val=evaluate p w.val := by
  obtain ⟨f,_,hw⟩ := in_face fs w
  unfold evaluate
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : w.val v=0
  · rw [h,zero_smul,zero_smul]
  · rw [hfixed v (boundary_weights L p E.inside w.val hw.1 hb (eval_in_square L p E.inside fs w) v h)]

theorem ambient_exists (L : ℝ) (fs : List (Face V)) (p q : V → Point)
    (E : CoveredEmbedding L fs p) (F : CoveredEmbedding L fs q)
    (hfixed : ∀ v,p v∉openSquare L → q v=p v) :
    ∃ H : Point ≃ₜ Point,(∀ x,x∉openSquare L → H x=x) ∧ ∀ w : domain fs,H (evaluate p w.val)=evaluate q w.val := by
  let A := squareHomeo L fs p E
  let B := squareHomeo L fs q F
  let G := A.symm.trans B
  have hG (x : square L) (hx : x∉(squareChart L).inside) : G x=x := by
    let w := A.symm x
    have he : evaluate p w.val=x.val := congrArg Subtype.val (A.apply_symm_apply x)
    apply Subtype.ext
    change evaluate q w.val=x.val
    rw [boundary_agreement L fs p q E hfixed w (by rw [he]; exact hx),he]
  let H := RelativeChartMotion.ambient (squareChart L) G hG
  refine ⟨H,?_,?_⟩
  · intro x hx
    apply RelativeChartMotion.ambient_fixed
    rintro ⟨v,hv,rfl⟩; exact hx hv
  · intro w
    change H ((squareChart L).map (A w))=evaluate q w.val
    rw [show H ((squareChart L).map (A w))=(squareChart L).map (G (A w)) from RelativeChartMotion.ambient_on _ _ _ _]
    change (B (A.symm (A w))).val=evaluate q w.val
    rw [Homeomorph.symm_apply_apply]
    rfl

theorem ambient_affine_edges (L : ℝ) (fs : List (Face V)) (p q : V → Point)
    (E : CoveredEmbedding L fs p) (F : CoveredEmbedding L fs q)
    (hfixed : ∀ v,p v∉openSquare L → q v=p v) :
    ∃ H : Point ≃ₜ Point,(∀ x,x∉openSquare L → H x=x) ∧
      ∀ a b : V,(∃ f∈fs,a∈vertices f ∧ b∈vertices f) → ∀ t : ↥(Set.Icc (0:ℝ) 1),
        H (PlanarMeshArcTransport.mix (p a) (p b) t.val)=PlanarMeshArcTransport.mix (q a) (q b) t.val := by
  obtain ⟨H,hH,he⟩ := ambient_exists L fs p q E F hfixed
  refine ⟨H,hH,?_⟩
  intro a b hab t
  let w : domain fs := ⟨PlanarMeshArcTransport.edgeWeights a b t.val,PlanarMeshArcTransport.edge_domain fs a b t hab⟩
  have hh := he w
  change H (evaluate p (PlanarMeshArcTransport.edgeWeights a b t.val))=evaluate q (PlanarMeshArcTransport.edgeWeights a b t.val) at hh
  rwa [PlanarMeshArcTransport.evaluate_edge,PlanarMeshArcTransport.evaluate_edge] at hh

#print axioms angle_split
#print axioms closed_cover_of_degree
#print axioms eval_onto
#print axioms squareHomeo
#print axioms ambient_exists
#print axioms ambient_affine_edges
end KnotGeometry.PlanarMeshSubdividedBoundary
