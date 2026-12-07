import KnotGeometry.PlanarMeshSquare
import KnotGeometry.RelativeChartMotion
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Analysis.Convex.Combination

/-! Finite barycentric meshes with explicitly checked pair separation.
Two realizations of one labelled mesh give a boundary-relative plane
homeomorphism. The geometric hypotheses are finite simplex support,
nondegeneracy, edge balance, and affine separator certificates. -/
noncomputable section
namespace KnotGeometry.PlanarMeshGluing
open Set PlanarMeshCover PlanarMeshSquare
open scoped BigOperators Topology
set_option maxHeartbeats 1500000

variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Face (V : Type*) := V × V × V

def vertices (f : Face V) : Finset V := {f.1,f.2.1,f.2.2}
def support (s : Finset V) : Set (V → ℝ) := {w | ∀ v ∉ s, w v=0}
def faceDomain (s : Finset V) : Set (V → ℝ) := stdSimplex ℝ V ∩ support s

def domain (fs : List (Face V)) : Set (V → ℝ) := ⋃ f ∈ fs, faceDomain (vertices f)

theorem support_closed (s : Finset V) : IsClosed (support s) := by
  have he : support s=⋂ v ∈ {v : V | v∉s}, {w : V → ℝ | w v=0} := by ext w; simp [support]
  rw [he]
  exact isClosed_iInter (fun v => isClosed_iInter (fun _ => isClosed_eq (continuous_apply v) continuous_const))

theorem domain_compact (fs : List (Face V)) : IsCompact (domain fs) := by
  have he : domain fs=⋃ f ∈ (fs.toFinset : Set (Face V)),faceDomain (vertices f) := by simp [domain]
  rw [he]
  exact fs.toFinset.finite_toSet.isCompact_biUnion (fun f _ => (isCompact_stdSimplex V).inter_right (support_closed (vertices f)))

def evaluate (p : V → Point) (w : V → ℝ) : Point := ∑ v, w v • p v

theorem evaluate_continuous (p : V → Point) : Continuous (evaluate p) :=
  continuous_finset_sum _ (fun i _ => (continuous_apply i).smul continuous_const)

theorem sum_support {s : Finset V} {w : V → ℝ} (h : w∈support s) : ∑ v ∈ s,w v = ∑ v,w v := by
  exact Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => h v hv)

theorem eval_support (p : V → Point) {s : Finset V} {w : V → ℝ} (h : w∈support s) :
    ∑ v ∈ s,w v • p v=evaluate p w := by
  exact Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => by rw [h v hv,zero_smul])

theorem faceDomain_convex (s : Finset V) : Convex ℝ (faceDomain s) := by
  apply (convex_stdSimplex ℝ V).inter
  intro x hx y hy a b ha hb hab v hv
  change a*x v+b*y v=0
  rw [hx v hv,hy v hv,mul_zero,mul_zero,add_zero]

def evalLinear (p : V → Point) : (V → ℝ) →ₗ[ℝ] Point where
  toFun := evaluate p
  map_add' x y := by unfold evaluate; simp [add_smul,Finset.sum_add_distrib]
  map_smul' r x := by unfold evaluate; simp [smul_smul,Finset.smul_sum]

theorem face_range (p : V → Point) (s : Finset V) : evaluate p '' faceDomain s = convexHull ℝ (p '' (s : Set V)) := by
  apply Subset.antisymm
  · rintro _ ⟨w,hw,rfl⟩
    have hsum : ∑ v ∈ s,w v=1 := (sum_support hw.2).trans hw.1.2
    have h := Finset.centerMass_mem_convexHull s (fun v _ => hw.1.1 v) (by rw [hsum]; norm_num)
      (fun v hv => show p v∈p '' (s : Set V) from ⟨v,hv,rfl⟩)
    rwa [Finset.centerMass_eq_of_sum_1 _ _ hsum,eval_support p hw.2] at h
  · apply convexHull_min _ (show Convex ℝ (evalLinear p '' faceDomain s) from (faceDomain_convex s).linear_image _)
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨Pi.single v 1,⟨single_mem_stdSimplex ℝ v,?_⟩,?_⟩
    · intro u hu
      apply Pi.single_eq_of_ne
      intro h; subst u; exact hu hv
    · change evaluate p (Pi.single v 1)=p v
      unfold evaluate
      simp [Pi.single_apply,Finset.sum_ite_eq']

/-- The separator must vanish on the shared vertices, be strictly
positive on the unshared first vertices, and strictly negative on the
unshared second vertices. These are finite scalar inequalities. -/
structure Separator (p : V → Point) (s t : Finset V) where
  a : ℝ
  b : ℝ
  c : ℝ
  first : ∀ v∈s, 0≤a*(p v).1+b*(p v).2+c
  second : ∀ v∈t, a*(p v).1+b*(p v).2+c≤0
  first_strict : ∀ v∈s, v∉t → 0<a*(p v).1+b*(p v).2+c
  second_strict : ∀ v∈t, v∉s → a*(p v).1+b*(p v).2+c<0

def functional (p : V → Point) {s t : Finset V} (S : Separator p s t) (v : V) : ℝ := S.a*(p v).1+S.b*(p v).2+S.c

theorem eval_functional (p : V → Point) {s t : Finset V} (S : Separator p s t) {u : Finset V} {w : V → ℝ} (hw : w∈faceDomain u) :
    ∑ v ∈ u, w v*functional p S v=S.a*(evaluate p w).1+S.b*(evaluate p w).2+S.c := by
  have hsum : ∑ v ∈ u,w v=1 := (sum_support hw.2).trans hw.1.2
  rw [← eval_support p hw.2]
  simp only [functional,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  calc
    _ = ∑ v ∈ u,(S.a*(w v*(p v).1)+S.b*(w v*(p v).2)+S.c*w v) := by
      apply Finset.sum_congr rfl
      intro v _; ring
    _ = _ := by simp only [Finset.sum_add_distrib,← Finset.mul_sum,hsum,mul_one]

/-- An equal geometric point of two separated simplices can have
positive weight only on their common vertex labels. -/
theorem common_support (p : V → Point) {s t : Finset V} (S : Separator p s t) {w z : V → ℝ}
    (hw : w∈faceDomain s) (hz : z∈faceDomain t) (he : evaluate p w=evaluate p z) :
    w∈support (s∩t) ∧ z∈support (s∩t) := by
  have hh : ∑ v ∈ s,w v*functional p S v= ∑ v ∈ t,z v*functional p S v := by rw [eval_functional p S hw,eval_functional p S hz,he]
  have hs : ∀ v∈s,0≤w v*functional p S v := fun v hv => mul_nonneg (hw.1.1 _) (S.first v hv)
  have ht : ∀ v∈t,z v*functional p S v≤0 := fun v hv => mul_nonpos_of_nonneg_of_nonpos (hz.1.1 _) (S.second v hv)
  have hs0 : ∑ v ∈ s,w v*functional p S v=0 := le_antisymm (hh ▸ Finset.sum_nonpos ht) (Finset.sum_nonneg hs)
  have ht0 : ∑ v ∈ t,z v*functional p S v=0 := hh.symm.trans hs0
  refine ⟨?_,?_⟩
  · intro v hv
    by_cases h : v∈s
    · have hnot : v∉t := fun h' => hv (Finset.mem_inter.mpr ⟨h,h'⟩)
      have hp := (Finset.sum_eq_zero_iff_of_nonneg hs).mp hs0 v h
      exact (mul_eq_zero.mp hp).resolve_right (ne_of_gt (S.first_strict v h hnot))
    · exact hw.2 v h
  · intro v hv
    by_cases h : v∈t
    · have hnot : v∉s := fun h' => hv (Finset.mem_inter.mpr ⟨h',h⟩)
      have hneg : ∑ j ∈ t,-(z j*functional p S j)=0 := by rw [Finset.sum_neg_distrib,ht0,neg_zero]
      have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => neg_nonneg.mpr (ht j hj))).mp hneg v h
      exact (mul_eq_zero.mp (neg_eq_zero.mp hp)).resolve_right (ne_of_lt (S.second_strict v h hnot))
    · exact hz.2 v h

/-- Affine independence of each labelled face together with finite
separator witnesses proves injectivity of the global barycentric map. -/
structure Embedding (fs : List (Face V)) (p : V → Point) : Prop where
  independent : ∀ f∈fs, AffineIndependent ℝ (fun v : vertices f => p v.val)
  separated : ∀ f∈fs,∀ g∈fs,f≠g → Nonempty (Separator p (vertices f) (vertices g))

theorem independent_weights (p : V → Point) {s : Finset V} (hi : AffineIndependent ℝ (fun v : s => p v.val))
    {w z : V → ℝ} (hw : w∈faceDomain s) (hz : z∈faceDomain s) (he : evaluate p w=evaluate p z) : w=z := by
  have hsum : ∑ v : s,w v.val=∑ v : s,z v.val := by
    rw [Finset.sum_coe_sort,Finset.sum_coe_sort,sum_support hw.2,sum_support hz.2,hw.1.2,hz.1.2]
  have hval : ∑ v : s,w v.val • p v.val=∑ v : s,z v.val • p v.val := by
    rw [Finset.sum_coe_sort s (fun v => w v • p v),Finset.sum_coe_sort s (fun v => z v • p v),eval_support p hw.2,eval_support p hz.2,he]
  funext v
  by_cases hv : v∈s
  · exact hi.eq_of_sum_eq_sum hsum hval ⟨v,hv⟩ (Finset.mem_univ _)
  · rw [hw.2 v hv,hz.2 v hv]

theorem in_face (fs : List (Face V)) (w : domain fs) : ∃ f∈fs,w.val∈faceDomain (vertices f) := by
  have hw : w.val∈⋃ f∈fs,faceDomain (vertices f) := w.property
  obtain ⟨f,h⟩ := mem_iUnion.mp hw
  obtain ⟨hf,hw⟩ := mem_iUnion.mp h
  exact ⟨f,hf,hw⟩

theorem evaluate_injective (fs : List (Face V)) (p : V → Point) (E : Embedding fs p) :
    Function.Injective (fun w : domain fs => evaluate p w.val) := by
  intro w z he
  obtain ⟨f,hf,hw⟩ := in_face fs w
  obtain ⟨g,hg,hz⟩ := in_face fs z
  apply Subtype.ext
  by_cases h : f=g
  · subst g
    exact independent_weights p (E.independent f hf) hw hz he
  · obtain ⟨S⟩ := E.separated f hf g hg h
    obtain ⟨_,hs⟩ := common_support p S hw hz he
    have hz' : z.val∈faceDomain (vertices f) := ⟨hz.1,fun v hv => hs v (fun hm => hv (Finset.mem_inter.mp hm).1)⟩
    exact independent_weights p (E.independent f hf) hw hz' he

def physicalTriangle (p : V → Point) (f : Face V) : Triangle := (p f.1,p f.2.1,p f.2.2)

theorem image_vertices (p : V → Point) (f : Face V) : p '' (vertices f : Set V)={p f.1,p f.2.1,p f.2.2} := by
  ext x
  simp [vertices,Finset.mem_insert,Finset.mem_singleton,eq_comm]

theorem range_hulls (fs : List (Face V)) (p : V → Point) :
    range (fun w : domain fs => evaluate p w.val)=⋃ T ∈ fs.map (physicalTriangle p), hull T := by
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨f,hf,hw⟩ := in_face fs w
    have he : evaluate p w.val∈evaluate p '' faceDomain (vertices f) := ⟨w.val,hw,rfl⟩
    rw [face_range,image_vertices] at he
    exact mem_iUnion.mpr ⟨physicalTriangle p f,mem_iUnion.mpr ⟨List.mem_map.mpr ⟨f,hf,rfl⟩,he⟩⟩
  · intro hx
    obtain ⟨T,ht⟩ := mem_iUnion.mp hx
    obtain ⟨hT,hx⟩ := mem_iUnion.mp ht
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hT
    change x∈convexHull ℝ {p f.1,p f.2.1,p f.2.2} at hx
    rw [← image_vertices,← face_range] at hx
    obtain ⟨w,hw,rfl⟩ := hx
    exact ⟨⟨w,mem_iUnion.mpr ⟨f,mem_iUnion.mpr ⟨hf,hw⟩⟩⟩,rfl⟩

structure SquareEmbedding (L : ℝ) (fs : List (Face V)) (p : V → Point) : Prop where
  embedding : Embedding fs p
  inside : ∀ v, p v∈square L
  balance : balanced (fs.map (physicalTriangle p)) (boundary L)

theorem eval_in_square (L : ℝ) (p : V → Point) (hp : ∀ v,p v∈square L) (fs : List (Face V)) (w : domain fs) : evaluate p w.val∈square L := by
  obtain ⟨f,_,hw⟩ := in_face fs w
  have he : evaluate p w.val∈evaluate p '' faceDomain (vertices f) := ⟨w.val,hw,rfl⟩
  rw [face_range] at he
  exact convexHull_min (by rintro _ ⟨v,_,rfl⟩; exact hp v) ((convex_Icc _ _).prod (convex_Icc _ _)) he

theorem eval_onto (L : ℝ) (hL : 0<L) (fs : List (Face V)) (p : V → Point) (E : SquareEmbedding L fs p) :
    range (fun w : domain fs => evaluate p w.val)=square L := by
  apply Subset.antisymm
  · rintro _ ⟨w,rfl⟩; exact eval_in_square L p E.inside fs w
  · rw [range_hulls]
    exact closed_cover L hL _ E.balance

def squareHomeo (L : ℝ) (hL : 0<L) (fs : List (Face V)) (p : V → Point) (E : SquareEmbedding L fs p) : domain fs ≃ₜ square L := by
  letI : CompactSpace (domain fs) := isCompact_iff_compactSpace.mp (domain_compact fs)
  let F : domain fs → square L := fun w => ⟨evaluate p w.val,eval_in_square L p E.inside fs w⟩
  have hc : Continuous F := ((evaluate_continuous p).comp continuous_subtype_val).subtype_mk _
  have hbij : Function.Bijective F := by
    constructor
    · intro w z he
      exact evaluate_injective fs p E.embedding (congrArg Subtype.val he)
    · intro x
      have hx : x.val∈range (fun w : domain fs => evaluate p w.val) := by rw [eval_onto L hL fs p E]; exact x.property
      obtain ⟨w,hw⟩ := hx
      exact ⟨w,Subtype.ext hw⟩
  exact (Equiv.ofBijective F hbij).toHomeomorphOfContinuousClosed hc hc.isClosedMap

theorem squareHomeo_value (L : ℝ) (hL : 0<L) (fs : List (Face V)) (p : V → Point) (E : SquareEmbedding L fs p) (w : domain fs) :
    (squareHomeo L hL fs p E w).val=evaluate p w.val := rfl

/-- At a square-boundary point, positive weights must lie at vertices
on that very side. The two meshes agree there if their boundary
vertices are fixed. -/
theorem boundary_weights (L : ℝ) (p : V → Point) (hp : ∀ v,p v∈square L)
    (w : V → ℝ) (hw : w∈stdSimplex ℝ V) (hb : evaluate p w∉openSquare L)
    (hx : evaluate p w∈square L) : ∀ v,w v≠0 → p v∉openSquare L := by
  intro v hv hvi
  have hwpos : 0<w v := lt_of_le_of_ne (hw.1 v) (Ne.symm hv)
  have hpx : ∀ i,0≤(p i).1 ∧ (p i).1≤L := fun i => (hp i).1
  have hpy : ∀ i,0≤(p i).2 ∧ (p i).2≤L := fun i => (hp i).2
  have hxf : (evaluate p w).1=∑ i,w i*(p i).1 := by simp [evaluate,Prod.fst_sum,Prod.smul_fst]
  have hyf : (evaluate p w).2=∑ i,w i*(p i).2 := by simp [evaluate,Prod.snd_sum,Prod.smul_snd]
  have positive (f : V → ℝ) (h : ∀ i,0≤f i) (hvf : 0<f v) : 0<∑ i,w i*f i := by
    apply lt_of_lt_of_le (mul_pos hwpos hvf)
    exact Finset.single_le_sum (fun i _ => mul_nonneg (hw.1 i) (h i)) (Finset.mem_univ v)
  have h₁ : 0<(evaluate p w).1 := by rw [hxf]; exact positive (fun i => (p i).1) (fun i => (hpx i).1) hvi.1.1
  have h₂ : (evaluate p w).1<L := by
    have he := positive (fun i => L-(p i).1) (fun i => sub_nonneg.mpr (hpx i).2) (sub_pos.mpr hvi.1.2)
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw.2,one_mul,← hxf] at he
    linarith
  have h₃ : 0<(evaluate p w).2 := by rw [hyf]; exact positive (fun i => (p i).2) (fun i => (hpy i).1) hvi.2.1
  have h₄ : (evaluate p w).2<L := by
    have he := positive (fun i => L-(p i).2) (fun i => sub_nonneg.mpr (hpy i).2) (sub_pos.mpr hvi.2.2)
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw.2,one_mul,← hyf] at he
    linarith
  exact hb ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩

theorem boundary_agreement (L : ℝ) (fs : List (Face V)) (p q : V → Point)
    (E : SquareEmbedding L fs p) (hfixed : ∀ v,p v∉openSquare L → q v=p v)
    (w : domain fs) (hb : evaluate p w.val∉openSquare L) : evaluate q w.val=evaluate p w.val := by
  obtain ⟨f,_,hw⟩ := in_face fs w
  unfold evaluate
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : w.val v=0
  · rw [h,zero_smul,zero_smul]
  · rw [hfixed v (boundary_weights L p E.inside w.val hw.1 hb (eval_in_square L p E.inside fs w) v h)]

instance squareCompact (L : ℝ) : CompactSpace (square L) := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)

def squareChart (L : ℝ) : RelativeChartMotion.Chart (X := Point) (K := square L) where
  map := Subtype.val
  continuous_map := continuous_subtype_val
  injective_map := Subtype.val_injective
  inside := {p | p.val∈openSquare L}
  open_image := by
    have he : Subtype.val '' {p : square L | p.val∈openSquare L}=openSquare L := by
      ext x; constructor
      · rintro ⟨p,hp,rfl⟩; exact hp
      · intro hx
        exact ⟨⟨x,⟨Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2⟩⟩,hx,rfl⟩
    rw [he]
    exact isOpen_Ioo.prod isOpen_Ioo

/-- Global ambient extension of the two exact barycentric meshes,
fixed outside the open square. -/
theorem ambient_exists (L : ℝ) (hL : 0<L) (fs : List (Face V)) (p q : V → Point)
    (E : SquareEmbedding L fs p) (F : SquareEmbedding L fs q)
    (hfixed : ∀ v,p v∉openSquare L → q v=p v) :
    ∃ H : Point ≃ₜ Point,(∀ x,x∉openSquare L → H x=x) ∧ ∀ w : domain fs,H (evaluate p w.val)=evaluate q w.val := by
  let A := squareHomeo L hL fs p E
  let B := squareHomeo L hL fs q F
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

#print axioms face_range
#print axioms common_support
#print axioms independent_weights
#print axioms evaluate_injective
#print axioms range_hulls
#print axioms eval_onto
#print axioms boundary_weights
#print axioms ambient_exists
end KnotGeometry.PlanarMeshGluing
