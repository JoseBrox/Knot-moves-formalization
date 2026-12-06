import KnotGeometry.RedCheckerChartIsotopy
import KnotGeometry.BlueRadialCollarChart

/-!
The actual red checker output in a genuine open ambient chart. The
height coordinate is the real AddCircle lift, rather than a winding
number or a comparison of isolated fibre points. This verifies the
complete inserted central polygonal paths and excludes extra strands
in their fibres, including the two attaching fibres. The remaining
comparison with the independently embedded checker-spliced panel and
D requires an ambient comparison of their complementary arcs.
-/
noncomputable section
namespace KnotGeometry.RedCheckerOpenChart
open Set PolygonCycle FramedTubes
open SourceCheckerMatch RedCheckerChartIsotopy
open PhysicalRedReplacement SphericalRedTube SolidTorusExtension RedExteriorIdentification
open CheckerExteriorTwist
open scoped Topology
set_option maxHeartbeats 6000000

local instance : Fact (0<(4:ℝ)) := ⟨by norm_num⟩

abbrev Interval := ↥(Ioo (0:ℝ) 4)
abbrev InnerDisk := ↥{z : ℂ | ‖z‖<1}

def angle (s : Interval) : Circle := meridianParam (s.val:AddCircle (4:ℝ))

theorem angle_injective : Function.Injective angle := by
  intro s t h
  apply Subtype.ext
  have hs : s.val∈Ico (0:ℝ) (0+4) := by
    simpa using (Ioo_subset_Ico_self s.property)
  have ht : t.val∈Ico (0:ℝ) (0+4) := by
    simpa using (Ioo_subset_Ico_self t.property)
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hs ht).mp
    (meridianParam.injective h)

theorem angle_continuous : Continuous angle :=
  (meridianParam.continuous.comp (AddCircle.continuous_mk' (4:ℝ))).comp
    continuous_subtype_val

theorem angle_open : IsOpenMap angle := by
  have hc : IsOpenMap ((↑) : ℝ → AddCircle (4:ℝ)) :=
    (AddCircle.isLocalHomeomorph_coe (4:ℝ)).isOpenMap
  exact meridianParam.isOpenMap.comp (hc.comp isOpen_Ioo.isOpenMap_subtype_val)

def diskMap (z : InnerDisk) : Disk := diskOf z.val z.property.le

theorem diskMap_open : IsOpenMap diskMap := by
  intro U hU
  have h : IsOpen ((Subtype.val : InnerDisk → ℂ) '' U) :=
    (isOpen_lt continuous_norm continuous_const).isOpenMap_subtype_val _ hU
  have he : diskMap '' U =
      (Subtype.val : Disk → ℂ) ⁻¹' ((Subtype.val : InnerDisk → ℂ) '' U) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z,hz,rfl⟩
    · rintro ⟨z,hz,he⟩
      exact ⟨z,hz,Subtype.ext he⟩
  rw [he]
  exact h.preimage continuous_subtype_val

def torusMap (p : InnerDisk × Interval) : Torus :=
  (diskMap p.1,angle p.2)

theorem diskMap_continuous : Continuous diskMap :=
  continuous_subtype_val.subtype_mk _

theorem torusMap_continuous : Continuous torusMap :=
  (diskMap_continuous.comp continuous_fst).prodMk
    (angle_continuous.comp continuous_snd)

theorem torusMap_injective : Function.Injective torusMap := by
  intro p q h
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun t : Torus => t.1.val) h
  · exact angle_injective (congrArg Prod.snd h)

theorem torusMap_open : IsOpenMap torusMap := diskMap_open.prodMap angle_open

theorem torusMap_inner (p : InnerDisk × Interval) : torusMap p∈tubeInterior :=
  p.1.property

theorem left_interior_image :
    leftEmbedding '' tubeInterior={x : BidiskBoundary | ‖x.val.1‖<1} := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ht
  · intro hx
    have h := x.property
    change max ‖x.val.1‖ ‖x.val.2‖=1 at h
    change ‖x.val.1‖<1 at hx
    have h₂ : ‖x.val.2‖=1 := by
      have hb : ‖x.val.2‖≤1 := (le_max_right _ _).trans (le_of_eq h)
      by_cases hn : ‖x.val.2‖=1
      · exact hn
      · have hs : max ‖x.val.1‖ ‖x.val.2‖<1 :=
          max_lt hx (lt_of_le_of_ne hb hn)
        exact (not_lt_of_ge h.ge hs).elim
    let t : Torus := (diskOf x.val.1 hx.le,circleOf x.val.2 h₂)
    exact ⟨t,hx,Subtype.ext rfl⟩

theorem left_open_image (S : Set Torus) (hS : IsOpen S) (hsub : S⊆tubeInterior) :
    IsOpen (leftEmbedding '' S) := by
  have he : leftEmbedding '' S=(leftEmbedding '' tubeInterior) \ (leftEmbedding '' Sᶜ) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨⟨t,hsub ht,rfl⟩,?_⟩
      rintro ⟨u,hu,he⟩
      have h := leftEmbedding_injective he
      subst u
      exact hu ht
    · rintro ⟨⟨t,_,rfl⟩,ht⟩
      refine ⟨t,?_,rfl⟩
      by_contra hn
      exact ht ⟨t,hn,rfl⟩
  rw [he,left_interior_image]
  have ho : IsOpen {x : BidiskBoundary | ‖x.val.1‖<1} :=
    isOpen_lt ((continuous_fst.comp continuous_subtype_val).norm) continuous_const
  have hc : IsClosed (leftEmbedding '' Sᶜ) :=
    (hS.isClosed_compl.isCompact.image continuous_leftEmbedding).isClosed
  exact ho.sdiff hc

variable (N : Match)

/-- An actual open embedding in the independent sphere, with a real
coordinate throughout the checker interval. -/
def embed (p : InnerDisk × Interval) : Sphere3 :=
  originalSphere N.R (leftEmbedding (torusMap p))

theorem embed_openEmbedding : Topology.IsOpenEmbedding (embed N) := by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (originalSphere N.R).continuous.comp
      (continuous_leftEmbedding.comp torusMap_continuous)
  · exact (originalSphere N.R).injective.comp
      (leftEmbedding_injective.comp torusMap_injective)
  · intro U hU
    let S := torusMap '' U
    have hS : IsOpen S := torusMap_open _ hU
    have hs : S⊆tubeInterior := by
      rintro _ ⟨p,_,rfl⟩
      exact torusMap_inner p
    have he : embed N '' U=originalSphere N.R '' (leftEmbedding '' S) := by
      rw [Set.image_image,Set.image_image]
      rfl
    rw [he]
    exact (originalSphere N.R).isOpenMap _ (left_open_image S hS hs)

/-- Full actual checker fibre, not only the inclusion of its three
distinguished points. -/
theorem checker_fibre (s : ℝ) (hs : |s-2|≤N.ε) :
    checkerCore N ∩ {x | x.2=meridianParam (s:AddCircle (4:ℝ))}=twistedFibre N s := by
  rw [← exact_replacement_fibre N s hs]
  ext x
  constructor
  · rintro ⟨⟨y,⟨z,hz,rfl⟩,rfl⟩,hx⟩
    have hy : (replacement N z).2=meridianParam (s:AddCircle (4:ℝ)) := by
      rw [← local_angle N (replacement N z)]
      exact hx
    have hz' : z.2=meridianParam (s:AddCircle (4:ℝ)) := by
      rwa [RedRelativeIsotopy.replacement_angle N z] at hy
    refine ⟨replacement N z,⟨z,⟨hz,hz'⟩,rfl⟩,?_⟩
    exact (local_center N _ s hs hy).symm
  · rintro ⟨y,⟨z,⟨hz,hz'⟩,rfl⟩,rfl⟩
    have hy : (replacement N z).2=meridianParam (s:AddCircle (4:ℝ)) := by
      rw [RedRelativeIsotopy.replacement_angle N z]
      exact hz'
    have hc := local_center N (replacement N z) s hs hy
    refine ⟨⟨replacement N z,⟨z,hz,rfl⟩,hc⟩,?_⟩
    change (N.H (replacement N z)).2=meridianParam (s:AddCircle (4:ℝ))
    rw [← hc,local_angle N]
    exact hy

theorem twisted_inner (i : Fin 3) (s : ℝ) (hs : s∈Ico (0:ℝ) 4) :
    ‖scaledTwisted N.M i s‖<1 := by
  have hb : ‖(baseInTorus N.M i s).1.val‖≤N.M.a :=
    scaledBase_bound N.M i s
  have he := congrArg Prod.fst (checker_paths N.M i s hs)
  change (exterior N.M (baseInTorus N.M i s)).1.val=scaledTwisted N.M i s at he
  rw [← he,exterior_core N.M _ hb,norm_mul]
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_lt (by
    rw [mul_comm]
    exact N.M.bound _)

def height (t : ℝ) : ℝ := (2-N.ε)+(2*N.ε)*(t-1)/4

theorem height_bounds (t : ℝ) (h₁ : 1≤t) (h₅ : t≤5) :
    |height N t-2|≤N.ε := by
  rw [abs_le]
  unfold height
  constructor <;> nlinarith [mul_nonneg N.pos.le (sub_nonneg.mpr h₁),
    mul_nonneg N.pos.le (sub_nonneg.mpr h₅)]

theorem index_height (t : ℝ) (h₁ : 1≤t) (h₅ : t≤5) :
    index (2-N.ε) (2+N.ε) (height N t)=t := by
  have he : (height N t-(2-N.ε))/((2+N.ε)-(2-N.ε))=(t-1)/4 := by
    unfold height
    rw [show (2+N.ε)-(2-N.ε)=2*N.ε by ring]
    field_simp [N.pos.ne']
    <;> ring
  unfold index
  rw [he,DiskTwistRealization.clip_self (by linarith) (by linarith)]
  ring

def centralPoint (i : Fin 3) (t : ℝ) (h₁ : 1≤t) (h₅ : t≤5) : InnerDisk × Interval := by
  have hs := abs_le.mp (height_bounds N t h₁ h₅)
  have hi : height N t∈Ioo (0:ℝ) 4 := ⟨by linarith [N.small],by linarith [N.small]⟩
  exact (⟨scaledTwisted N.M i (height N t),twisted_inner N i _ (Ioo_subset_Ico_self hi)⟩,
    ⟨height N t,hi⟩)

theorem central_coordinates (i : Fin 3) (t : ℝ) (h₁ : 1≤t) (h₅ : t≤5) :
    (centralPoint N i t h₁ h₅).1.val=
      (N.M.a/10000) • (DiskTwistRealization.twistArc i t).1 ∧
    (centralPoint N i t h₁ h₅).2.val=height N t := by
  constructor
  · change scaledTwisted N.M i (height N t)=_
    unfold scaledTwisted
    rw [index_height N t h₁ h₅]
    rfl
  · rfl

theorem central_point_actual (i : Fin 3) (t : ℝ) (h₁ : 1≤t) (h₅ : t≤5) :
    embed N (centralPoint N i t h₁ h₅)∈
      originalSphere N.R '' (leftEmbedding '' checkerCore N) := by
  have he : torusMap (centralPoint N i t h₁ h₅)∈twistedFibre N (height N t) :=
    ⟨i,rfl,rfl⟩
  rw [← checker_fibre N _ (height_bounds N t h₁ h₅)] at he
  exact ⟨leftEmbedding (torusMap (centralPoint N i t h₁ h₅)),
    ⟨_,he.1,rfl⟩,rfl⟩

#print axioms angle_injective
#print axioms angle_open
#print axioms diskMap_open
#print axioms torusMap_open
#print axioms left_open_image
#print axioms embed_openEmbedding
#print axioms checker_fibre
#print axioms twisted_inner
#print axioms index_height
#print axioms central_coordinates
#print axioms central_point_actual
end KnotGeometry.RedCheckerOpenChart
