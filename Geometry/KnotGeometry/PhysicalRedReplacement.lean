import KnotGeometry.ActualRedReplacement

/-! Return the already proved actual red blow-down replacement to the
original physical three-space. Use the original product tube restoration,
not an arbitrary homeomorphism of its target sphere. In these coordinates
the complete complementary black arcs are unchanged, and the inserted
strands lie strictly in the original marked graph collar. The final
planar comparison with the independently transcribed D is separate. -/
noncomputable section
namespace KnotGeometry.PhysicalRedReplacement
open Set FramedTubes FramingCoordinates SphericalRedTube StereographicExterior
open PolygonRealization GraphDisks PanelDisks Figure2Realizations
open MarkedDiskCollars RedExteriorIdentification
open RedRoundCoordinates (redChart redChart_height redChart_inside)
open SourceCheckerMatch ActualRedReplacement ActualSourceFraming
open SolidTorusExtension LocalizedSurgeryTwist
open GraphMeridian (BlackDomain blackCut)
open scoped ComplexConjugate

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

def ports : Port Unit ≃ Boundary where
  toFun b := b.2
  invFun b := ((),b)
  left_inv := by rintro ⟨⟨⟩,b⟩; rfl
  right_inv _ := rfl

theorem product_seam (R : Radii) (p : Port Unit) :
    productExterior R ((productTube R).originalAttach p)=meridional (ports p) := by
  rcases p with ⟨⟨⟩,u,v⟩
  exact product_boundary_coordinates R u v

def originalFilling (R : Radii) : Restored (productTube R) ≃ₜ Filling meridional :=
  changeGluingBoth (productTube R).originalAttach pieceInclusion meridional fillingInclusion
    (productExterior R) FramedUnknot.pieceHomeo ports (product_seam R) (fun _ => rfl)

def originalSphere (R : Radii) : BidiskBoundary ≃ₜ Sphere3 :=
  meridionalBidisk.symm.trans ((originalFilling R).symm.trans (restoredHomeo (productTube R)))

theorem originalSphere_left (R : Radii) (p : Exterior (productTube R)) :
    originalSphere R (leftEmbedding (productExterior R p))=p.val := by
  have he : meridionalBidisk (originalFilling R (Quot.mk _ (.inl p)))=
      leftEmbedding (productExterior R p) := rfl
  change restoredHomeo (productTube R)
    ((originalFilling R).symm (meridionalBidisk.symm (leftEmbedding (productExterior R p))))=_
  rw [← he,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
  rfl

theorem originalSphere_coords (R : Radii) (x : Torus) :
    (originalSphere R (leftEmbedding x)).val=
      (R.r • x.1.val,normalRadius R.r x.1.val • x.2.val) := by
  have he := originalSphere_left R ((productExterior R).symm x)
  rw [Homeomorph.apply_symm_apply] at he
  rw [he]
  rfl

theorem old_point (N : Match) (q : BlackDomain) :
    originalSphere N.R (leftEmbedding (blackInTorus N.R (fun p => (N.inside p).le) q))=
      sourceSphere (blackCut q).val := by
  let p : Exterior (productTube N.R) :=
    ⟨blackSphere q,(exterior_criterion N.R (blackSphere q)).mpr (N.inside q).le⟩
  have he : productExterior N.R p=
      blackInTorus N.R (fun p => (N.inside p).le) q := rfl
  rw [← he,originalSphere_left]
  rfl

theorem arc_real_neg (N : Match) (s : ℝ) (hs : |s-2|≤N.ε) :
    ((meridianParam (s:AddCircle (4:ℝ)) : Circle):ℂ).re<0 := by
  have hb := abs_le.mp hs
  have hl : 1<s := by linarith [N.small,hb.1]
  have hu : s<3 := by linarith [N.small,hb.2]
  rw [meridianParam_unit,Circle.coe_inv_eq_conj,Complex.conj_re]
  change (Circle.exp (Real.pi/2*s):ℂ).re<0
  rw [Circle.coe_exp,Complex.exp_mul_I]
  simp only [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.sin_ofReal_im,Complex.cos_ofReal_re,mul_zero,mul_one,sub_zero,add_zero]
  apply Real.cos_neg_of_pi_div_two_lt_of_lt
  · nlinarith [Real.pi_pos,mul_pos Real.pi_pos (sub_pos.mpr hl)]
  · nlinarith [Real.pi_pos,mul_pos Real.pi_pos (sub_pos.mpr hu)]

theorem inserted_real_neg (N : Match) (x : Torus) (hx : x∈inserted N) :
    (x.2:ℂ).re<0 := by
  simp only [inserted,mem_iUnion] at hx
  obtain ⟨s,hs,y,hy,rfl⟩ := hx
  obtain ⟨i,hi,hy⟩ := hy
  have he : (N.H.symm y).2=y.2 := by
    have h := N.angle (N.H.symm y)
    rw [Homeomorph.apply_symm_apply] at h
    exact h.symm
  rw [he,hy]
  exact arc_real_neg N s hs

/-- A negative real part of the second spherical coordinate forces
strict membership in the original round disk and graph-height slab. -/
theorem sphere_negative_collar (p : R3) (hp : (sourceSphere p).val.2.re<0) :
    gridC.insideR p ∧ |gridC.diffR p|<(width:ℝ) := by
  change (q (redChart p)-1)/denominator (redChart p)<0 at hp
  have hq : q (redChart p)<1 := by
    have hh := (div_neg_iff.mp hp)
    rcases hh with ⟨_,h⟩|⟨h,_⟩
    · exact (not_lt_of_ge (denominator_pos _).le h).elim
    · linarith
  rw [q_norm,redChart_height] at hq
  have hn : ‖(redChart p).1‖<1 := by
    by_contra hn
    push_neg at hn
    nlinarith [sq_nonneg (10*gridC.diffR p),norm_nonneg (redChart p).1]
  refine ⟨(redChart_inside p).mp hn.le,?_⟩
  have h : |10*gridC.diffR p|<1 := by
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg ‖(redChart p).1‖]
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤10)] at h
  norm_num [width]
  linarith

theorem original_negative (R : Radii) (x : Torus) (hx : (x.2:ℂ).re<0) :
    (originalSphere R (leftEmbedding x)).val.2.re<0 := by
  rw [originalSphere_coords,Complex.smul_re,smul_eq_mul]
  exact mul_neg_of_pos_of_neg (normalRadius_pos R.r_pos R.r_lt x.1) hx

def physical (N : Match) (S : Set Torus) : Set R3 :=
  sourceSphere ⁻¹' (originalSphere N.R '' (leftEmbedding '' S))

def originalBlack : Set R3 := range (fun q : BlackDomain => (blackCut q).val)

theorem physical_remainder (N : Match) (p : R3) :
    p∈physical N (remainder N) ↔
      ∃ q : BlackDomain, (blackCut q).val=p ∧
        (blackInTorus N.R (fun p => (N.inside p).le) q).2∉openArc N.ε := by
  change sourceSphere p∈originalSphere N.R '' (leftEmbedding '' remainder N) ↔ _
  constructor
  · rintro ⟨_,⟨x,⟨hx,ha⟩,rfl⟩,he⟩
    obtain ⟨q,rfl⟩ := hx
    refine ⟨q,sourceSphere_injective ?_,ha⟩
    rw [← old_point N q,he]
  · rintro ⟨q,rfl,ha⟩
    refine ⟨leftEmbedding (blackInTorus N.R (fun p => (N.inside p).le) q),
      ⟨_,⟨⟨q,rfl⟩,ha⟩,rfl⟩,old_point N q⟩

theorem physical_inserted_inside (N : Match) (p : R3) (hp : p∈physical N (inserted N)) :
    gridC.insideR p ∧ |gridC.diffR p|<(width:ℝ) := by
  obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := hp
  apply sphere_negative_collar
  rw [← he]
  exact original_negative N.R x (inserted_real_neg N x hx)

theorem source_arc_inside (N : Match) (q : BlackDomain)
    (h : (blackInTorus N.R (fun p => (N.inside p).le) q).2∈openArc N.ε) :
    gridC.insideR (blackCut q).val ∧ |gridC.diffR (blackCut q).val|<(width:ℝ) := by
  obtain ⟨s,hs,he⟩ := h
  apply sphere_negative_collar
  rw [← old_point N q]
  apply original_negative
  rw [← he]
  exact arc_real_neg N s hs.le

def physicalTarget (N : Match) : Set R3 :=
  physical N (replacement N '' sourceTorus N.R N.inside)

theorem physical_decomposition (N : Match) :
    physicalTarget N=physical N (inserted N)∪physical N (remainder N) := by
  rw [physicalTarget,relative_replacement]
  simp only [physical,Set.image_union,Set.preimage_union]

/-- Every point outside the actual marked graph collar is unchanged,
in the original source coordinates, not only after an abstract
homeomorphism of the two sphere complements. -/
theorem physical_outside (N : Match) (p : R3) (hp : ¬ InSlab gridC width p) :
    p∈physicalTarget N ↔ p∈originalBlack := by
  rw [physical_decomposition]
  have hi : p∉physical N (inserted N) := by
    intro h
    obtain ⟨a,b⟩ := physical_inserted_inside N p h
    exact hp ⟨a,(abs_lt.mp b).1.le,(abs_lt.mp b).2.le⟩
  simp only [mem_union,hi,false_or,physical_remainder]
  constructor
  · rintro ⟨q,hq,_⟩
    exact ⟨q,hq⟩
  · rintro ⟨q,rfl⟩
    refine ⟨q,rfl,?_⟩
    intro h
    obtain ⟨a,b⟩ := source_arc_inside N q h
    exact hp ⟨a,(abs_lt.mp b).1.le,(abs_lt.mp b).2.le⟩

theorem target_finite (N : Match) (x : Torus)
    (hx : x∈inserted N∪remainder N) :
    originalSphere N.R (leftEmbedding x)≠CompactBlackCharacter.north := by
  rcases hx with hx|⟨⟨q,rfl⟩,_⟩
  · intro h
    have hn := original_negative N.R x (inserted_real_neg N x hx)
    rw [h] at hn
    norm_num [CompactBlackCharacter.north] at hn
  · rw [old_point]
    exact CompactBlackCharacter.finite_not_north _

/-- The actual target core admits a complete finite physical-space
representative, with no point lost at stereographic infinity. -/
theorem target_image (N : Match) :
    sourceSphere '' physicalTarget N=
      originalSphere N.R '' (leftEmbedding '' (inserted N∪remainder N)) := by
  rw [physicalTarget,relative_replacement]
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact hq
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    let h := target_finite N x hx
    let q := CompactBlackCharacter.finitePoint (originalSphere N.R (leftEmbedding x)) h
    have he := CompactBlackCharacter.finitePoint_inverse (originalSphere N.R (leftEmbedding x)) h
    exact ⟨q,by
      change sourceSphere q∈originalSphere N.R '' (leftEmbedding '' (inserted N∪remainder N))
      rw [he]
      exact ⟨leftEmbedding x,⟨x,hx,rfl⟩,rfl⟩,he⟩

theorem actual_target_image (N : Match) (D : Data N.R) (l : ℤ) :
    originalSphere N.R '' range (fun w : Circle => (targetTube N D l).tube () (zeroDisk,w))=
      sourceSphere '' physicalTarget N := by
  rw [target_core_range,target_image]

#print axioms originalFilling
#print axioms originalSphere_left
#print axioms originalSphere_coords
#print axioms old_point
#print axioms arc_real_neg
#print axioms inserted_real_neg
#print axioms sphere_negative_collar
#print axioms physical_remainder
#print axioms physical_inserted_inside
#print axioms source_arc_inside
#print axioms physical_decomposition
#print axioms physical_outside
#print axioms target_finite
#print axioms target_image
#print axioms actual_target_image
end KnotGeometry.PhysicalRedReplacement
