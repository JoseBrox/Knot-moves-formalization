import KnotGeometry.RedRelativeIsotopy

/-! Localize the source checker coordinate change to a slightly larger
meridian arc. This gives a relative ambient isotopy of the entire
physical red replacement to an actual checker-spliced representative:
the central strands are the exact PL checker fibres, the transition
collars are specified images of the source remainder, and the original
exterior beyond the larger arc is fixed. Comparison of those transition
collars and the independently redrawn twistedC/D projections is separate. -/
noncomputable section
namespace KnotGeometry.RedCheckerChartIsotopy
open Set PolygonCycle
open SourceCheckerMatch SolidTorusExtension RedExteriorIdentification
open RelativeDiskIsotopy RedRelativeIsotopy PhysicalRedReplacement
open scoped Topology
set_option maxHeartbeats 6000000

variable (N : Match)

def outer : ℝ := (N.ε+1)/2
theorem inner_outer : N.ε<outer N := by unfold outer; linarith [N.small]
theorem outer_small : outer N<1 := by unfold outer; linarith [N.small]

def scalar (s : ℝ) : ℝ :=
  max 0 (min 1 ((outer N-|s-2|)/(outer N-N.ε)))

theorem scalar_continuous : Continuous (scalar N) := by unfold scalar; fun_prop

theorem scalar_bounds (s : ℝ) : 0≤scalar N s ∧ scalar N s≤1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem scalar_one (s : ℝ) (hs : |s-2|≤N.ε) : scalar N s=1 := by
  unfold scalar
  have hd : 0<outer N-N.ε := sub_pos.mpr (inner_outer N)
  have he : 1≤(outer N-|s-2|)/(outer N-N.ε) :=
    (le_div_iff₀ hd).mpr (by linarith)
  rw [min_eq_left he,max_eq_right (by norm_num)]

theorem scalar_zero (s : ℝ) (hs : outer N≤|s-2|) : scalar N s=0 := by
  unfold scalar
  apply max_eq_left
  exact (min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_pos.mpr (inner_outer N)).le)

def rawCut (w : Circle) : ℝ :=
  AddCircle.liftIco (4:ℝ) 0 (scalar N) (meridianParam.symm w)

theorem rawCut_continuous : Continuous (rawCut N) := by
  have h0 : scalar N 0=0 := scalar_zero N _ (by norm_num; linarith [outer_small N])
  have h4 : scalar N 4=0 := scalar_zero N _ (by norm_num; linarith [outer_small N])
  exact (AddCircle.liftIco_zero_continuous (h0.trans h4.symm)
    (scalar_continuous N).continuousOn).comp meridianParam.symm.continuous

theorem rawCut_value (s : ℝ) (hs : s∈Ico (0:ℝ) 4) :
    rawCut N (meridianParam (s:AddCircle (4:ℝ)))=scalar N s := by
  unfold rawCut
  rw [Homeomorph.symm_apply_apply,AddCircle.liftIco_zero_coe_apply hs]

theorem rawCut_bounds (w : Circle) : 0≤rawCut N w ∧ rawCut N w≤1 := by
  obtain ⟨s,hs,he⟩ := AddCircle.eq_coe_Ico (meridianParam.symm w)
  have hw : meridianParam (s:AddCircle (4:ℝ))=w := by rw [he,meridianParam.apply_symm_apply]
  rw [← hw,rawCut_value N s hs]
  exact scalar_bounds N s

def timeCut (w : Circle) : Time := ⟨rawCut N w,rawCut_bounds N w⟩

theorem timeCut_continuous : Continuous (timeCut N) :=
  (rawCut_continuous N).subtype_mk _

theorem timeCut_one (s : ℝ) (hs : |s-2|≤N.ε) :
    timeCut N (meridianParam (s:AddCircle (4:ℝ)))=oneTime := by
  have ha := abs_le.mp hs
  have h : s∈Ico (0:ℝ) 4 := ⟨by linarith [N.small],by linarith [N.small]⟩
  apply Subtype.ext
  change rawCut N (meridianParam (s:AddCircle (4:ℝ)))=1
  rw [rawCut_value N s h,scalar_one N s hs]

theorem timeCut_off (w : Circle) (hw : w∉openArc (outer N)) : timeCut N w=zeroTime := by
  obtain ⟨s,hs,he⟩ := AddCircle.eq_coe_Ico (meridianParam.symm w)
  have he' : meridianParam (s:AddCircle (4:ℝ))=w := by rw [he,meridianParam.apply_symm_apply]
  have hb : outer N≤|s-2| := le_of_not_gt (fun h => hw ⟨s,h,he'⟩)
  apply Subtype.ext
  change rawCut N w=0
  rw [← he',rawCut_value N s hs,scalar_zero N s hb]

def localChart : Torus ≃ₜ Torus where
  toFun x := motion N.H N.boundary N.angle (timeCut N x.2) x
  invFun x := (motion N.H N.boundary N.angle (timeCut N x.2)).symm x
  left_inv := by
    intro x
    have h := motion_angle N.H N.boundary N.angle (timeCut N x.2) x
    change (motion N.H N.boundary N.angle
      (timeCut N ((motion N.H N.boundary N.angle (timeCut N x.2) x).2))).symm
      (motion N.H N.boundary N.angle (timeCut N x.2) x)=x
    rw [h,Homeomorph.symm_apply_apply]
  right_inv := by
    intro x
    have h := inverse_angle (motion N.H N.boundary N.angle (timeCut N x.2))
      (motion_angle N.H N.boundary N.angle (timeCut N x.2)) x
    change motion N.H N.boundary N.angle
      (timeCut N (((motion N.H N.boundary N.angle (timeCut N x.2)).symm x).2))
      ((motion N.H N.boundary N.angle (timeCut N x.2)).symm x)=x
    rw [h,Homeomorph.apply_symm_apply]
  continuous_toFun := (motion_joint N.H N.boundary N.angle).comp
    ((timeCut_continuous N).comp continuous_snd |>.prodMk continuous_id)
  continuous_invFun := (motion_inverse_joint N.H N.boundary N.angle).comp
    ((timeCut_continuous N).comp continuous_snd |>.prodMk continuous_id)

theorem local_angle (x : Torus) : (localChart N x).2=x.2 := rfl
theorem local_boundary (v w : Circle) : localChart N (asDisk v,w)=(asDisk v,w) :=
  motion_boundary N.H N.boundary N.angle _ _ _

theorem local_center (x : Torus) (s : ℝ) (hs : |s-2|≤N.ε)
    (hx : x.2=meridianParam (s:AddCircle (4:ℝ))) : localChart N x=N.H x := by
  change motion N.H N.boundary N.angle (timeCut N x.2) x=_
  rw [hx,timeCut_one N s hs,motion_end]

theorem local_off (x : Torus) (hx : x.2∉openArc (outer N)) :
    localChart N x=x := by
  change motion N.H N.boundary N.angle (timeCut N x.2) x=x
  rw [timeCut_off N x.2 hx,motion_start]

def checkerCore : Set Torus := localChart N '' (replacement N '' sourceTorus N.R N.inside)

def central : Set Torus := ⋃ s ∈ {s : ℝ | |s-2|≤N.ε},twistedFibre N s

theorem local_inserted : localChart N '' inserted N=central N := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    simp only [inserted,mem_iUnion] at hy
    obtain ⟨s,hs,z,hz,rfl⟩ := hy
    have hw : z.2=meridianParam (s:AddCircle (4:ℝ)) := by
      obtain ⟨i,hi,he⟩ := hz
      exact he
    have hangle : (N.H.symm z).2=meridianParam (s:AddCircle (4:ℝ)) := by
      rw [inverse_angle N.H N.angle,hw]
    rw [local_center N _ s hs hangle,Homeomorph.apply_symm_apply]
    exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨hs,hz⟩⟩
  · intro hx
    simp only [central,mem_iUnion] at hx
    obtain ⟨s,hs,hx⟩ := hx
    have hw : x.2=meridianParam (s:AddCircle (4:ℝ)) := by
      obtain ⟨i,hi,he⟩ := hx
      exact he
    have hangle : (N.H.symm x).2=meridianParam (s:AddCircle (4:ℝ)) := by
      rw [inverse_angle N.H N.angle,hw]
    refine ⟨N.H.symm x,mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨hs,⟨x,hx,rfl⟩⟩⟩,?_⟩
    rw [local_center N _ s hs hangle,Homeomorph.apply_symm_apply]

theorem checker_decomposition :
    checkerCore N=central N∪localChart N '' remainder N := by
  rw [checkerCore,relative_replacement,Set.image_union,local_inserted]

theorem checker_outside (x : Torus) (hx : x.2∉openArc (outer N)) :
    x∈checkerCore N ↔ x∈sourceTorus N.R N.inside := by
  have hinner : x.2∉openArc N.ε := by
    rintro ⟨s,hs,he⟩
    exact hx ⟨s,hs.trans (inner_outer N),he⟩
  have hr : replacement N x=x := replacement_fixed N x hinner
  have hl : localChart N x=x := local_off N x hx
  constructor
  · rintro ⟨y,⟨z,hz,rfl⟩,he⟩
    have he' := (localChart N).injective (he.trans hl.symm)
    have hz' := (replacement N).injective (he'.trans hr.symm)
    simpa [hz'] using hz
  · intro h
    exact ⟨replacement N x,⟨x,h,rfl⟩,by rw [hr,hl]⟩

def checkerMotion (t : Time) : BidiskBoundary ≃ₜ BidiskBoundary :=
  extend (localChart N) (local_boundary N) (local_angle N) t

theorem checkerMotion_joint :
    Continuous (fun p : Time × BidiskBoundary => checkerMotion N p.1 p.2) :=
  extend_joint _ _ _

theorem checkerMotion_start (x : BidiskBoundary) : checkerMotion N zeroTime x=x :=
  extend_start _ _ _ _

theorem checkerMotion_end (x : Torus) :
    checkerMotion N oneTime (leftEmbedding x)=leftEmbedding (localChart N x) :=
  extend_end_left _ _ _ _

theorem checkerMotion_fixed (t : Time) (x : Torus) (hx : x.2∉openArc (outer N)) :
    checkerMotion N t (leftEmbedding x)=leftEmbedding x :=
  extend_fixed _ _ _ _ (local_off N) t x hx

theorem checkerMotion_filler (t : Time) (x : Torus) :
    checkerMotion N t (rightEmbedding x)=rightEmbedding x :=
  extend_right _ _ _ _ _

def physicalCheckerMotion (t : Time) : Sphere3 ≃ₜ Sphere3 :=
  (originalSphere N.R).symm.trans ((checkerMotion N t).trans (originalSphere N.R))

theorem physicalCheckerMotion_joint :
    Continuous (fun p : Time × Sphere3 => physicalCheckerMotion N p.1 p.2) :=
  RedRelativeIsotopy.conjugated_joint (originalSphere N.R).symm
    (fun p : Time × BidiskBoundary => checkerMotion N p.1 p.2) (checkerMotion_joint N)

theorem physicalCheckerMotion_start (x : Sphere3) : physicalCheckerMotion N zeroTime x=x := by
  change originalSphere N.R (checkerMotion N zeroTime ((originalSphere N.R).symm x))=x
  rw [checkerMotion_start,Homeomorph.apply_symm_apply]

theorem physicalCheckerMotion_output :
    physicalCheckerMotion N oneTime '' (sourceSphere '' physicalTarget N)=
      originalSphere N.R '' (leftEmbedding '' checkerCore N) := by
  rw [target_image,← relative_replacement,checkerCore]
  ext p
  constructor
  · rintro ⟨_,⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    refine ⟨leftEmbedding (localChart N (replacement N x)),⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩,?_⟩
    change originalSphere N.R (leftEmbedding (localChart N (replacement N x)))=
      originalSphere N.R (checkerMotion N oneTime
        ((originalSphere N.R).symm (originalSphere N.R (leftEmbedding (replacement N x)))))
    rw [Homeomorph.symm_apply_apply,checkerMotion_end]
  · rintro ⟨_,⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    refine ⟨originalSphere N.R (leftEmbedding (replacement N x)),
      ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩,?_⟩
    change originalSphere N.R (checkerMotion N oneTime
      ((originalSphere N.R).symm (originalSphere N.R (leftEmbedding (replacement N x)))))=_
    rw [Homeomorph.symm_apply_apply,checkerMotion_end]

#print axioms rawCut_continuous
#print axioms timeCut_one
#print axioms timeCut_off
#print axioms localChart
#print axioms local_center
#print axioms local_off
#print axioms local_inserted
#print axioms checker_decomposition
#print axioms checker_outside
#print axioms checkerMotion_joint
#print axioms checkerMotion_fixed
#print axioms checkerMotion_filler
#print axioms physicalCheckerMotion_joint
#print axioms physicalCheckerMotion_start
#print axioms physicalCheckerMotion_output
end KnotGeometry.RedCheckerChartIsotopy
