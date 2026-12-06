import KnotGeometry.RelativeDiskIsotopy
import KnotGeometry.PhysicalRedReplacement

/-! Extend the boundary-relative disk isotopy over the other solid
torus, with actual representative formulas on the independent bidisk
sphere. The application compares the chart-conjugated physical red
replacement with the un-conjugated checker twist on the actual source.
It does not identify that output with the independently transcribed D. -/
noncomputable section
namespace KnotGeometry.RedRelativeIsotopy
open Set PolygonCycle RelativeDiskIsotopy
open SourceCheckerMatch LocalizedSurgeryTwist
open CheckerExteriorTwist (exterior_second exterior_seam exterior_fixed localFactor_off)
open SolidTorusExtension PhysicalRedReplacement SphericalRedTube RedExteriorIdentification
open scoped Topology
set_option maxHeartbeats 6000000

section Extension
variable (H : Torus ≃ₜ Torus)
variable (hb : ∀ v w : Circle,H (asDisk v,w)=(asDisk v,w))
variable (ha : ∀ x : Torus,(H x).2=x.2)

def seam (t : Time) (b : Boundary) :
    motion H hb ha t (meridional b)=meridional b :=
  motion_boundary H hb ha t b.2 b.1

def extend (t : Time) : BidiskBoundary ≃ₜ BidiskBoundary :=
  meridionalBidisk.symm.trans ((changeGluingBetween meridional meridional fillingInclusion
    (motion H hb ha t) (seam H hb ha t)).trans meridionalBidisk)

theorem extend_left (t : Time) (x : Torus) :
    extend H hb ha t (leftEmbedding x)=leftEmbedding (motion H hb ha t x) := by
  have he : meridionalBidisk.symm (leftEmbedding x)=
      (Quot.mk (KnotGeometry.Seam meridional fillingInclusion) (.inl x)) := by
    apply meridionalBidisk.injective
    rw [Homeomorph.apply_symm_apply]
    rfl
  change meridionalBidisk ((changeGluingBetween meridional meridional fillingInclusion
    (motion H hb ha t) (seam H hb ha t)) (meridionalBidisk.symm (leftEmbedding x)))=_
  rw [he]
  rfl

theorem extend_right (t : Time) (x : Torus) :
    extend H hb ha t (rightEmbedding x)=rightEmbedding x := by
  have he : meridionalBidisk.symm (rightEmbedding x)=
      (Quot.mk (KnotGeometry.Seam meridional fillingInclusion) (.inr x)) := by
    apply meridionalBidisk.injective
    rw [Homeomorph.apply_symm_apply]
    rfl
  change meridionalBidisk ((changeGluingBetween meridional meridional fillingInclusion
    (motion H hb ha t) (seam H hb ha t)) (meridionalBidisk.symm (rightEmbedding x)))=_
  rw [he]
  rfl

def cover : (Time × Torus) ⊕ (Time × Torus) → Time × BidiskBoundary :=
  Sum.elim (fun p => (p.1,leftEmbedding p.2)) (fun p => (p.1,rightEmbedding p.2))

theorem cover_continuous : Continuous cover :=
  continuous_sum_dom.mpr
    ⟨continuous_fst.prodMk (continuous_leftEmbedding.comp continuous_snd),
      continuous_fst.prodMk (continuous_rightEmbedding.comp continuous_snd)⟩

theorem cover_surjective : Function.Surjective cover := by
  rintro ⟨t,p⟩
  obtain ⟨q,hq⟩ := toBidisk_surjective p
  revert hq
  refine Quot.inductionOn q ?_
  intro x h
  cases x with
  | inl x => exact ⟨.inl (t,x),Prod.ext rfl h⟩
  | inr x => exact ⟨.inr (t,x),Prod.ext rfl h⟩

theorem cover_quotient : Topology.IsQuotientMap cover :=
  cover_continuous.isClosedMap.isQuotientMap cover_continuous cover_surjective

theorem extend_joint : Continuous (fun p : Time × BidiskBoundary => extend H hb ha p.1 p.2) := by
  apply cover_quotient.continuous_iff.mpr
  rw [continuous_sum_dom]
  constructor
  · have he : (fun p : Time × Torus => extend H hb ha p.1 (leftEmbedding p.2))=
        fun p => leftEmbedding (motion H hb ha p.1 p.2) := by
      funext p
      exact extend_left H hb ha p.1 p.2
    change Continuous (fun p : Time × Torus => extend H hb ha p.1 (leftEmbedding p.2))
    rw [he]
    exact continuous_leftEmbedding.comp (motion_joint H hb ha)
  · have he : (fun p : Time × Torus => extend H hb ha p.1 (rightEmbedding p.2))=
        fun p => rightEmbedding p.2 := by
      funext p
      exact extend_right H hb ha p.1 p.2
    change Continuous (fun p : Time × Torus => extend H hb ha p.1 (rightEmbedding p.2))
    rw [he]
    exact continuous_rightEmbedding.comp continuous_snd

theorem extend_start (p : BidiskBoundary) : extend H hb ha zeroTime p=p := by
  obtain ⟨q,hq⟩ := toBidisk_surjective p
  revert hq
  refine Quot.inductionOn q ?_
  intro x h
  cases x with
  | inl x =>
    change leftEmbedding x=p at h
    rw [← h,extend_left,motion_start]
  | inr x =>
    change rightEmbedding x=p at h
    rw [← h,extend_right]

theorem extend_end_left (x : Torus) :
    extend H hb ha oneTime (leftEmbedding x)=leftEmbedding (H x) := by
  rw [extend_left,motion_end]

theorem extend_fixed (A : Set Circle) (hf : ∀ x : Torus,x.2∉A → H x=x)
    (t : Time) (x : Torus) (hx : x.2∉A) :
    extend H hb ha t (leftEmbedding x)=leftEmbedding x := by
  rw [extend_left,motion_fixed H hb ha A hf t x hx]
end Extension

variable (N : Match)

def plain : Torus ≃ₜ Torus := CheckerExteriorTwist.exterior N.M

theorem replacement_angle (x : Torus) : (replacement N x).2=x.2 := by
  change (N.H.symm (plain N (N.H x))).2=x.2
  rw [inverse_angle N.H N.angle]
  change (CheckerExteriorTwist.exterior N.M (N.H x)).2=x.2
  rw [exterior_second,N.angle]

theorem plain_angle (x : Torus) : (plain N x).2=x.2 := exterior_second N.M x

theorem plain_boundary (v w : Circle) :
    replacement N (asDisk v,w)=plain N (asDisk v,w) := by
  have hb : ‖(plain N (asDisk v,w)).1.val‖ = 1 := by
    -- use the complete seam formula, rather than a radial assumption
    let b : Boundary := (w,w⁻¹*v)
    have he : plusOne b=(asDisk v,w) := by
      rw [GlobalFraming.plus_as_meridional]
      change (asDisk (w*(w⁻¹*v)),w)=(asDisk v,w)
      simp [← mul_assoc]
    rw [← he]
    change ‖(CheckerExteriorTwist.exterior N.M (plusOne b)).1.val‖=1
    rw [CheckerExteriorTwist.exterior_seam]
    exact circleNorm (seamChange N.M.correction b).2
  let c : Circle := circleOf (plain N (asDisk v,w)).1.val hb
  have he : (asDisk c,(plain N (asDisk v,w)).2)=plain N (asDisk v,w) :=
    Prod.ext (Subtype.ext rfl) rfl
  change N.H.symm (plain N (N.H (asDisk v,w)))=_
  rw [N.boundary]
  rw [← he,RelativeExteriorConjugation.boundary_inverse N.H N.boundary]

theorem replacement_inverse_boundary (v w : Circle) :
    ‖((replacement N).symm (asDisk v,w)).1.val‖=1 := by
  let b := (seamChange N.M.correction).symm (w,v)
  have he : replacement N (plusOne b)=(asDisk v,w) := by
    rw [replacement_seam]
    rw [Equiv.apply_symm_apply]
    rfl
  rw [← he,Homeomorph.symm_apply_apply,GlobalFraming.plus_as_meridional]
  change ‖((b.1*b.2 : Circle).val)‖=1
  exact circleNorm _

def difference : Torus ≃ₜ Torus := RelativeDiskIsotopy.difference (replacement N) (plain N)

theorem difference_boundary (v w : Circle) :
    difference N (asDisk v,w)=(asDisk v,w) :=
  RelativeDiskIsotopy.difference_boundary _ _ (plain_boundary N) (replacement_inverse_boundary N) v w

theorem difference_angle (x : Torus) : (difference N x).2=x.2 :=
  RelativeDiskIsotopy.difference_angle _ _ (replacement_angle N) (plain_angle N) x

theorem plain_fixed (x : Torus) (hx : x.2∉openArc N.ε) :
    plain N x=x := by
  obtain ⟨s,hs,he⟩ := AddCircle.eq_coe_Ico (meridianParam.symm x.2)
  have hw : meridianParam (s:AddCircle (4:ℝ))=x.2 := by
    rw [he,meridianParam.apply_symm_apply]
  have ho : s≤2-N.ε ∨ 2+N.ε≤s := by
    by_contra hn
    push_neg at hn
    exact hx ⟨s,abs_lt.mpr ⟨by linarith,by linarith⟩,hw⟩
  apply exterior_fixed
  rw [← hw]
  exact localFactor_off _ _ _ N.M.order hs ho

theorem difference_fixed (x : Torus) (hx : x.2∉openArc N.ε) : difference N x=x := by
  have he : (replacement N).symm x=x := by
    apply (replacement N).injective
    rw [Homeomorph.apply_symm_apply,replacement_fixed N x hx]
  change plain N ((replacement N).symm x)=x
  rw [he,plain_fixed N x hx]

def redMotion (t : Time) : BidiskBoundary ≃ₜ BidiskBoundary :=
  extend (difference N) (difference_boundary N) (difference_angle N) t

theorem redMotion_start (x : BidiskBoundary) : redMotion N zeroTime x=x :=
  extend_start _ _ _ _
theorem redMotion_joint :
    Continuous (fun p : Time × BidiskBoundary => redMotion N p.1 p.2) :=
  extend_joint _ _ _

theorem redMotion_output (x : Torus) :
    redMotion N oneTime (leftEmbedding (replacement N x))=leftEmbedding (plain N x) := by
  rw [redMotion,extend_end_left]
  change leftEmbedding (plain N ((replacement N).symm (replacement N x)))=_
  rw [Homeomorph.symm_apply_apply]

theorem redMotion_retained (t : Time) (x : Torus) (hx : x.2∉openArc N.ε) :
    redMotion N t (leftEmbedding x)=leftEmbedding x :=
  extend_fixed _ _ _ _ (difference_fixed N) t x hx

theorem redMotion_filler (t : Time) (x : Torus) :
    redMotion N t (rightEmbedding x)=rightEmbedding x :=
  extend_right _ _ _ _ _

/-- On the independently restored physical sphere this is a genuine
ambient isotopy comparing the full actual red replacement core with the
plain checker-twist core. The whole complementary angular region and
the restored filling torus stay fixed. -/
def physicalMotion (t : Time) : Sphere3 ≃ₜ Sphere3 :=
  (originalSphere N.R).symm.trans ((redMotion N t).trans (originalSphere N.R))

theorem conjugated_joint {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T] (G : X ≃ₜ Y) (F : T × Y → Y) (hF : Continuous F) :
    Continuous (fun p : T × X => G.symm (F (p.1,G p.2))) :=
  G.symm.continuous.comp (hF.comp
    (continuous_fst.prodMk (G.continuous.comp continuous_snd)))

theorem physicalMotion_joint :
    Continuous (fun p : Time × Sphere3 => physicalMotion N p.1 p.2) :=
  conjugated_joint (originalSphere N.R).symm
    (fun p : Time × BidiskBoundary => redMotion N p.1 p.2) (redMotion_joint N)

theorem physicalMotion_start (x : Sphere3) : physicalMotion N zeroTime x=x := by
  change originalSphere N.R (redMotion N zeroTime ((originalSphere N.R).symm x))=x
  rw [redMotion_start,Homeomorph.apply_symm_apply]

theorem physicalMotion_output :
    physicalMotion N oneTime '' (sourceSphere '' physicalTarget N)=
      originalSphere N.R '' (leftEmbedding '' (plain N '' sourceTorus N.R N.inside)) := by
  rw [target_image,← relative_replacement]
  ext p
  constructor
  · rintro ⟨_,⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    refine ⟨leftEmbedding (plain N x),⟨_,⟨x,hx,rfl⟩,rfl⟩,?_⟩
    change originalSphere N.R (leftEmbedding (plain N x))=
      originalSphere N.R (redMotion N oneTime
        ((originalSphere N.R).symm (originalSphere N.R (leftEmbedding (replacement N x)))))
    rw [Homeomorph.symm_apply_apply,redMotion_output]
  · rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    refine ⟨originalSphere N.R (leftEmbedding (replacement N x)),
      ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩,?_⟩
    change originalSphere N.R (redMotion N oneTime
      ((originalSphere N.R).symm (originalSphere N.R (leftEmbedding (replacement N x)))))=_
    rw [Homeomorph.symm_apply_apply,redMotion_output]

#print axioms extend_left
#print axioms extend_right
#print axioms cover_quotient
#print axioms extend_joint
#print axioms extend_start
#print axioms extend_fixed
#print axioms replacement_angle
#print axioms plain_boundary
#print axioms replacement_inverse_boundary
#print axioms difference_fixed
#print axioms redMotion_joint
#print axioms redMotion_output
#print axioms redMotion_retained
#print axioms redMotion_filler
#print axioms physicalMotion_joint
#print axioms physicalMotion_start
#print axioms physicalMotion_output
end KnotGeometry.RedRelativeIsotopy
