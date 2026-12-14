import KnotGeometry.CoreExteriorFraming
import KnotGeometry.MiterTube

/-! Cofinal concentric restrictions of independently chosen tubes with the
same core, and comparison of their peripheral maps on the common core
complement. No product structure of the region between the tori is assumed. -/
noncomputable section
namespace KnotGeometry.NestedPeripheralComparison
open Set FramedTubes FramingCoordinates CoreExteriorFraming CoreTubeFilling
open BoundaryDegree GlobalFraming
open TubeBoundaryCharacter (shrink shrink_continuous shrink_zero shrink_one homotopy_correction)
open SolidTorusExtension IntrinsicLongitude
open scoped Topology
set_option maxHeartbeats 1500000

variable {X : Type*} [TopologicalSpace X] [T2Space X]
variable (L Q : FramedTubes X Unit) (hcore : coreSet L=coreSet Q)

include hcore in
/-- The complete small tube, not just its boundary, fits in the open
interior of the other tube. -/
theorem fit : ∃ r : ℝ, ∃ hr : 0<r, ∃ hr' : r<1,
    ∀ x : Torus,Q.tube () (coreMap r hr hr' x)∈L.removed := by
  let F (p : ℝ × Torus) := Q.tube () (shrink (clamp p.1) p.2)
  have hF : Continuous F := (Q.continuous_tube ()).comp
    (shrink_continuous.comp ((clamp_continuous.comp continuous_fst).prodMk continuous_snd))
  let bad := F ⁻¹' L.removedᶜ
  have hbad : IsClosed bad := L.removed_open.isClosed_compl.preimage hF
  have hzero (x : Torus) : (0,x)∉bad := by
    change ¬¬ F (0,x)∈L.removed
    apply not_not.mpr
    unfold F
    change Q.tube () (shrink (clamp 0) x)∈L.removed
    rw [clamp_lo,show shrink lo x=(zeroDisk,x.2) from shrink_zero x]
    apply core_removed L
    rw [hcore]
    exact ⟨x.2,rfl⟩
  obtain ⟨e,he,hfit⟩ := MiterTube.small_parameter bad hbad hzero
  let r := min (e/2) (1/2)
  have hr : 0<r := lt_min (by positivity) (by norm_num)
  have hr' : r<1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨r,hr,hr',?_⟩
  intro x
  have h := hfit r (by rw [abs_of_pos hr]; exact (min_le_left _ _).trans_lt (by linarith)) x
  change ¬¬ F (r,x)∈L.removed at h
  have h := Classical.not_not.mp h
  unfold F at h
  have heq : shrink (clamp r) x=coreMap r hr hr' x := by
    apply Prod.ext
    · apply Subtype.ext
      change (clamp r).val • x.1.val=r • x.1.val
      rw [clamp_mem r ⟨hr.le,hr'.le⟩]
    · rfl
  rw [heq] at h
  exact h

/-- The exact common complement comparison is identity on ambient points. -/
def sameComp : Comp Q → Comp L := fun x => ⟨x.val,by rw [hcore]; exact x.property⟩
theorem sameComp_continuous : Continuous (sameComp L Q hcore) := continuous_subtype_val.subtype_mk _

def boundaryMap (L : FramedTubes X Unit) : Boundary → Comp L := exteriorIn L ∘ peripheral L

theorem boundaryMap_continuous (L : FramedTubes X Unit) : Continuous (boundaryMap L) :=
  (exteriorIn_continuous L).comp (peripheral_continuous L)

variable (r : ℝ) (hr : 0<r) (hr' : r<1)

/-- Interpolate from the original peripheral torus to a smaller one,
never meeting the common core. -/
def radius (s : Interval) : ℝ := (1-s.val)+s.val*r

include hr hr' in
theorem radius_pos (s : Interval) : 0<radius r s := by
  have hh : r≤radius r s := by unfold radius; nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr hr'.le)]
  exact hr.trans_le hh

include hr' in
theorem radius_le (s : Interval) : radius r s≤1 := by
  unfold radius
  nlinarith [mul_nonneg s.property.1 (sub_nonneg.mpr hr'.le)]

def annulus (s : Interval) (b : Boundary) : Torus :=
  (diskOf (radius r s • b.1.val) (by
    rw [norm_smul,Real.norm_of_nonneg (radius_pos r hr hr' s).le,circleNorm,mul_one]
    exact radius_le r hr' s),b.2)

theorem annulus_continuous : Continuous (fun p : Interval × Boundary => annulus r hr hr' p.1 p.2) := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul
      (continuous_subtype_val.comp continuous_snd.fst)
  · exact continuous_snd.snd

def radial (s : Interval) (b : Boundary) : Comp Q :=
  ⟨Q.tube () (annulus r hr hr' s b),by
    rintro ⟨w,he⟩
    have h := congrArg (fun x : Torus => ‖x.1.val‖) (Q.injective_tube () he)
    change ‖zeroDisk.val‖=‖radius r s • b.1.val‖ at h
    rw [norm_smul,Real.norm_of_nonneg (radius_pos r hr hr' s).le,circleNorm,mul_one] at h
    have hz : ‖zeroDisk.val‖=0 := by simp [zeroDisk,diskOf]
    rw [hz] at h
    exact (radius_pos r hr hr' s).ne' h.symm⟩

theorem radial_continuous : Continuous (fun p : Interval × Boundary => radial Q r hr hr' p.1 p.2) :=
  ((Q.continuous_tube ()).comp (annulus_continuous r hr hr')).subtype_mk _

theorem radial_lo (b : Boundary) : radial Q r hr hr' lo b=boundaryMap Q b := by
  apply Subtype.ext
  change Q.tube () (annulus r hr hr' lo b)=Q.tube () (fillingInclusion b)
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    change radius r lo • b.1.val=b.1.val
    simp [radius,lo]
  · rfl

theorem radial_hi (b : Boundary) : radial Q r hr hr' hi b=scaledBoundary Q r hr hr' b := by
  apply Subtype.ext
  change Q.tube () (annulus r hr hr' hi b)=Q.tube () (coreMap r hr hr' (fillingInclusion b))
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    change radius r hi • b.1.val=r • b.1.val
    simp [radius,hi]
  · rfl

variable (hfit : ∀ x : Torus,Q.tube () (coreMap r hr hr' x)∈L.removed)

def inner (b : Boundary) : ↥(support L) :=
  ⟨sameComp L Q hcore (scaledBoundary Q r hr hr' b),by
    obtain ⟨i,t,ht,he⟩ := (mem_removed L _).mp (hfit (fillingInclusion b))
    cases i
    exact ⟨t,he⟩⟩

theorem inner_continuous : Continuous (inner L Q hcore r hr hr' hfit) := by
  apply Continuous.subtype_mk
  exact (sameComp_continuous L Q hcore).comp
    (by rw [show scaledBoundary Q r hr hr' =radial Q r hr hr' hi from funext (radial_hi Q r hr hr') |>.symm];
        exact (radial_continuous Q r hr hr').comp (continuous_const.prodMk continuous_id))

/-- The actual angular coordinates of the small peripheral torus in the
other tube. This is a continuous map, not claimed to be a torus homeomorphism. -/
def transition (b : Boundary) : Boundary := polarBoundary L (inner L Q hcore r hr hr' hfit b)

theorem transition_continuous : Continuous (transition L Q hcore r hr hr' hfit) :=
  (polarBoundary_continuous L).comp (inner_continuous L Q hcore r hr hr' hfit)

/-- Radial extension within the outer tube of a point in its punctured interior. -/
def outward (s : Interval) (x : ↥(support L)) : Comp L :=
  let t := coord L x
  let u := polarBoundary L x
  let a := (1-s.val)*‖t.1.val‖+s.val
  have ha : 0<a := by
    have ht := norm_pos_iff.mpr (coord_ne L x)
    have h := mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr (diskNorm t.1))
    change 0<(1-s.val)*‖t.1.val‖+s.val
    by_cases hs : s.val=1
    · rw [hs]; norm_num
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne s.property.2 hs)) ht) s.property.1
  have ha' : a≤1 := by
    dsimp [a]
    nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr (diskNorm t.1))]
  ⟨L.tube () (diskOf (a • u.1.val) (by rw [norm_smul,Real.norm_of_nonneg ha.le,circleNorm,mul_one]; exact ha'),u.2),by
    rintro ⟨w,he⟩
    have h := congrArg (fun p : Torus => ‖p.1.val‖) (L.injective_tube () he)
    change ‖zeroDisk.val‖=‖a • u.1.val‖ at h
    rw [norm_smul,Real.norm_of_nonneg ha.le,circleNorm,mul_one] at h
    have hz : ‖zeroDisk.val‖=0 := by simp [zeroDisk,diskOf]
    rw [hz] at h
    exact ha.ne' h.symm⟩

theorem outward_continuous : Continuous (fun p : Interval × ↥(support L) => outward L p.1 p.2) := by
  apply Continuous.subtype_mk
  apply (L.continuous_tube ()).comp
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_subtype_val.comp (continuous_fst.comp ((coord_continuous L).comp continuous_snd))).norm)).add
      (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (continuous_fst.comp ((polarBoundary_continuous L).comp continuous_snd)))
  · exact continuous_snd.comp ((polarBoundary_continuous L).comp continuous_snd)

theorem outward_lo (x : ↥(support L)) : outward L lo x=x.val := by
  apply Subtype.ext
  change L.tube () (diskOf (((1-lo.val)*‖(coord L x).1.val‖+lo.val) • (polarBoundary L x).1.val) _,(polarBoundary L x).2)=x.val.val
  rw [← coord_value L x]
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    change ((1-lo.val)*‖(coord L x).1.val‖+lo.val) • ((coord L x).1.val / (‖(coord L x).1.val‖:ℂ))=(coord L x).1.val
    simp only [lo,sub_zero,one_mul,add_zero,Complex.real_smul]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (coord_ne L x)))]
  · rfl

theorem outward_hi (x : ↥(support L)) : outward L hi x=boundaryMap L (polarBoundary L x) := by
  apply Subtype.ext
  change L.tube () (diskOf (((1-hi.val)*‖(coord L x).1.val‖+hi.val) • (polarBoundary L x).1.val) _,(polarBoundary L x).2)=L.tube () (fillingInclusion (polarBoundary L x))
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    change ((1-hi.val)*‖(coord L x).1.val‖+hi.val) • (polarBoundary L x).1.val=(polarBoundary L x).1.val
    simp [hi]
  · rfl

/-- All characters on the common complement have the same degrees on
homotopic maps. Here the two homotopies are the exact concentric
restriction and the actual radial projection in the other tube. -/
theorem compare_character (F : Comp L → Circle) (hF : Continuous F) :
    ∃ a : Boundary → ℝ, Continuous a ∧ ∀ b,
      F (sameComp L Q hcore (boundaryMap Q b))=
      F (boundaryMap L (transition L Q hcore r hr hr' hfit b))*unitExp (a b) := by
  let H (p : Interval × Boundary) := F (sameComp L Q hcore (radial Q r hr hr' p.1 p.2))
  have hH : Continuous H := hF.comp ((sameComp_continuous L Q hcore).comp (radial_continuous Q r hr hr'))
  obtain ⟨a,ha,hea⟩ := homotopy_correction H hH
  let G (p : Interval × Boundary) := F (outward L p.1 (inner L Q hcore r hr hr' hfit p.2))
  have hG : Continuous G := hF.comp ((outward_continuous L).comp (continuous_fst.prodMk ((inner_continuous L Q hcore r hr hr' hfit).comp continuous_snd)))
  obtain ⟨b,hb,heb⟩ := homotopy_correction G hG
  refine ⟨fun x => -(a x+b x),(ha.add hb).neg,?_⟩
  intro x
  have hea' := hea x
  have heb' := heb x
  change H (hi,x)=H (lo,x)*unitExp (a x) at hea'
  change G (hi,x)=G (lo,x)*unitExp (b x) at heb'
  have h0 : H (lo,x)=F (sameComp L Q hcore (boundaryMap Q x)) := by unfold H; rw [radial_lo]
  have h1 : H (hi,x)=G (lo,x) := by unfold H G; rw [radial_hi,outward_lo]; rfl
  have h2 : G (hi,x)=F (boundaryMap L (transition L Q hcore r hr hr' hfit x)) := by unfold G transition; rw [outward_hi]
  have he := (h2.symm.trans heb').trans (by rw [← h1,hea',h0])
  rw [mul_assoc,← unitExp_add] at he
  rw [he,mul_assoc,← unitExp_add,add_neg_cancel,show unitExp 0=1 by simp [unitExp],mul_one]

include hcore in
theorem fit_below (δ : ℝ) (hδ : 0<δ) : ∃ r : ℝ, ∃ hr : 0<r, ∃ hr' : r<1,
    r<δ ∧ ∀ x : Torus,Q.tube () (coreMap r hr hr' x)∈L.removed := by
  let F (p : ℝ × Torus) := Q.tube () (shrink (clamp p.1) p.2)
  have hF : Continuous F := (Q.continuous_tube ()).comp
    (shrink_continuous.comp ((clamp_continuous.comp continuous_fst).prodMk continuous_snd))
  let bad := F ⁻¹' L.removedᶜ
  have hbad : IsClosed bad := L.removed_open.isClosed_compl.preimage hF
  have hzero (x : Torus) : (0,x)∉bad := by
    change ¬¬ F (0,x)∈L.removed
    apply not_not.mpr
    unfold F
    change Q.tube () (shrink (clamp 0) x)∈L.removed
    rw [clamp_lo,show shrink lo x=(zeroDisk,x.2) from shrink_zero x]
    apply core_removed L
    rw [hcore]
    exact ⟨x.2,rfl⟩
  obtain ⟨e,he,hfit⟩ := MiterTube.small_parameter bad hbad hzero
  let r := min (min (e/2) (1/2)) (δ/2)
  have hr : 0<r := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have hr' : r<1 := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  refine ⟨r,hr,hr',(min_le_right _ _).trans_lt (by linarith),?_⟩
  intro x
  have h := hfit r (by rw [abs_of_pos hr]; exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))) x
  change ¬¬ F (r,x)∈L.removed at h
  have h := Classical.not_not.mp h
  unfold F at h
  have heq : shrink (clamp r) x=coreMap r hr hr' x := by
    apply Prod.ext
    · apply Subtype.ext
      change (clamp r).val • x.1.val=r • x.1.val
      rw [clamp_mem r ⟨hr.le,hr'.le⟩]
    · rfl
  rw [heq] at h
  exact h

#print axioms fit_below

#print axioms fit
#print axioms transition_continuous
#print axioms compare_character
end KnotGeometry.NestedPeripheralComparison
