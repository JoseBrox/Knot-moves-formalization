import KnotGeometry.Surgery
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Identify the meridional filling with the actual unit sphere in C².
First identify the quotient with the boundary of the bidisk, then
radially identify the two norm spheres. No topology is assigned using
the desired equivalence.
-/
noncomputable section

open Metric

namespace KnotGeometry

instance : CompactSpace Disk :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)

instance : CompactSpace Circle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)

def maxRadius (p : ℂ × ℂ) : ℝ := max ‖p.1‖ ‖p.2‖
abbrev BidiskBoundary := {p : ℂ × ℂ // maxRadius p = 1}

def leftEmbedding (x : Torus) : BidiskBoundary :=
  ⟨((x.1 : ℂ),(x.2 : ℂ)), by
    change max ‖(x.1 : ℂ)‖ ‖(x.2 : ℂ)‖ = 1
    rw [circleNorm,max_eq_right (diskNorm x.1)]⟩

def rightEmbedding (x : Torus) : BidiskBoundary :=
  ⟨((x.2 : ℂ),(x.1 : ℂ)), by
    change max ‖(x.2 : ℂ)‖ ‖(x.1 : ℂ)‖ = 1
    rw [circleNorm,max_eq_left (diskNorm x.1)]⟩

theorem continuous_leftEmbedding : Continuous leftEmbedding := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)

theorem continuous_rightEmbedding : Continuous rightEmbedding := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_snd).prodMk
    (continuous_subtype_val.comp continuous_fst)

def toBidisk : Filling meridional → BidiskBoundary :=
  Quot.lift (Sum.elim leftEmbedding rightEmbedding) (by
    intro x y h
    cases h
    rfl)

theorem continuous_toBidisk : Continuous toBidisk := by
  apply continuous_quot_lift
  exact continuous_sum_dom.mpr ⟨continuous_leftEmbedding,continuous_rightEmbedding⟩

theorem leftEmbedding_injective : Function.Injective leftEmbedding := by
  intro a b h
  apply Prod.ext
  · exact Subtype.ext (congrArg (fun x : BidiskBoundary => x.val.1) h)
  · exact Subtype.ext (congrArg (fun x : BidiskBoundary => x.val.2) h)

theorem rightEmbedding_injective : Function.Injective rightEmbedding := by
  intro a b h
  apply Prod.ext
  · exact Subtype.ext (congrArg (fun x : BidiskBoundary => x.val.2) h)
  · exact Subtype.ext (congrArg (fun x : BidiskBoundary => x.val.1) h)

theorem seam_of_equal (a b : Torus) (h : leftEmbedding a = rightEmbedding b) :
    Quot.mk (Seam meridional fillingInclusion) (.inl a) =
      Quot.mk (Seam meridional fillingInclusion) (.inr b) := by
  let c : Boundary := (a.2,b.2)
  have ha : a = meridional c := by
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun x : BidiskBoundary => x.val.1) h)
    · rfl
  have hb : b = fillingInclusion c := by
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun x : BidiskBoundary => x.val.2) h).symm
    · rfl
  calc
    _ = Quot.mk _ (.inl (meridional c)) := congrArg (fun x : Torus => Quot.mk (Seam meridional fillingInclusion) (Sum.inl x)) ha
    _ = Quot.mk _ (.inr (fillingInclusion c)) := Quot.sound (Seam.join c)
    _ = _ := congrArg (fun x : Torus => Quot.mk (Seam meridional fillingInclusion) (Sum.inr x)) hb.symm

theorem toBidisk_injective : Function.Injective toBidisk := by
  intro a b
  refine Quot.inductionOn a (fun x => ?_)
  refine Quot.inductionOn b (fun y => ?_)
  intro h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have e : x = y := leftEmbedding_injective h
      rw [e]
    | inr y => exact seam_of_equal x y h
  | inr x =>
    cases y with
    | inl y => exact (seam_of_equal y x h.symm).symm
    | inr y =>
      have e : x = y := rightEmbedding_injective h
      rw [e]

def diskOf (z : ℂ) (h : ‖z‖ ≤ 1) : Disk :=
  ⟨z,by simpa [Metric.mem_closedBall,dist_zero_right] using h⟩

def circleOf (z : ℂ) (h : ‖z‖ = 1) : Circle :=
  ⟨z,by simpa [Metric.mem_sphere,dist_zero_right] using h⟩

theorem toBidisk_surjective : Function.Surjective toBidisk := by
  intro p
  have hp := p.property
  change max ‖p.val.1‖ ‖p.val.2‖ = 1 at hp
  have h₁ : ‖p.val.1‖ ≤ 1 := (le_max_left _ _).trans hp.le
  have h₂ : ‖p.val.2‖ ≤ 1 := (le_max_right _ _).trans hp.le
  rcases le_total ‖p.val.1‖ ‖p.val.2‖ with h | h
  · have e : ‖p.val.2‖ = 1 := by rwa [max_eq_right h] at hp
    refine ⟨Quot.mk _ (.inl (diskOf _ h₁,circleOf _ e)),?_⟩
    apply Subtype.ext
    rfl
  · have e : ‖p.val.1‖ = 1 := by rwa [max_eq_left h] at hp
    refine ⟨Quot.mk _ (.inr (diskOf _ h₂,circleOf _ e)),?_⟩
    apply Subtype.ext
    rfl

def meridionalBidisk : Filling meridional ≃ₜ BidiskBoundary :=
  (Equiv.ofBijective toBidisk ⟨toBidisk_injective,toBidisk_surjective⟩).toHomeomorphOfContinuousClosed
    continuous_toBidisk continuous_toBidisk.isClosedMap

/-- The standard Euclidean unit 3-sphere in C² = R⁴. -/
def sumSq (p : ℂ × ℂ) : ℝ := ‖p.1‖^2 + ‖p.2‖^2
abbrev Sphere3 := {p : ℂ × ℂ // sumSq p = 1}

def radius (p : ℂ × ℂ) : ℝ := Real.sqrt (sumSq p)

theorem sumSq_nonneg (p : ℂ × ℂ) : 0 ≤ sumSq p := by
  unfold sumSq
  positivity

theorem radius_sq (p : ℂ × ℂ) : radius p ^ 2 = sumSq p :=
  Real.sq_sqrt (sumSq_nonneg p)

theorem radius_positive (p : BidiskBoundary) : 0 < radius p.val := by
  apply Real.sqrt_pos.2
  have h := p.property
  change max ‖p.val.1‖ ‖p.val.2‖ = 1 at h
  rcases le_total ‖p.val.1‖ ‖p.val.2‖ with h' | h'
  · rw [max_eq_right h'] at h
    unfold sumSq
    rw [h]
    positivity
  · rw [max_eq_left h'] at h
    unfold sumSq
    rw [h]
    positivity

theorem max_positive (p : Sphere3) : 0 < maxRadius p.val := by
  by_contra h
  have h' : max ‖p.val.1‖ ‖p.val.2‖ ≤ 0 := le_of_not_gt h
  have h₁ : ‖p.val.1‖ = 0 := le_antisymm ((le_max_left _ _).trans h') (norm_nonneg _)
  have h₂ : ‖p.val.2‖ = 0 := le_antisymm ((le_max_right _ _).trans h') (norm_nonneg _)
  have hp := p.property
  unfold sumSq at hp
  rw [h₁,h₂] at hp
  norm_num at hp

theorem sumSq_scale (t : ℝ) (p : ℂ × ℂ) (ht : 0 ≤ t) :
    sumSq (t • p) = t^2 * sumSq p := by
  simp [sumSq,Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_of_nonneg ht]
  <;> ring

theorem max_scale (t : ℝ) (p : ℂ × ℂ) (ht : 0 ≤ t) :
    maxRadius (t • p) = t * maxRadius p := by
  simp only [maxRadius,Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_of_nonneg ht]
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h ht)]
  · rw [max_eq_left h,max_eq_left (mul_le_mul_of_nonneg_left h ht)]

theorem radius_scale (t : ℝ) (p : ℂ × ℂ) (ht : 0 ≤ t) :
    radius (t • p) = t * radius p := by
  unfold radius
  rw [sumSq_scale t p ht,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq_eq_abs,abs_of_nonneg ht]

def toSphere (p : BidiskBoundary) : Sphere3 :=
  ⟨(radius p.val)⁻¹ • p.val,by
    have h := radius_positive p
    rw [sumSq_scale _ _ (inv_nonneg.mpr h.le),← radius_sq p.val]
    field_simp [h.ne']⟩

def fromSphere (p : Sphere3) : BidiskBoundary :=
  ⟨(maxRadius p.val)⁻¹ • p.val,by
    have h := max_positive p
    rw [max_scale _ _ (inv_nonneg.mpr h.le)]
    exact inv_mul_cancel₀ h.ne'⟩

theorem from_to (p : BidiskBoundary) : fromSphere (toSphere p) = p := by
  apply Subtype.ext
  change (maxRadius ((radius p.val)⁻¹ • p.val))⁻¹ • ((radius p.val)⁻¹ • p.val) = p.val
  have h := radius_positive p
  rw [max_scale _ _ (inv_nonneg.mpr h.le),p.property,mul_one,inv_inv,smul_smul,
    mul_inv_cancel₀ h.ne',one_smul]

theorem to_from (p : Sphere3) : toSphere (fromSphere p) = p := by
  apply Subtype.ext
  change (radius ((maxRadius p.val)⁻¹ • p.val))⁻¹ • ((maxRadius p.val)⁻¹ • p.val) = p.val
  have h := max_positive p
  have hr : radius p.val = 1 := by unfold radius; rw [p.property,Real.sqrt_one]
  rw [radius_scale _ _ (inv_nonneg.mpr h.le),hr,mul_one,inv_inv,smul_smul,
    mul_inv_cancel₀ h.ne',one_smul]

theorem continuous_radius : Continuous radius := by
  unfold radius sumSq
  fun_prop

theorem continuous_maxRadius : Continuous maxRadius := by
  unfold maxRadius
  fun_prop

theorem continuous_toSphere : Continuous toSphere := by
  apply Continuous.subtype_mk
  exact (((continuous_radius.comp continuous_subtype_val).inv₀
    (fun p => (radius_positive p).ne')).smul continuous_subtype_val)

theorem continuous_fromSphere : Continuous fromSphere := by
  apply Continuous.subtype_mk
  exact (((continuous_maxRadius.comp continuous_subtype_val).inv₀
    (fun p => (max_positive p).ne')).smul continuous_subtype_val)

def radialHomeo : BidiskBoundary ≃ₜ Sphere3 where
  toFun := toSphere
  invFun := fromSphere
  left_inv := from_to
  right_inv := to_from
  continuous_toFun := continuous_toSphere
  continuous_invFun := continuous_fromSphere

def meridionalSphere : Filling meridional ≃ₜ Sphere3 :=
  meridionalBidisk.trans radialHomeo

def plusOneSphere : Filling plusOne ≃ₜ Sphere3 :=
  plusOneFillingHomeo.trans meridionalSphere

def minusOneSphere : Filling minusOne ≃ₜ Sphere3 :=
  minusOneFillingHomeo.trans meridionalSphere

#print axioms meridionalBidisk
#print axioms radialHomeo
#print axioms meridionalSphere
#print axioms plusOneSphere
#print axioms minusOneSphere

end KnotGeometry
