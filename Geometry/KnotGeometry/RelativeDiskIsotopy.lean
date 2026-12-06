import KnotGeometry.RelativeExteriorConjugation
import KnotGeometry.PolygonCycle

/-! Fibrewise Alexander trick on the actual solid torus. The shrinking
radius is max(t,|z|), so the formula is globally defined even at t=0.
The normal coordinate is fixed on the whole boundary and the prescribed
angular complement. This compares different relative checker coordinate
choices without assuming a planar diagram classification theorem. -/
noncomputable section
namespace KnotGeometry.RelativeDiskIsotopy
open Set PolygonCycle
open scoped Topology

abbrev Parameter := Time × Torus

def scale (p : Parameter) : ℝ := max p.1.val ‖p.2.1.val‖
theorem scale_nonneg (p : Parameter) : 0≤scale p :=
  (norm_nonneg _).trans (le_max_right _ _)
theorem scale_le_one (p : Parameter) : scale p≤1 :=
  max_le p.1.property.2 (diskNorm p.2.1)
theorem scale_continuous : Continuous scale :=
  (continuous_subtype_val.comp continuous_fst).max
    ((continuous_subtype_val.comp continuous_snd.fst).norm)

def arg (p : Parameter) : Torus :=
  (diskOf ((scale p)⁻¹ • p.2.1.val) (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (scale_nonneg p))]
    by_cases h : scale p=0
    · simp [h]
    · rw [← div_eq_inv_mul]
      exact (div_le_one (lt_of_le_of_ne (scale_nonneg p) (Ne.symm h))).mpr (le_max_right _ _)),
   p.2.2)

theorem arg_continuousAt (p : Parameter) (h : scale p≠0) : ContinuousAt arg p := by
  have hz : ContinuousAt (fun q : Parameter => (scale q)⁻¹ • q.2.1.val) p :=
    (scale_continuous.continuousAt.inv₀ h).smul
      (continuous_subtype_val.comp continuous_snd.fst).continuousAt
  have hd : ContinuousAt (fun q : Parameter => (arg q).1) p :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hz
  exact hd.prodMk continuous_snd.snd.continuousAt

variable (H : Torus ≃ₜ Torus)

def first (p : Parameter) : ℂ := scale p • (H (arg p)).1.val

theorem first_bound (p : Parameter) : ‖first H p‖≤scale p := by
  unfold first
  rw [norm_smul,Real.norm_of_nonneg (scale_nonneg p)]
  exact mul_le_of_le_one_right (scale_nonneg p) (diskNorm (H (arg p)).1)

theorem first_continuous : Continuous (first H) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : scale p=0
  · have hz : first H p=0 := by
      apply norm_eq_zero.mp
      exact le_antisymm ((first_bound H p).trans_eq hp) (norm_nonneg _)
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
      (show ContinuousAt scale p from scale_continuous.continuousAt) ε hε
    refine ⟨δ,hδ,?_⟩
    intro q hq
    have hh := hd hq
    rw [hp,Real.dist_eq,sub_zero,abs_of_nonneg (scale_nonneg q)] at hh
    rw [hz,dist_zero_right]
    exact (first_bound H q).trans_lt hh
  · exact scale_continuous.continuousAt.smul
      ((continuous_subtype_val.comp continuous_fst).continuousAt.comp
        ((H.continuous.continuousAt).comp (arg_continuousAt p hp)))

def value (p : Parameter) : Torus :=
  (diskOf (first H p) ((first_bound H p).trans (scale_le_one p)),p.2.2)

theorem value_continuous : Continuous (value H) :=
  ((first_continuous H).subtype_mk _).prodMk continuous_snd.snd

variable (hH : ∀ v w : Circle,H (asDisk v,w)=(asDisk v,w))
variable (hangle : ∀ x : Torus,(H x).2=x.2)

include hH in
theorem boundary_disk (z : Disk) (w : Circle) (hz : ‖z.val‖=1) :
    H (z,w)=(z,w) := by
  let v : Circle := circleOf z.val hz
  have he : asDisk v=z := Subtype.ext rfl
  rw [← he]
  exact hH v w

include hH in
theorem value_outer (t : Time) (x : Torus) (hx : t.val≤‖x.1.val‖) :
    value H (t,x)=x := by
  have he : scale (t,x)=‖x.1.val‖ := max_eq_right hx
  by_cases hz : ‖x.1.val‖=0
  · apply Prod.ext
    · apply Subtype.ext
      change scale (t,x) • (H (arg (t,x))).1.val=x.1.val
      rw [he,hz,zero_smul,norm_eq_zero.mp hz]
    · rfl
  · have ha : ‖(arg (t,x)).1.val‖=1 := by
      change ‖(scale (t,x))⁻¹ • x.1.val‖=1
      rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hz]
    have hb : H (arg (t,x))=arg (t,x) := boundary_disk H hH _ _ ha
    apply Prod.ext
    · apply Subtype.ext
      change scale (t,x) • (H (arg (t,x))).1.val=x.1.val
      rw [hb]
      change scale (t,x) • ((scale (t,x))⁻¹ • x.1.val)=_
      rw [smul_smul,he,mul_inv_cancel₀ hz,one_smul]
    · rfl

theorem value_inner_bound (t : Time) (x : Torus) (hx : ‖x.1.val‖≤t.val) :
    ‖(value H (t,x)).1.val‖≤t.val := by
  have h := first_bound H (t,x)
  change ‖(value H (t,x)).1.val‖≤max t.val ‖x.1.val‖ at h
  rwa [max_eq_left hx] at h

include hangle in
theorem arg_value_inner (t : Time) (ht : 0<t.val) (x : Torus)
    (hx : ‖x.1.val‖≤t.val) :
    arg (t,value H (t,x))=H (arg (t,x)) := by
  have h₀ : scale (t,x)=t.val := max_eq_left hx
  have h₁ : scale (t,value H (t,x))=t.val :=
    max_eq_left (value_inner_bound H t x hx)
  apply Prod.ext
  · apply Subtype.ext
    change (scale (t,value H (t,x)))⁻¹ •
      (scale (t,x) • (H (arg (t,x))).1.val)=_
    rw [h₁,h₀,smul_smul,inv_mul_cancel₀ ht.ne',one_smul]
  · change x.2=(H (arg (t,x))).2
    rw [hangle]
    rfl

include hH in
theorem value_start (x : Torus) : value H (zeroTime,x)=x :=
  value_outer H hH zeroTime x (norm_nonneg _)

include hangle in
theorem value_end (x : Torus) : value H (oneTime,x)=H x := by
  have he : scale (oneTime,x)=1 := max_eq_left (diskNorm x.1)
  have ha : arg (oneTime,x)=x := by
    apply Prod.ext
    · apply Subtype.ext
      change (scale (oneTime,x))⁻¹ • x.1.val=x.1.val
      rw [he,inv_one,one_smul]
    · rfl
  apply Prod.ext
  · apply Subtype.ext
    change scale (oneTime,x) • (H (arg (oneTime,x))).1.val=(H x).1.val
    rw [he,ha,one_smul]
  · exact (hangle x).symm

include hH in
theorem inverse_boundary (v w : Circle) : H.symm (asDisk v,w)=(asDisk v,w) :=
  RelativeExteriorConjugation.boundary_inverse H hH v w

include hangle in
theorem inverse_angle (x : Torus) : (H.symm x).2=x.2 := by
  have he := hangle (H.symm x)
  rw [Homeomorph.apply_symm_apply] at he
  exact he.symm

include hH hangle in
theorem value_inverse (t : Time) (x : Torus) :
    value H.symm (t,value H (t,x))=x := by
  by_cases h₀ : t=zeroTime
  · subst t
    rw [value_start H hH,value_start H.symm (inverse_boundary H hH)]
  · have ht : 0<t.val := lt_of_le_of_ne t.property.1
      (fun he => h₀ (Subtype.ext he.symm))
    by_cases hx : ‖x.1.val‖≤t.val
    · have h₁ : scale (t,x)=t.val := max_eq_left hx
      have h₂ : scale (t,value H (t,x))=t.val :=
        max_eq_left (value_inner_bound H t x hx)
      apply Prod.ext
      · apply Subtype.ext
        change scale (t,value H (t,x)) •
          (H.symm (arg (t,value H (t,x)))).1.val=x.1.val
        rw [arg_value_inner H hangle t ht x hx,Homeomorph.symm_apply_apply,h₂]
        change t.val • ((scale (t,x))⁻¹ • x.1.val)=_
        rw [h₁,smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
      · rfl
    · have h := le_of_lt (lt_of_not_ge hx)
      rw [value_outer H hH t x h,value_outer H.symm (inverse_boundary H hH) t x h]

def motion (t : Time) : Torus ≃ₜ Torus where
  toFun x := value H (t,x)
  invFun x := value H.symm (t,x)
  left_inv := value_inverse H hH hangle t
  right_inv := by
    intro x
    exact value_inverse H.symm (inverse_boundary H hH) (inverse_angle H hangle) t x
  continuous_toFun := (value_continuous H).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (value_continuous H.symm).comp (continuous_const.prodMk continuous_id)

theorem motion_joint : Continuous (fun p : Parameter => motion H hH hangle p.1 p.2) :=
  value_continuous H

theorem motion_inverse_joint :
    Continuous (fun p : Parameter => (motion H hH hangle p.1).symm p.2) :=
  value_continuous H.symm

theorem motion_start (x : Torus) : motion H hH hangle zeroTime x=x := value_start H hH x
theorem motion_end (x : Torus) : motion H hH hangle oneTime x=H x := value_end H hangle x

theorem motion_boundary (t : Time) (v w : Circle) :
    motion H hH hangle t (asDisk v,w)=(asDisk v,w) := by
  apply value_outer H hH
  change t.val≤‖v.val‖
  rw [circleNorm]
  exact t.property.2

theorem motion_angle (t : Time) (x : Torus) : (motion H hH hangle t x).2=x.2 := rfl

theorem motion_fixed (A : Set Circle) (hf : ∀ x : Torus,x.2∉A → H x=x)
    (t : Time) (x : Torus) (hx : x.2∉A) :
    motion H hH hangle t x=x := by
  change value H (t,x)=x
  have he : H (arg (t,x))=arg (t,x) := hf _ hx
  by_cases hz : scale (t,x)=0
  · have h : ‖x.1.val‖=0 := le_antisymm ((le_max_right t.val _).trans_eq hz) (norm_nonneg _)
    apply Prod.ext
    · apply Subtype.ext
      change scale (t,x) • (H (arg (t,x))).1.val=x.1.val
      rw [hz,zero_smul,norm_eq_zero.mp h]
    · rfl
  · apply Prod.ext
    · apply Subtype.ext
      change scale (t,x) • (H (arg (t,x))).1.val=x.1.val
      rw [he]
      change scale (t,x) • ((scale (t,x))⁻¹ • x.1.val)=_
      rw [smul_smul,mul_inv_cancel₀ hz,one_smul]
    · rfl

section Comparison
variable (F G : Torus ≃ₜ Torus)
variable (hF : ∀ x : Torus,(F x).2=x.2) (hG : ∀ x : Torus,(G x).2=x.2)
variable (hb : ∀ v w : Circle,F (asDisk v,w)=G (asDisk v,w))
variable (hFb : ∀ v w : Circle,‖(F.symm (asDisk v,w)).1.val‖=1)

/-- The transition acts on the two actual *output* representatives. -/
def difference : Torus ≃ₜ Torus := F.symm.trans G

include hb hFb in
theorem difference_boundary (v w : Circle) :
    difference F G (asDisk v,w)=(asDisk v,w) := by
  let x := F.symm (asDisk v,w)
  have hn : ‖x.1.val‖=1 := hFb v w
  let c : Circle := circleOf x.1.val hn
  have he : (asDisk c,x.2)=x := Prod.ext (Subtype.ext rfl) rfl
  have hh := hb c x.2
  rw [he] at hh
  change G (F.symm (asDisk v,w))=_
  rw [← hh]
  exact F.apply_symm_apply _

include hF hG in
theorem difference_angle (x : Torus) : (difference F G x).2=x.2 := by
  change (G (F.symm x)).2=x.2
  rw [hG,inverse_angle F hF]

def comparison (t : Time) : Torus ≃ₜ Torus :=
  motion (difference F G) (difference_boundary F G hb hFb) (difference_angle F G hF hG) t

theorem comparison_start (x : Torus) : comparison F G hF hG hb hFb zeroTime (F x)=F x :=
  motion_start _ _ _ _

theorem comparison_end (x : Torus) : comparison F G hF hG hb hFb oneTime (F x)=G x := by
  rw [comparison,motion_end]
  change G (F.symm (F x))=G x
  rw [Homeomorph.symm_apply_apply]

theorem comparison_joint : Continuous (fun p : Parameter => comparison F G hF hG hb hFb p.1 p.2) :=
  motion_joint _ _ _

theorem comparison_boundary (t : Time) (v w : Circle) :
    comparison F G hF hG hb hFb t (asDisk v,w)=(asDisk v,w) :=
  motion_boundary _ _ _ _ _ _

theorem comparison_fixed (A : Set Circle)
    (hf : ∀ x : Torus,x.2∉A → F x=x)
    (hg : ∀ x : Torus,x.2∉A → G x=x)
    (t : Time) (x : Torus) (hx : x.2∉A) :
    comparison F G hF hG hb hFb t x=x := by
  apply motion_fixed _ _ _ A _ t x hx
  intro y hy
  have he : F.symm y=y := by
    apply F.injective
    rw [Homeomorph.apply_symm_apply,hf y hy]
  change G (F.symm y)=y
  rw [he,hg y hy]
end Comparison

#print axioms difference_boundary
#print axioms comparison_start
#print axioms comparison_end
#print axioms comparison_joint
#print axioms comparison_boundary
#print axioms comparison_fixed

#print axioms first_bound
#print axioms first_continuous
#print axioms value_outer
#print axioms arg_value_inner
#print axioms value_inverse
#print axioms motion_joint
#print axioms motion_inverse_joint
#print axioms motion_start
#print axioms motion_end
#print axioms motion_boundary
#print axioms motion_fixed
end KnotGeometry.RelativeDiskIsotopy
