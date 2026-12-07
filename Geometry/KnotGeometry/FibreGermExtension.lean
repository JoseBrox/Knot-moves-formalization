import KnotGeometry.RelativeChartMotion
import Mathlib.Topology.Order.IntermediateValue

/-! Relative extension of increasing one-coordinate germs on compact boxes.
The middle fibre is kept exactly, the two tails are affine, and a
continuous transverse cutoff makes the whole map stationary on the
remaining faces. The inverse follows from compactness, not a local
ambient isotopy extension assumption. -/
noncomputable section
namespace KnotGeometry.FibreGermExtension
open Set
open scoped Topology
set_option maxHeartbeats 1500000

abbrev Interval (b : ℝ) := Icc (-b) b

def clip (a x : ℝ) : ℝ := max (-a) (min a x)

theorem clip_bounds (a : ℝ) (ha : 0<a) (x : ℝ) : clip a x∈Icc (-a) a :=
  ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clip_eq (a x : ℝ) (hx : x∈Icc (-a) a) : clip a x=x := by
  simp [clip,min_eq_right hx.2,max_eq_right hx.1]

theorem clip_strict (a : ℝ) (ha : 0<a) {x y : ℝ} (h : x<y) (hx : x<a) (hy : -a<y) :
    clip a x<clip a y := by
  unfold clip
  have h₁ : min a x<min a y := by rw [min_eq_right hx.le]; exact lt_min hx h
  have h₂ : -a<min a y := lt_min (by linarith) hy
  rw [max_eq_right h₂.le]
  exact max_lt h₂ h₁

variable {B : Type*} [TopologicalSpace B]
variable (a b : ℝ) (f : B × ℝ → ℝ)

def lowerSlope (p : B) : ℝ := (f (p,-a)+b)/(b-a)
def upperSlope (p : B) : ℝ := (b-f (p,a))/(b-a)
def extended (p : B) (x : ℝ) : ℝ :=
  f (p,clip a x)+lowerSlope a b f p*min 0 (x+a)+upperSlope a b f p*max 0 (x-a)

variable (ha : 0<a) (hab : a<b)
variable (hf : Continuous f)
variable (hmono : ∀ p : B, StrictMonoOn (fun x : ℝ => f (p,x)) (Icc (-a) a))
variable (hlo : ∀ p : B,-b<f (p,-a)) (hhi : ∀ p : B,f (p,a)<b)

include hf in
theorem extended_continuous : Continuous (fun q : B × ℝ => extended a b f q.1 q.2) := by
  unfold extended lowerSlope upperSlope clip
  fun_prop

theorem extended_middle (p : B) (x : ℝ) (hx : x∈Icc (-a) a) : extended a b f p x=f (p,x) := by
  rw [extended,clip_eq _ _ hx,min_eq_left (by linarith [hx.1] : 0≤x+a),max_eq_left (by linarith [hx.2] : x-a≤0)]
  ring

include ha hab in
theorem extended_left (p : B) : extended a b f p (-b) = -b := by
  unfold extended clip lowerSlope upperSlope
  rw [min_eq_right (by linarith : -b≤a),max_eq_left (by linarith : -b≤-a),
    min_eq_right (by linarith : -b+a≤0),max_eq_left (by linarith : -b-a≤0)]
  field_simp [ne_of_gt (sub_pos.mpr hab)] <;> ring

include ha hab in
theorem extended_right (p : B) : extended a b f p b=b := by
  unfold extended clip lowerSlope upperSlope
  rw [min_eq_left hab.le,max_eq_right (by linarith : -a≤a),
    min_eq_left (by linarith : 0≤b+a),max_eq_right (by linarith : 0≤b-a)]
  field_simp [ne_of_gt (sub_pos.mpr hab)] <;> ring

include ha hab hmono hlo hhi in
theorem extended_strict (p : B) : StrictMono (extended a b f p) := by
  intro x y hxy
  have hl : 0<lowerSlope a b f p := div_pos (by linarith [hlo p]) (sub_pos.mpr hab)
  have hu : 0<upperSlope a b f p := div_pos (by linarith [hhi p]) (sub_pos.mpr hab)
  have hcl : clip a x≤clip a y := max_le_max_left _ (min_le_min_left _ hxy.le)
  have h₁ := (hmono p).monotoneOn (clip_bounds a ha x) (clip_bounds a ha y) hcl
  have h₂ := mul_le_mul_of_nonneg_left (min_le_min_left (0:ℝ) (add_le_add_right hxy.le a)) hl.le
  have h₃ := mul_le_mul_of_nonneg_left (max_le_max_left (0:ℝ) (sub_le_sub_right hxy.le a)) hu.le
  unfold extended
  by_cases hy : y≤-a
  · have hh : min 0 (x+a)<min 0 (y+a) := by
      rw [min_eq_right (by linarith : x+a≤0),min_eq_right (by linarith : y+a≤0)]
      linarith
    have hs := mul_lt_mul_of_pos_left hh hl
    linarith
  · by_cases hx : a≤x
    · have hh : max 0 (x-a)<max 0 (y-a) := by
        rw [max_eq_right (by linarith : 0≤x-a),max_eq_right (by linarith : 0≤y-a)]
        linarith
      have hs := mul_lt_mul_of_pos_left hh hu
      linarith
    · have hh := hmono p (clip_bounds a ha x) (clip_bounds a ha y) (clip_strict a ha hxy (lt_of_not_ge hx) (lt_of_not_ge hy))
      linarith

variable (weight : B → ℝ) (hweight : Continuous weight) (hweightb : ∀ p,0≤weight p ∧ weight p≤1)

def blended (p : B) (x : ℝ) : ℝ := weight p*extended a b f p x+(1-weight p)*x

include hf hweight in
theorem blended_continuous : Continuous (fun q : B × ℝ => blended a b f weight q.1 q.2) := by
  unfold blended
  exact ((hweight.comp continuous_fst).mul (extended_continuous a b f hf)).add
    ((continuous_const.sub (hweight.comp continuous_fst)).mul continuous_snd)

include ha hab hmono hlo hhi hweightb in
theorem blended_strict (p : B) : StrictMono (blended a b f weight p) := by
  intro x y hxy
  by_cases h : weight p=0
  · simpa [blended,h] using hxy
  · have hpos : 0<weight p := lt_of_le_of_ne (hweightb p).1 (Ne.symm h)
    have h₁ := mul_lt_mul_of_pos_left (extended_strict a b f ha hab hmono hlo hhi p hxy) hpos
    have h₂ := mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.mpr (hweightb p).2)
    exact add_lt_add_of_lt_of_le h₁ h₂

include ha hab in
theorem blended_left (p : B) : blended a b f weight p (-b) = -b := by rw [blended,extended_left _ _ _ ha hab]; ring
include ha hab in
theorem blended_right (p : B) : blended a b f weight p b=b := by rw [blended,extended_right _ _ _ ha hab]; ring

theorem blended_middle (p : B) (x : ℝ) (hx : x∈Icc (-a) a) (hp : weight p=1) :
    blended a b f weight p x=f (p,x) := by rw [blended,hp,extended_middle _ _ _ _ _ hx]; ring

theorem blended_off (p : B) (x : ℝ) (hp : weight p=0) : blended a b f weight p x=x := by simp [blended,hp]

variable [CompactSpace B] [T2Space B]

include ha hab hmono hlo hhi hweightb in
theorem fibre_bounds (p : B) (x : Interval b) : blended a b f weight p x.val∈Icc (-b) b := by
  have h := (blended_strict a b f ha hab hmono hlo hhi weight hweightb p).monotone
  have hl := h x.property.1
  have hr := h x.property.2
  rw [blended_left a b f ha hab weight p] at hl
  rw [blended_right a b f ha hab weight p] at hr
  exact ⟨hl,hr⟩

def map (q : B × Interval b) : B × Interval b :=
  (q.1,⟨blended a b f weight q.1 q.2.val,fibre_bounds a b f ha hab hmono hlo hhi weight hweightb q.1 q.2⟩)

include hf hweight in
theorem map_continuous : Continuous (map a b f ha hab hmono hlo hhi weight hweightb) := by
  apply Continuous.prodMk continuous_fst
  apply Continuous.subtype_mk
  exact (blended_continuous a b f hf weight hweight).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

include hf hweight in
theorem map_bijective : Function.Bijective (map a b f ha hab hmono hlo hhi weight hweightb) := by
  constructor
  · rintro ⟨p,x⟩ ⟨q,y⟩ h
    have hp : p=q := congrArg Prod.fst h
    subst q
    have hh := congrArg (fun z : B × Interval b => z.2.val) h
    exact Prod.ext rfl (Subtype.ext ((blended_strict a b f ha hab hmono hlo hhi weight hweightb p).injective hh))
  · rintro ⟨p,y⟩
    have hb : -b≤b := by linarith
    have hc : Continuous (blended a b f weight p) :=
      (blended_continuous a b f hf weight hweight).comp (continuous_const.prodMk continuous_id)
    have hy : y.val∈Icc (blended a b f weight p (-b)) (blended a b f weight p b) := by
      rw [blended_left a b f ha hab weight p,blended_right a b f ha hab weight p]
      exact y.property
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc hb hc.continuousOn hy
    exact ⟨(p,⟨x,hx⟩),Prod.ext rfl (Subtype.ext he)⟩

def homeo : (B × Interval b) ≃ₜ (B × Interval b) :=
  (Equiv.ofBijective _ (map_bijective a b f ha hab hf hmono hlo hhi weight hweight hweightb)).toHomeomorphOfContinuousClosed
    (map_continuous a b f ha hab hf hmono hlo hhi weight hweight hweightb)
    (map_continuous a b f ha hab hf hmono hlo hhi weight hweight hweightb).isClosedMap

theorem homeo_middle (p : B) (x : Interval b) (hx : x.val∈Icc (-a) a) (hp : weight p=1) :
    (homeo a b f ha hab hf hmono hlo hhi weight hweight hweightb (p,x)).2.val=f (p,x.val) :=
  blended_middle a b f weight p x.val hx hp

theorem homeo_fixed (p : B) (x : Interval b) (hp : weight p=0 ∨ x.val= -b ∨ x.val=b) :
    homeo a b f ha hab hf hmono hlo hhi weight hweight hweightb (p,x)=(p,x) := by
  change map a b f ha hab hmono hlo hhi weight hweightb (p,x)=(p,x)
  refine Prod.ext ?_ ?_
  · rfl
  apply Subtype.ext
  change blended a b f weight p x.val=x.val
  rcases hp with h|h|h
  · exact blended_off a b f weight p x.val h
  · exact (congrArg (blended a b f weight p) h).trans ((blended_left a b f ha hab weight p).trans h.symm)
  · exact (congrArg (blended a b f weight p) h).trans ((blended_right a b f ha hab weight p).trans h.symm)

/-- A fibre whose prescribed germ is the identity remains the
identity on the entire larger interval, including both affine tails. -/
theorem homeo_identity_fibre (p : B) (x : Interval b)
    (h : ∀ t ∈ Icc (-a) a,f (p,t)=t) :
    homeo a b f ha hab hf hmono hlo hhi weight hweight hweightb (p,x)=(p,x) := by
  have hl : f (p,-a)= -a := h _ ⟨le_rfl,by linarith⟩
  have hu : f (p,a)=a := h _ ⟨by linarith,le_rfl⟩
  have hc : f (p,clip a x.val)=clip a x.val := h _ (clip_bounds a ha _)
  have he : extended a b f p x.val=x.val := by
    rw [extended,lowerSlope,upperSlope,hl,hu,hc,show (-a+b)/(b-a)=1 by
      rw [show -a+b=b-a by ring,div_self (ne_of_gt (sub_pos.mpr hab))],div_self (ne_of_gt (sub_pos.mpr hab)),one_mul,one_mul]
    rcases le_or_gt x.val (-a) with h₁|h₁
    · rw [clip,min_eq_right (by linarith : x.val≤a),max_eq_left h₁,min_eq_right (by linarith : x.val+a≤0),max_eq_left (by linarith : x.val-a≤0)]
      ring
    · rcases le_or_gt a x.val with h₂|h₂
      · rw [clip,min_eq_left h₂,max_eq_right (by linarith : -a≤a),min_eq_left (by linarith : 0≤x.val+a),max_eq_right (by linarith : 0≤x.val-a)]
        ring
      · rw [clip_eq _ _ ⟨h₁.le,h₂.le⟩,min_eq_left (by linarith : 0≤x.val+a),max_eq_left (by linarith : x.val-a≤0)]
        ring
  refine Prod.ext rfl (Subtype.ext ?_)
  change blended a b f weight p x.val=x.val
  rw [blended,he]
  ring

/-- The extension preserves a prescribed zero in any fibre even in
the transverse transition region. -/
theorem homeo_fixed_zero (p : B) (x : Interval b) (hx : x.val=0) (h : f (p,0)=0) :
    homeo a b f ha hab hf hmono hlo hhi weight hweight hweightb (p,x)=(p,x) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change blended a b f weight p x.val=x.val
  have hz : x.val∈Icc (-a) a := by rw [hx]; exact ⟨by linarith,ha.le⟩
  rw [blended,extended_middle _ _ _ _ _ hz,hx,h]
  ring

#print axioms homeo_identity_fibre
#print axioms homeo_fixed_zero
#print axioms extended_continuous
#print axioms extended_strict
#print axioms blended_strict
#print axioms homeo
#print axioms homeo_middle
#print axioms homeo_fixed
end KnotGeometry.FibreGermExtension
