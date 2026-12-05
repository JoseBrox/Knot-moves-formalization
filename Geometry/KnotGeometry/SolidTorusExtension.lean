import KnotGeometry.DiskTwistTurn
import KnotGeometry.SlabMoves
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
Extend multiplication by a nonzero complex factor to an actual unit
disk, agreeing with the similarity on a smaller disk. The radial part
is the two-piece linear homeomorphism of [0,1] that sends a to b.

The circular parameter is the negative meridian direction in the
local under-to-over height coordinate. The exact PL multiplier of
DiskTwistRealization descends to that circle. These constructions do
not assume that the red graph-disk collar in the source is this model.
-/
noncomputable section

open Set ComplexConjugate

namespace KnotGeometry.SolidTorusExtension

open SlabMoves

def scale (a b r : ℝ) : ℝ :=
  (1-b)/(1-a)+(b-a)/((1-a)*max a r)

theorem scale_small {a b r : ℝ} (ha : 0 < a) (ha' : a < 1) (hr : r ≤ a) :
    scale a b r = b/a := by
  rw [scale,max_eq_left hr]
  field_simp [ha.ne',(sub_pos.mpr ha').ne']
  <;> ring

theorem scale_large {a b r : ℝ} (ha' : a < 1) (hr : a ≤ r) (hr' : 0 < r) :
    scale a b r*r = b+(1-b)*(r-a)/(1-a) := by
  rw [scale,max_eq_right hr]
  field_simp [hr'.ne',(sub_pos.mpr ha').ne']
  <;> ring

theorem scale_warp {a b r : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) : scale a b r*r = warp a b r := by
  by_cases h : r ≤ a
  · rw [scale_small ha ha' h,warp_lower ha ha' hr h]
  · have h' := (lt_of_not_ge h)
    rw [scale_large ha' h'.le (ha.trans h'),warp_upper ha ha' h'.le hr']

theorem warp_bounds {a b r : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    0 ≤ warp a b r ∧ warp a b r ≤ 1 := by
  by_cases h : r ≤ a
  · rw [warp_lower ha ha' hr h]
    refine ⟨mul_nonneg (div_nonneg hb.le ha.le) hr,?_⟩
    calc
      b/a*r ≤ b/a*a := mul_le_mul_of_nonneg_left h (div_nonneg hb.le ha.le)
      _ = b := by field_simp [ha.ne']
      _ ≤ 1 := hb'.le
  · have h' : a ≤ r := (lt_of_not_ge h).le
    rw [warp_upper ha ha' h' hr']
    have hp : 0 ≤ (1-b)*(r-a)/(1-a) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hb'.le) (sub_nonneg.mpr h')) (sub_nonneg.mpr ha'.le)
    have hq : (1-b)*(r-a)/(1-a) ≤ 1-b := by
      apply (div_le_iff₀ (sub_pos.mpr ha')).2
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hr' a) (sub_nonneg.mpr hb'.le)
    constructor <;> linarith

theorem scale_pos {a b r : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    0 < scale a b r := by
  by_cases h : r ≤ a
  · rw [scale_small ha ha' h]
    exact div_pos hb ha
  · have h' := lt_of_not_ge h
    have hpos : 0 < r := ha.trans h'
    have hh := scale_large (b:=b) ha' h'.le hpos
    have hp : 0 ≤ (1-b)*(r-a)/(1-a) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hb'.le) (sub_nonneg.mpr h'.le))
        (sub_nonneg.mpr ha'.le)
    by_contra hn
    have hn' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hpos.le
    linarith

def radialMap (a b : ℝ) (z : ℂ) : ℂ := (scale a b ‖z‖ : ℂ)*z

theorem radial_norm (a b : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) (z : Disk) :
    ‖radialMap a b z.val‖ = warp a b ‖z.val‖ := by
  rw [radialMap,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (scale_pos ha ha' hb hb' (norm_nonneg _) (diskNorm z)).le,
    scale_warp ha ha' (norm_nonneg _) (diskNorm z)]

def radialDisk (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (z : Disk) : Disk :=
  diskOf (radialMap a b z.val) (by
    rw [radial_norm a b ha ha' hb hb']
    exact (warp_bounds ha ha' hb hb' (norm_nonneg _) (diskNorm z)).2)

theorem radial_inverse (a b : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) (z : Disk) :
    radialDisk b a hb hb' ha ha' (radialDisk a b ha ha' hb hb' z) = z := by
  apply Subtype.ext
  change radialMap b a (radialMap a b z.val) = z.val
  by_cases hz : z.val=0
  · simp [radialMap,hz]
  have hr : 0 < ‖z.val‖ := norm_pos_iff.mpr hz
  have hn := radial_norm a b ha ha' hb hb' z
  have h₁ := scale_warp (b:=b) ha ha' hr.le (diskNorm z)
  have h₂ := scale_warp (b:=a) hb hb'
    (warp_bounds ha ha' hb hb' hr.le (diskNorm z)).1
    (warp_bounds ha ha' hb hb' hr.le (diskNorm z)).2
  rw [warp_inverse ha ha' hb hb'] at h₂
  have hprod : scale b a (warp a b ‖z.val‖)*scale a b ‖z.val‖ = 1 := by
    apply mul_right_cancel₀ hr.ne'
    calc
      _ = scale b a (warp a b ‖z.val‖)*(scale a b ‖z.val‖*‖z.val‖) := by ring
      _ = _ := by rw [h₁,h₂,one_mul]
  change (scale b a ‖radialMap a b z.val‖ : ℂ)*
    ((scale a b ‖z.val‖ : ℂ)*z.val)=z.val
  rw [hn,← mul_assoc,← Complex.ofReal_mul,hprod]
  simp

/-- Continuous dependence of radialMap on both marked radii and point,
    provided the first radius stays in (0,1). -/
theorem continuous_radial {X : Type*} [TopologicalSpace X]
    (a b : X → ℝ) (z : X → ℂ) (ha : Continuous a) (hb : Continuous b) (hz : Continuous z)
    (hp : ∀ x, 0 < a x ∧ a x < 1) :
    Continuous (fun x => radialMap (a x) (b x) (z x)) := by
  have hn : ∀ x, 1-a x ≠ 0 := fun x => (sub_pos.mpr (hp x).2).ne'
  have hm : ∀ x, max (a x) ‖z x‖ ≠ 0 := fun x =>
    ((hp x).1.trans_le (le_max_left _ _)).ne'
  have h : Continuous (fun x => scale (a x) (b x) ‖z x‖) := by
    unfold scale
    exact ((continuous_const.sub hb).div (continuous_const.sub ha) hn).add
      ((hb.sub ha).div ((continuous_const.sub ha).mul (ha.max hz.norm))
        (fun x => mul_ne_zero (hn x) (hm x)))
  exact (Complex.continuous_ofReal.comp h).mul hz

/-- Actual unit-disk radial reparametrizations varying along the circle. -/
def radialTorus (a : ℝ) (ha : 0<a) (ha' : a<1) (b : Circle → ℝ)
    (hc : Continuous b) (hb : ∀ w, 0 < b w ∧ b w < 1) : Torus ≃ₜ Torus where
  toFun := fun x => (radialDisk a (b x.2) ha ha' (hb x.2).1 (hb x.2).2 x.1,x.2)
  invFun := fun x => (radialDisk (b x.2) a (hb x.2).1 (hb x.2).2 ha ha' x.1,x.2)
  left_inv := fun x => Prod.ext (radial_inverse a _ ha ha' (hb x.2).1 (hb x.2).2 x.1) rfl
  right_inv := fun x => Prod.ext (radial_inverse _ a (hb x.2).1 (hb x.2).2 ha ha' x.1) rfl
  continuous_toFun := by
    apply Continuous.prodMk _ continuous_snd
    apply Continuous.subtype_mk
    exact continuous_radial (fun _ : Torus => a) (fun x => b x.2)
      (fun x => x.1.val) continuous_const (hc.comp continuous_snd)
      (continuous_subtype_val.comp continuous_fst) (fun _ => ⟨ha,ha'⟩)
  continuous_invFun := by
    apply Continuous.prodMk _ continuous_snd
    apply Continuous.subtype_mk
    exact continuous_radial (fun x : Torus => b x.2) (fun _ => a)
      (fun x => x.1.val) (hc.comp continuous_snd) continuous_const
      (continuous_subtype_val.comp continuous_fst) (fun x => hb x.2)

def unitFactor (c : ℂ) (h : c ≠ 0) : Circle :=
  circleOf (c/(‖c‖ : ℂ)) (by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg c)]
    exact div_self (norm_pos_iff.mpr h).ne')

theorem continuous_unitFactor {X : Type*} [TopologicalSpace X] (c : X → ℂ)
    (hc : Continuous c) (hn : ∀ x, c x ≠ 0) :
    Continuous (fun x => unitFactor (c x) (hn x)) := by
  apply Continuous.subtype_mk
  exact hc.div (Complex.continuous_ofReal.comp hc.norm) (fun x =>
    Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (hn x)).ne')

def phaseTorus (u : Circle → Circle) (hc : Continuous u) : Torus ≃ₜ Torus where
  toFun := fun x => (diskOf ((u x.2 : ℂ)*x.1.val) (by rw [norm_mul,circleNorm,one_mul]; exact diskNorm x.1),x.2)
  invFun := fun x => (diskOf (conj (u x.2 : ℂ)*x.1.val)
    (by rw [norm_mul,Complex.norm_conj,circleNorm,one_mul]; exact diskNorm x.1),x.2)
  left_inv := by
    intro x
    apply Prod.ext
    · apply Subtype.ext
      change conj (u x.2 : ℂ)*((u x.2 : ℂ)*x.1.val)=x.1.val
      rw [← mul_assoc,unit_conj_mul,one_mul]
    · rfl
  right_inv := by
    intro x
    apply Prod.ext
    · apply Subtype.ext
      change (u x.2 : ℂ)*(conj (u x.2 : ℂ)*x.1.val)=x.1.val
      rw [← mul_assoc,unit_mul_conj,one_mul]
    · rfl
  continuous_toFun := by
    exact (((continuous_subtype_val.comp (hc.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd
  continuous_invFun := by
    exact (((Complex.continuous_conj.comp (continuous_subtype_val.comp (hc.comp continuous_snd))).mul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd

/-- The extension is an actual solid-torus homeomorphism. It agrees
    with c(w) times the complex disk coordinate on radius ≤ a. -/
def extend (a : ℝ) (ha : 0<a) (ha' : a<1) (c : Circle → ℂ)
    (hc : Continuous c) (hn : ∀ w, c w ≠ 0) (hb : ∀ w, a*‖c w‖<1) : Torus ≃ₜ Torus :=
  (radialTorus a ha ha' (fun w => a*‖c w‖) (continuous_const.mul hc.norm)
    (fun w => ⟨mul_pos ha (norm_pos_iff.mpr (hn w)),hb w⟩)).trans
    (phaseTorus (fun w => unitFactor (c w) (hn w)) (continuous_unitFactor c hc hn))

theorem extend_core (a : ℝ) (ha : 0<a) (ha' : a<1) (c : Circle → ℂ)
    (hc : Continuous c) (hn : ∀ w, c w ≠ 0) (hb : ∀ w, a*‖c w‖<1)
    (x : Torus) (hr : ‖x.1.val‖ ≤ a) :
    (extend a ha ha' c hc hn hb x).1.val = c x.2*x.1.val := by
  change (c x.2/(‖c x.2‖ : ℂ))*((scale a (a*‖c x.2‖) ‖x.1.val‖ : ℂ)*x.1.val) = _
  rw [scale_small ha ha' hr]
  have h : a*‖c x.2‖/a = ‖c x.2‖ := by field_simp [ha.ne']
  rw [h]
  field_simp [Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (hn x.2)).ne'] <;> ring

theorem scale_boundary {a b : ℝ} (ha : 0<a) (ha' : a<1) :
    scale a b 1 = 1 := by
  have he := scale_large (b:=b) ha' ha'.le (by norm_num : (0:ℝ)<1)
  have hh : b+(1-b)*(1-a)/(1-a)=1 := by
    field_simp [(sub_pos.mpr ha').ne']
    <;> ring
  simpa [hh] using he

theorem extend_boundary (a : ℝ) (ha : 0<a) (ha' : a<1) (c : Circle → ℂ)
    (hc : Continuous c) (hn : ∀ w, c w ≠ 0) (hb : ∀ w, a*‖c w‖<1)
    (v w : Circle) :
    (extend a ha ha' c hc hn hb (asDisk v,w)).1.val =
      (c w/(‖c w‖ : ℂ))*(v : ℂ) := by
  change (c w/(‖c w‖ : ℂ))*((scale a (a*‖c w‖) ‖(v : ℂ)‖ : ℂ)*(v : ℂ)) = _
  rw [circleNorm,scale_boundary ha ha']
  simp

/-! The exact multiplier descends to the actual meridian circle. -/

open DiskTwistRealization

instance : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩

def conjugateCircle : Circle ≃ₜ Circle where
  toFun := fun w => circleOf (conj w.val) (by rw [Complex.norm_conj,circleNorm])
  invFun := fun w => circleOf (conj w.val) (by rw [Complex.norm_conj,circleNorm])
  left_inv := by intro w; apply Subtype.ext; simp [circleOf]
  right_inv := by intro w; apply Subtype.ext; simp [circleOf]
  continuous_toFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _

def meridianParam : AddCircle (4 : ℝ) ≃ₜ Circle :=
  (AddCircle.homeomorphCircle (by norm_num : (4:ℝ) ≠ 0)).trans conjugateCircle

theorem meridianParam_coord (s : ℝ) :
    (meridianParam (s : AddCircle (4 : ℝ))).val = conj (phase (Real.pi/2*s)) := by
  unfold meridianParam
  rw [Homeomorph.trans_apply,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
  change conj (Circle.exp (2*Real.pi/4*s) : ℂ)=_
  rw [Circle.coe_exp]
  unfold phase
  congr 2
  push_cast
  ring

def circleFactor (t : Time) (w : Circle) : ℂ :=
  AddCircle.liftIco (4:ℝ) 0 (fun s => homFactor t.val (1+s)) (meridianParam.symm w)

theorem circleFactor_value (t : Time) (s : ℝ) (h : s ∈ Ico (0:ℝ) 4) :
    circleFactor t (meridianParam (s : AddCircle (4:ℝ))) = homFactor t.val (1+s) := by
  rw [circleFactor,meridianParam.symm_apply_apply]
  exact AddCircle.liftIco_zero_coe_apply h

theorem continuous_circleFactor (t : Time) : Continuous (circleFactor t) := by
  have hc : Continuous (AddCircle.liftIco (4:ℝ) 0 (fun s => homFactor t.val (1+s))) := by
    apply AddCircle.liftIco_zero_continuous
    · rw [homFactor_left _ (by norm_num : (1:ℝ)+0≤1),
        homFactor_right _ (by norm_num : (5:ℝ)≤1+4)]
    · exact ((homFactor_continuous t.val).comp (continuous_const.add continuous_id)).continuousOn
  exact hc.comp meridianParam.symm.continuous

theorem circleFactor_nonzero (t : Time) (w : Circle) : circleFactor t w ≠ 0 := by
  obtain ⟨s,hs,he⟩ := AddCircle.eq_coe_Ico (meridianParam.symm w)
  have h : meridianParam (s : AddCircle (4:ℝ))=w := by rw [he,meridianParam.apply_symm_apply]
  rw [← h,circleFactor_value t s hs]
  exact homFactor_nonzero _ _ t.property.1 t.property.2

theorem circleFactor_start (s : ℝ) (h : s ∈ Ico (0:ℝ) 4) :
    circleFactor startTime (meridianParam (s : AddCircle (4:ℝ))) = factor (1+s) := by
  rw [circleFactor_value _ _ h]
  exact homFactor_start _

theorem circleFactor_end (w : Circle) : circleFactor endTime w = conj w.val := by
  obtain ⟨s,hs,he⟩ := AddCircle.eq_coe_Ico (meridianParam.symm w)
  have h : meridianParam (s : AddCircle (4:ℝ))=w := by rw [he,meridianParam.apply_symm_apply]
  rw [← h,circleFactor_value endTime s hs,meridianParam_coord]
  change homFactor 1 (1+s)=_
  rw [homFactor_end,uniformFactor_middle (by linarith [hs.1]) (by linarith [hs.2]),
    Complex.conj_conj]
  congr 1
  ring

/-- The normalized boundary phase of the homotopy gives actual
    solid-torus rotations, ending at the already verified surgery map. -/
def torusTurn (t : Time) : Torus ≃ₜ Torus :=
  phaseTorus (fun w => unitFactor (circleFactor t w) (circleFactor_nonzero t w))
    (continuous_unitFactor _ (continuous_circleFactor t) (circleFactor_nonzero t))

theorem torusTurn_end (x : Torus) : torusTurn endTime x = twist x := by
  apply Prod.ext
  · apply Subtype.ext
    change (circleFactor endTime x.2/(‖circleFactor endTime x.2‖ : ℂ))*x.1.val =
      conj x.2.val*x.1.val
    rw [circleFactor_end,Complex.norm_conj,circleNorm]
    simp
  · rfl

#print axioms radial_inverse
#print axioms radialTorus
#print axioms extend
#print axioms extend_core
#print axioms extend_boundary
#print axioms meridianParam_coord
#print axioms circleFactor_value
#print axioms continuous_circleFactor
#print axioms circleFactor_nonzero
#print axioms circleFactor_start
#print axioms circleFactor_end
#print axioms torusTurn
#print axioms torusTurn_end

end KnotGeometry.SolidTorusExtension
