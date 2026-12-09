import KnotGeometry.GeometricBraidBox
import KnotGeometry.PolygonRealization
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.PartialHomeomorph

/-! A smooth three-lane chart on an open neighborhood of a compact box.
The quadratic interpolates transverse positions 40, 50 and 60-2*k;
its positive-slope branch has a single explicit square-root inverse.
A polynomial height shear places all three lanes at their given heights. -/
noncomputable section
namespace KnotGeometry.SmoothThreeLane
open Set PolygonRealization PolygonCycle GeometricBraid GeometricBraidBox
open scoped ContDiff

variable (k h : ℝ → ℝ)

def y (s v : ℝ) : ℝ := 40+(10+k s)*v-k s*v^2
def slope (s v : ℝ) : ℝ := 10+k s-2*k s*v
def disc (s Y : ℝ) : ℝ := (10+k s)^2-4*k s*(Y-40)
def v (s Y : ℝ) : ℝ := (10+k s-Real.sqrt (disc k s Y))/(2*k s)
def z (s v : ℝ) : ℝ := 1+(1/2:ℝ)*v*(v-1)*(h s-1)
def forward (p : R3) : R3 := (p.1,y k p.1 p.2.1,p.2.2+z h p.1 p.2.1)
def backward (p : R3) : R3 := (p.1,v k p.1 p.2.1,p.2.2-z h p.1 (v k p.1 p.2.1))
def domain : Set R3 := {p | 0<k p.1 ∧ 0<slope k p.1 p.2.1}
def target : Set R3 := {p | 0<k p.1 ∧ 0<disc k p.1 p.2.1}

theorem disc_y (s t : ℝ) : disc k s (y k s t)=(slope k s t)^2 := by
  unfold disc y slope; ring

theorem slope_v (s Y : ℝ) (hk : 0<k s) : slope k s (v k s Y)=Real.sqrt (disc k s Y) := by
  unfold slope v
  field_simp [hk.ne']

theorem v_y (s t : ℝ) (hk : 0<k s) (ht : 0<slope k s t) : v k s (y k s t)=t := by
  unfold v
  rw [disc_y,Real.sqrt_sq_eq_abs,abs_of_pos ht]
  unfold slope
  field_simp [hk.ne']

theorem y_v (s Y : ℝ) (hk : 0<k s) (hd : 0<disc k s Y) : y k s (v k s Y)=Y := by
  have he := disc_y k s (v k s Y)
  rw [slope_v _ _ _ hk,Real.sq_sqrt hd.le] at he
  unfold disc at he
  have hh : 4*k s*(y k s (v k s Y)-Y)=0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by positivity))

theorem forward_smooth (hk : ContDiff ℝ ∞ k) (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (forward k h) := by
  unfold forward y z
  fun_prop

theorem backward_smooth (hk : ContDiff ℝ ∞ k) (hh : ContDiff ℝ ∞ h) : ContDiffOn ℝ ∞ (backward k h) (target k) := by
  have hd : ContDiff ℝ ∞ (fun p : R3 => disc k p.1 p.2.1) := by unfold disc; fun_prop
  have hr : ContDiffOn ℝ ∞ (fun p : R3 => Real.sqrt (disc k p.1 p.2.1)) (target k) := hd.contDiffOn.sqrt (fun _ hp => hp.2.ne')
  have hv : ContDiffOn ℝ ∞ (fun p : R3 => v k p.1 p.2.1) (target k) := by
    unfold v
    apply ContDiffOn.div
    · have h₀ : ContDiff ℝ ∞ (fun p : R3 => 10+k p.1) := by fun_prop
      exact h₀.contDiffOn.sub hr
    · exact (show ContDiff ℝ ∞ (fun p : R3 => 2*k p.1) by fun_prop).contDiffOn
    · intro p hp; exact mul_ne_zero (by norm_num) hp.1.ne'
  have hs : ContDiffOn ℝ ∞ (fun p : R3 => h p.1) (target k) := (hh.comp contDiff_fst).contDiffOn
  have hz : ContDiffOn ℝ ∞ (fun p : R3 => z h p.1 (v k p.1 p.2.1)) (target k) := by
    unfold z
    exact contDiffOn_const.add (((contDiffOn_const.mul hv).mul (hv.sub contDiffOn_const)).mul (hs.sub contDiffOn_const))
  exact contDiff_fst.contDiffOn.prodMk (hv.prodMk (contDiff_snd.snd.contDiffOn.sub hz))

def chart (hk : ContDiff ℝ ∞ k) (hh : ContDiff ℝ ∞ h) : PartialHomeomorph R3 R3 where
  toFun := forward k h
  invFun := backward k h
  source := domain k
  target := target k
  map_source' := by
    intro p hp
    change 0<k p.1 ∧ 0<disc k p.1 (y k p.1 p.2.1)
    rw [disc_y]
    exact ⟨hp.1,pow_pos hp.2 _⟩
  map_target' := by
    intro p hp
    change 0<k p.1 ∧ 0<slope k p.1 (v k p.1 p.2.1)
    rw [slope_v _ _ _ hp.1]
    exact ⟨hp.1,Real.sqrt_pos.2 hp.2⟩
  left_inv' := by
    rintro ⟨s,t,z₀⟩ hp
    change (s,v k s (y k s t),z₀+z h s t-z h s (v k s (y k s t)))=(s,t,z₀)
    rw [v_y _ _ _ hp.1 hp.2,add_sub_cancel_right]
  right_inv' := by
    rintro ⟨s,Y,z₀⟩ hp
    change (s,y k s (v k s Y),z₀-z h s (v k s Y)+z h s (v k s Y))=(s,Y,z₀)
    rw [y_v _ _ _ hp.1 hp.2,sub_add_cancel]
  open_source := by
    have hkc : Continuous k := hk.continuous
    have hc : Continuous (fun p : R3 => k p.1) := hkc.comp continuous_fst
    have hd : Continuous (fun p : R3 => slope k p.1 p.2.1) := by unfold slope; fun_prop
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt continuous_const hd)
  open_target := by
    have hkc : Continuous k := hk.continuous
    have hc : Continuous (fun p : R3 => k p.1) := hkc.comp continuous_fst
    have hd : Continuous (fun p : R3 => disc k p.1 p.2.1) := by unfold disc; fun_prop
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt continuous_const hd)
  continuousOn_toFun := (forward_smooth k h hk hh).continuous.continuousOn
  continuousOn_invFun := (backward_smooth k h hk hh).continuousOn

/-- The box is strictly inside the smooth chart domain. All integer
braids remain in it, since their transverse coordinates lie in [0,2]. -/
def box : Set R3 := Icc (0:ℝ) 1 ×ˢ (Icc (-1/40:ℝ) (17/8) ×ˢ Icc (-1:ℝ) 1)

theorem slope_pos (s t : ℝ) (hk : k s∈Icc (1/2:ℝ) (8/3)) (ht : t≤17/8) : 0<slope k s t := by
  have ha := mul_le_mul_of_nonneg_left (show 2*t-1≤13/4 by linarith) (show 0≤k s by linarith [hk.1])
  have hb := mul_le_mul_of_nonneg_right hk.2 (show 0≤(13/4:ℝ) by norm_num)
  unfold slope; linarith

theorem box_domain (hk : ∀ s∈Icc (0:ℝ) 1,k s∈Icc (1/2:ℝ) (8/3)) : box⊆domain k := by
  intro p hp
  exact ⟨by linarith [(hk _ hp.1).1],slope_pos k _ _ (hk _ hp.1) hp.2.1.2⟩

theorem y_mono (s : ℝ) (hk : k s∈Icc (1/2:ℝ) (8/3)) {a b : ℝ} (hab : a≤b) (hb : b≤17/8) : y k s a≤y k s b := by
  have h : 0≤10+k s-k s*(a+b) := by
    have h₁ := mul_le_mul_of_nonneg_left (show a+b-1≤13/4 by linarith) (show 0≤k s by linarith [hk.1])
    have h₂ := mul_le_mul_of_nonneg_right hk.2 (show 0≤(13/4:ℝ) by norm_num)
    linarith
  have he : y k s b-y k s a=(b-a)*(10+k s-k s*(a+b)) := by unfold y; ring
  exact sub_nonneg.mp (he ▸ mul_nonneg (sub_nonneg.mpr hab) h)

theorem y_bounds (s t : ℝ) (hk : k s∈Icc (1/2:ℝ) (8/3)) (ht : t∈Icc (-1/40:ℝ) (17/8)) : y k s t∈Icc (79/2:ℝ) 61 := by
  have hlo := y_mono k s hk ht.1 ht.2
  have hhi := y_mono k s hk ht.2 le_rfl
  norm_num [y] at hlo hhi
  change (79/2:ℝ)≤y k s t ∧ y k s t≤61
  unfold y
  exact ⟨by linarith [hk.2],by linarith [hk.1]⟩

theorem lane_forward (s : ℝ) (i : Lane) :
    forward k h (s,lane i,0)=[(s,40,1),(s,50,1),(s,60-2*k s,h s)].getD i.val (0,0,0) := by
  fin_cases i <;> norm_num [forward,y,z,lane,List.getD] <;> ring_nf

theorem braid_inside (m : ℤ) (i : Lane) (t : Time) : boxStrand m i t.val∈box := by
  obtain ⟨a,b,c⟩ := box_bounds m i t.val
  change t.val∈Icc (0:ℝ) 1 ∧ (boxTrace m i t.val).1∈Icc (-1/40:ℝ) (17/8) ∧ (boxTrace m i t.val).2∈Icc (-1:ℝ) 1
  exact ⟨t.property,⟨by linarith,by linarith⟩,⟨by linarith [(abs_le.mp c).1],by linarith [(abs_le.mp c).2]⟩⟩

#print axioms chart
#print axioms forward_smooth
#print axioms backward_smooth
#print axioms box_domain
#print axioms y_bounds
#print axioms lane_forward
#print axioms braid_inside
end KnotGeometry.SmoothThreeLane
