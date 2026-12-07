import KnotGeometry.BlueRadialBand

/-! Geometry of the complete central band, including its radius-zero
endpoint. Its height is a strictly increasing affine function of the
longitude parameter. The straightened band is contained in the marked
box, with both endpoint fibres already at x = 30. -/
noncomputable section
namespace KnotGeometry.BlueBandStrip
open PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open BlueSeamAffine BlueRadialBand BlueParallelBand
open GraphDisks CollarStraightening StraightenedRegions PanelDisks
open scoped Topology
set_option maxHeartbeats 1500000

def strip (ρ q v : ℝ) : R3 := ax (forward ρ (q,v,0))

theorem strip_continuous (ρ : ℝ) : Continuous (fun p : ℝ × ℝ => strip ρ p.1 p.2) := by
  exact ax.continuous.comp ((forward_continuous ρ).comp (by fun_prop))

theorem slope_pos (ρ q : ℝ) : 0<cc ρ q := by
  obtain ⟨hw,hw'⟩ := weight_bounds q
  by_cases h : 2≤q
  · simp [cc,weight_lower q h]
  · have hb : 0<(4-q/120)*beta ρ := mul_pos (by linarith) (beta_pos ρ)
    by_cases h' : weight q=1
    · simpa [cc,h'] using hb
    · unfold cc
      exact add_pos_of_nonneg_of_pos (mul_nonneg hw hb.le) (by linarith [lt_of_le_of_ne hw' h'])

theorem height_bound (ρ q : ℝ) (v : Time) (hq : 0≤q) :
    |hValue ρ q v.val 0|≤2/25 := by
  rw [planar_h,abs_le]
  obtain ⟨hv,hv'⟩ := height_small v
  by_cases h : 2≤q
  · rw [weight_lower _ h]
    simp [mix]
    exact ⟨by linarith,by linarith⟩
  rw [base_height,time_marked]
  have ht := timeValue_bounds ρ v
  have h0 : 0≤1-timeValue ρ v := by linarith [ht.2]
  have h1 : 1-timeValue ρ v≤1 := by linarith [ht.1]
  have hl : -1≤q-rad ρ := by linarith [(rad_bounds ρ).2]
  have hu : q-rad ρ≤2 := by linarith [(rad_bounds ρ).1]
  have hp : -1≤(q-rad ρ)*(1-timeValue ρ v) := calc
    -1 ≤ (-1)*(1-timeValue ρ v) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hl h0
  have hp' : (q-rad ρ)*(1-timeValue ρ v)≤2 := calc
    _ ≤ 2*(1-timeValue ρ v) := mul_le_mul_of_nonneg_right hu h0
    _ ≤ 2 := by linarith
  obtain ⟨hw,hw'⟩ := weight_bounds q
  exact ⟨mix_ge (by linarith) (by linarith) hw hw',mix_le (by linarith) (by linarith) hw hw'⟩

theorem strip_inner (ρ q : ℝ) (v : Time) (hq : 0≤q) (hq' : q≤finishQ) :
    20<(strip ρ q v.val).1 ∧ (strip ρ q v.val).1<40 := by
  have hi : gridA.innerR (strip ρ q v.val) := by
    change gridA.innerR (ax (forward ρ (q,v.val,0)))
    rw [ax_inner]
    obtain ⟨hx,hx'⟩ := x_inside ρ q v
    change 20<xValue ρ q v.val 0 ∧ xValue ρ q v.val 0<40 ∧ 80<200-q ∧ 200-q<210
    unfold finishQ at hq'
    exact ⟨hx,hx',by linarith,by linarith⟩
  exact ⟨hi.1,hi.2.1⟩

theorem strip_start (ρ : ℝ) (v : Time) : (strip ρ 0 v.val).1=30 := by
  have hx : xValue ρ 0 v.val 0=20+20*time ρ v.val := by
    rw [planar_x,weight_upper _ (by norm_num)]
    simp [mix]
  have hz : hValue ρ 0 v.val 0=4*time ρ v.val-2 := by
    rw [planar_h,weight_upper _ (by norm_num)]
    simp [mix]
  have hh := abs_le.mp (height_bound ρ 0 v (by norm_num))
  have he : strip ρ 0 v.val=(30,200,hValue ρ 0 v.val 0) := by
    change ax (xValue ρ 0 v.val 0,200-0,hValue ρ 0 v.val 0)=_
    rw [sub_zero]
    unfold ax
    apply xStraight_at _ _ _ _ _ _ _ _ _ (by norm_num)
    · rw [hx,hz]; ring
    · norm_num
    · linarith [hh.1]
    · linarith [hh.2]
  exact congrArg Prod.fst he

theorem strip_finish (ρ : ℝ) (v : Time) : (strip ρ finishQ v.val).1=30 := by
  unfold strip
  rw [forward_lower _ _ _ _ finish_pos.le]
  have hh : ax (30-0,200-finishQ,(v.val-1/2)/10)=(30-0,200-finishQ,(v.val-1/2)/10) := by
    unfold ax
    apply xStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num)
    exact Or.inr (Or.inr (Or.inl (by norm_num [finishQ])))
  rw [hh]
  norm_num

#print axioms strip_continuous
#print axioms slope_pos
#print axioms height_bound
#print axioms strip_inner
#print axioms strip_start
#print axioms strip_finish
end KnotGeometry.BlueBandStrip
