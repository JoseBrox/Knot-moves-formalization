import KnotGeometry.DiskTwistRealization
import KnotGeometry.AmbientRotation
import KnotGeometry.HeightIsotopy

/-!
The actual polygonal multiplier is homotopic through nonvanishing
complex multipliers to a single full circular turn. This identifies
the turn of the PL witness without using pairwise crossing sums as
a substitute for the geometric winding.

The maps here act on the whole transverse complex plane. Extending
them over the distinguished solid torus, with its exact boundary
slope and other tube framings, is a separate task.
-/
noncomputable section

open Set
namespace KnotGeometry.DiskTwistRealization

def score (q x : ℂ) : ℝ := (q*x).re+(q*x).im

theorem score_mix (q a b : ℂ) (t : ℝ) :
    score q (mix a b t) = (1-t)*score q a+t*score q b := by
  simp [score,mix,Complex.mul_re,Complex.mul_im]
  ring

theorem score_real_mul (q x : ℂ) (r : ℝ) :
    score q (x*(r : ℂ)) = r*score q x := by
  simp [score,Complex.mul_re,Complex.mul_im]
  ring

theorem score_factor (q : ℂ) (z : ℝ) (h : 0 < score q (coeff z)) :
    0 < score q (factor z) := by
  have he : factor z * baseCoeff z = coeff z := by
    unfold factor
    exact div_mul_cancel₀ _ (baseCoeff_nonzero z)
  have he' := congrArg (score q) he
  rw [baseCoeff,score_real_mul] at he'
  by_contra hn
  have hn' : baseScale z * score q (factor z) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (baseScale_pos z).le (le_of_not_gt hn)
  linarith

theorem mix_nonzero_of_score (q a b : ℂ) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 < score q a) (hb : 0 < score q b) :
    mix a b t ≠ 0 := by
  intro he
  have hs : score q (mix a b t) = 0 := by simp [he,score]
  rw [score_mix] at hs
  rcases eq_or_lt_of_le ht with h | h
  · rw [← h] at hs
    linarith
  · have h1 := mul_nonneg (sub_nonneg.mpr ht') ha.le
    have h2 := mul_pos h hb
    linarith

def uniformFactor (z : ℝ) : ℂ := phase (2*Real.pi*clip ((z-1)/4))

theorem uniformFactor_continuous : Continuous uniformFactor := by
  unfold uniformFactor
  exact phase_smooth.continuous.comp (by fun_prop)

theorem uniformFactor_left {z : ℝ} (h : z ≤ 1) : uniformFactor z = 1 := by
  rw [uniformFactor,clip_zero (by linarith : (z-1)/4 ≤ 0),mul_zero,phase_zero]

theorem uniformFactor_right {z : ℝ} (h : 5 ≤ z) : uniformFactor z = 1 := by
  rw [uniformFactor,clip_one (by linarith : 1 ≤ (z-1)/4),mul_one]
  simpa using phase_period (1 : ℤ)

theorem uniformFactor_middle {z : ℝ} (h : 1 ≤ z) (h' : z ≤ 5) :
    uniformFactor z = phase (Real.pi/2*(z-1)) := by
  unfold uniformFactor
  rw [clip_self (by linarith : 0 ≤ (z-1)/4) (by linarith)]
  congr 1
  ring

theorem score_phase_first (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ Real.pi/2) :
    0 < score 1 (phase a) := by
  have hc : 0 ≤ Real.cos a :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hb
  have hs : 0 ≤ Real.sin a :=
    Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos])
  have hu : Real.sin a ^ 2 + Real.cos a ^ 2 = 1 := Real.sin_sq_add_cos_sq a
  simp [score,phase,Complex.exp_mul_I,Complex.mul_re,Complex.mul_im]
  by_contra hn
  have hc' : Real.cos a = 0 := by linarith
  have hs' : Real.sin a = 0 := by linarith
  rw [hc',hs'] at hu
  norm_num at hu

theorem phase_quarter : phase (Real.pi/2) = Complex.I := by
  apply Complex.ext <;>
    simp [phase,Complex.exp_mul_I,Real.cos_pi_div_two,Real.sin_pi_div_two,
      Complex.mul_re,Complex.mul_im]

theorem phase_half : phase Real.pi = -1 := by
  rw [show Real.pi = Real.pi/2+Real.pi/2 by ring,phase_add,phase_quarter,Complex.I_mul_I]

theorem phase_three_quarters : phase (3*Real.pi/2) = -Complex.I := by
  rw [show 3*Real.pi/2 = Real.pi + Real.pi/2 by ring,phase_add,phase_half,phase_quarter]
  ring

theorem uniform_score_first {z : ℝ} (h : 1 ≤ z) (h' : z ≤ 2) :
    0 < score 1 (uniformFactor z) := by
  rw [uniformFactor_middle h (by linarith)]
  apply score_phase_first
  · exact mul_nonneg (by positivity) (by linarith)
  · nlinarith [Real.pi_pos, mul_nonneg (show 0 ≤ Real.pi by positivity)
      (show 0 ≤ 2-z by linarith)]

theorem uniform_score_second {z : ℝ} (h : 2 ≤ z) (h' : z ≤ 3) :
    0 < score (-Complex.I) (uniformFactor z) := by
  rw [uniformFactor_middle (by linarith) (by linarith),
    show Real.pi/2*(z-1)=Real.pi/2+Real.pi/2*(z-2) by ring,phase_add,phase_quarter]
  have he : (-Complex.I)*Complex.I = 1 := by rw [neg_mul,Complex.I_mul_I,neg_neg]
  simp only [score,← mul_assoc,he]
  have hh := score_phase_first (Real.pi/2*(z-2))
    (mul_nonneg (by positivity) (by linarith))
    (by nlinarith [Real.pi_pos, mul_nonneg (show 0 ≤ Real.pi by positivity)
      (show 0 ≤ 3-z by linarith)])
  simpa only [score] using hh

theorem uniform_score_third {z : ℝ} (h : 3 ≤ z) (h' : z ≤ 4) :
    0 < score (-1) (uniformFactor z) := by
  rw [uniformFactor_middle (by linarith) (by linarith),
    show Real.pi/2*(z-1)=Real.pi+Real.pi/2*(z-3) by ring,phase_add,phase_half]
  simp only [score,← mul_assoc,neg_one_mul,neg_neg]
  have hh := score_phase_first (Real.pi/2*(z-3))
    (mul_nonneg (by positivity) (by linarith))
    (by nlinarith [Real.pi_pos, mul_nonneg (show 0 ≤ Real.pi by positivity)
      (show 0 ≤ 4-z by linarith)])
  simpa only [score,one_mul] using hh

theorem uniform_score_fourth {z : ℝ} (h : 4 ≤ z) (h' : z ≤ 5) :
    0 < score Complex.I (uniformFactor z) := by
  rw [uniformFactor_middle (by linarith) h',
    show Real.pi/2*(z-1)=3*Real.pi/2+Real.pi/2*(z-4) by ring,phase_add,phase_three_quarters]
  have he : Complex.I*(-Complex.I) = 1 := by rw [mul_neg,Complex.I_mul_I,neg_neg]
  simp only [score,← mul_assoc,he]
  have hh := score_phase_first (Real.pi/2*(z-4))
    (mul_nonneg (by positivity) (by linarith))
    (by nlinarith [Real.pi_pos, mul_nonneg (show 0 ≤ Real.pi by positivity)
      (show 0 ≤ 5-z by linarith)])
  simpa only [score] using hh

def homFactor (t z : ℝ) : ℂ := mix (factor z) (uniformFactor z) t

theorem homFactor_left (t : ℝ) {z : ℝ} (h : z ≤ 1) : homFactor t z = 1 := by
  rw [homFactor,factor_left h,uniformFactor_left h]
  simp [mix] <;> push_cast <;> ring

theorem homFactor_right (t : ℝ) {z : ℝ} (h : 5 ≤ z) : homFactor t z = 1 := by
  rw [homFactor,factor_right h,uniformFactor_right h]
  simp [mix] <;> push_cast <;> ring

/-- At each quarter interval the two factors have positive value under
    the same linear functional. Thus the whole straight-line homotopy
    misses zero, including the endpoints of every sector. -/
theorem homFactor_nonzero (t z : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    homFactor t z ≠ 0 := by
  by_cases h1 : z ≤ 1
  · rw [homFactor_left t h1]
    exact one_ne_zero
  by_cases h2 : z ≤ 2
  · apply mix_nonzero_of_score 1 _ _ _ ht ht'
    · apply score_factor
      rw [coeff_first (le_of_not_ge h1) h2]
      simp [score]
      linarith
    · exact uniform_score_first (le_of_not_ge h1) h2
  by_cases h3 : z ≤ 3
  · apply mix_nonzero_of_score (-Complex.I) _ _ _ ht ht'
    · apply score_factor
      rw [coeff_second (le_of_not_ge h2) h3]
      simp [score,Complex.mul_re,Complex.mul_im]
      linarith
    · exact uniform_score_second (le_of_not_ge h2) h3
  by_cases h4 : z ≤ 4
  · apply mix_nonzero_of_score (-1) _ _ _ ht ht'
    · apply score_factor
      rw [coeff_third (le_of_not_ge h3) h4]
      simp [score,Complex.mul_re,Complex.mul_im]
      linarith
    · exact uniform_score_third (le_of_not_ge h3) h4
  by_cases h5 : z ≤ 5
  · apply mix_nonzero_of_score Complex.I _ _ _ ht ht'
    · apply score_factor
      rw [coeff_fourth (le_of_not_ge h4) h5]
      simp [score,Complex.mul_re,Complex.mul_im]
      linarith
    · exact uniform_score_fourth (le_of_not_ge h4) h5
  · rw [homFactor_right t (le_of_not_ge h5)]
    exact one_ne_zero

theorem homFactor_continuous (t : ℝ) : Continuous (homFactor t) := by
  unfold homFactor mix
  exact (continuous_const.mul factor_continuous).add
    (continuous_const.mul uniformFactor_continuous)

theorem homFactor_start (z : ℝ) : homFactor 0 z = factor z := by simp [homFactor,mix]
theorem homFactor_end (z : ℝ) : homFactor 1 z = uniformFactor z := by simp [homFactor,mix]

def turnHomotopy (t : Time) : Space ≃ₜ Space :=
  fibreHomeo (homFactor t.val) (homFactor_continuous _) (fun z =>
    homFactor_nonzero _ z t.property.1 t.property.2)

theorem turnHomotopy_joint : Continuous (fun tx : Time × Space => turnHomotopy tx.1 tx.2) := by
  have ht : Continuous (fun tx : Time × Space => tx.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hz : Continuous (fun tx : Time × Space => tx.2.2) :=
    continuous_snd.comp continuous_snd
  have hx : Continuous (fun tx : Time × Space => tx.2.1) :=
    continuous_fst.comp continuous_snd
  have h : Continuous (fun tx : Time × Space => homFactor tx.1.val tx.2.2) := by
    unfold homFactor mix
    exact ((Complex.continuous_ofReal.comp (continuous_const.sub ht)).mul
      (factor_continuous.comp hz)).add
      ((Complex.continuous_ofReal.comp ht).mul (uniformFactor_continuous.comp hz))
  exact (h.mul hx).prodMk hz

theorem turnHomotopy_fixed (t : Time) (x : Space) (h : x.2 ≤ 1 ∨ 5 ≤ x.2) :
    turnHomotopy t x = x := by
  change (homFactor t.val x.2*x.1,x.2)=x
  rcases h with h | h
  · rw [homFactor_left _ h,one_mul]
  · rw [homFactor_right _ h,one_mul]

theorem turnHomotopy_start (x : Space) : turnHomotopy startTime x = diskMultiplier x := by
  change (homFactor 0 x.2*x.1,x.2)=(factor x.2*x.1,x.2)
  rw [homFactor_start]

theorem turnHomotopy_end (x : Space) : turnHomotopy endTime x =
    (uniformFactor x.2*x.1,x.2) := by
  change (homFactor 1 x.2*x.1,x.2)=_
  rw [homFactor_end]

#print axioms homFactor_nonzero
#print axioms turnHomotopy
#print axioms turnHomotopy_joint
#print axioms turnHomotopy_fixed
#print axioms turnHomotopy_start
#print axioms turnHomotopy_end

end KnotGeometry.DiskTwistRealization
