import KnotGeometry.SmoothThreeLane
import Mathlib.Topology.Order.IntermediateValue

/-! Extend the independently smooth three-lane chart to all of R³.
The positive quadratic is unchanged near the compact box; outside a
slightly larger interval its two affine tails have slope one. The
inverse uses the same square-root branch on the clipped image interval.
This is a global homeomorphism, smooth on the specified open germ. -/
noncomputable section
namespace KnotGeometry.SmoothThreeLaneGlobal
open Set PolygonRealization SmoothThreeLane
open scoped ContDiff

def clip (a b x : ℝ) : ℝ := max a (min b x)
theorem clip_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clip a b x ∈ Icc a b :=
  ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
theorem clip_eq {a b x : ℝ} (hx : x ∈ Icc a b) : clip a b x = x := by
  simp [clip,min_eq_right hx.2,max_eq_right hx.1]
theorem clip_lo {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a) : clip a b x = a := by
  simp [clip,min_eq_right (hx.trans hab),max_eq_left hx]
theorem clip_hi {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) : clip a b x = b := by
  simp [clip,min_eq_left hx,max_eq_right hab]

abbrev lo : ℝ := -1/16
abbrev hi : ℝ := 9/4

def K (k : ℝ → ℝ) (s : ℝ) : ℝ := clip (1/4) (11/4) (k s)
theorem K_bounds (k : ℝ → ℝ) (s : ℝ) : K k s ∈ Icc (1/4:ℝ) (11/4) := clip_mem (by norm_num) _
theorem K_pos (k : ℝ → ℝ) (s : ℝ) : 0 < K k s := by linarith [(K_bounds k s).1]
theorem K_continuous {k : ℝ → ℝ} (hk : Continuous k) : Continuous (K k) := by unfold K clip; fun_prop

theorem slope_positive (k : ℝ → ℝ) (s t : ℝ) (ht : t ≤ hi) : 0 < SmoothThreeLane.slope (K k) s t := by
  change t ≤ (9/4:ℝ) at ht
  have h := mul_le_mul_of_nonneg_left (show 2*t-1 ≤ 7/2 by linarith) (K_pos k s).le
  have h' := mul_le_mul_of_nonneg_right (K_bounds k s).2 (by norm_num : (0:ℝ) ≤ 7/2)
  unfold SmoothThreeLane.slope; linarith

theorem y_strict (k : ℝ → ℝ) (s : ℝ) {a b : ℝ} (hab : a < b) (hb : b ≤ hi) :
    y (K k) s a < y (K k) s b := by
  have h := slope_positive k s ((a+b)/2) (by change (a+b)/2 ≤ (9/4:ℝ); change b ≤ (9/4:ℝ) at hb; linarith)
  have he : y (K k) s b-y (K k) s a=(b-a)*SmoothThreeLane.slope (K k) s ((a+b)/2) := by unfold y SmoothThreeLane.slope; ring
  exact sub_pos.mp (he ▸ mul_pos (sub_pos.mpr hab) h)

def low (k : ℝ → ℝ) (s : ℝ) := y (K k) s lo
def high (k : ℝ → ℝ) (s : ℝ) := y (K k) s hi

theorem low_lt_high (k : ℝ → ℝ) (s : ℝ) : low k s < high k s :=
  y_strict k s (by norm_num) le_rfl

theorem y_range (k : ℝ → ℝ) (s t : ℝ) (ht : t ∈ Icc lo hi) :
    y (K k) s t ∈ Icc (low k s) (high k s) := by
  constructor
  · rcases eq_or_lt_of_le ht.1 with h|h
    · rw [← h]; rfl
    · exact (y_strict k s h ht.2).le
  · rcases eq_or_lt_of_le ht.2 with h|h
    · rw [h]; rfl
    · exact (y_strict k s h le_rfl).le

def Y (k : ℝ → ℝ) (s t : ℝ) : ℝ :=
  y (K k) s (clip lo hi t)+t-clip lo hi t

def V (k : ℝ → ℝ) (s x : ℝ) : ℝ :=
  v (K k) s (clip (low k s) (high k s) x)+x-clip (low k s) (high k s) x

theorem Y_middle (k : ℝ → ℝ) (s t : ℝ) (ht : t ∈ Icc lo hi) :
    Y k s t=y (K k) s t := by simp [Y,clip_eq ht]

theorem Y_lo (k : ℝ → ℝ) (s t : ℝ) (ht : t≤lo) : Y k s t=low k s+t-lo := by
  simp [Y,clip_lo (by norm_num : lo≤hi) ht,low]
theorem Y_hi (k : ℝ → ℝ) (s t : ℝ) (ht : hi≤t) : Y k s t=high k s+t-hi := by
  simp [Y,clip_hi (by norm_num : lo≤hi) ht,high]

theorem V_Y (k : ℝ → ℝ) (s t : ℝ) : V k s (Y k s t)=t := by
  by_cases hlo : t≤lo
  · rw [Y_lo k s t hlo]
    have he := clip_lo (low_lt_high k s).le (show low k s+t-lo≤low k s by linarith)
    rw [V,he,low,v_y _ _ _ (K_pos k s) (slope_positive k s lo (by norm_num))]
    ring
  · by_cases hhi : hi≤t
    · rw [Y_hi k s t hhi]
      have he := clip_hi (low_lt_high k s).le (show high k s≤high k s+t-hi by linarith)
      rw [V,he,high,v_y _ _ _ (K_pos k s) (slope_positive k s hi le_rfl)]
      ring
    · have ht : t∈Icc lo hi := ⟨le_of_not_ge hlo,le_of_not_ge hhi⟩
      rw [Y_middle k s t ht,V,clip_eq (y_range k s t ht),v_y _ _ _ (K_pos k s) (slope_positive k s t ht.2)]
      ring

theorem Y_surjective (k : ℝ → ℝ) (s : ℝ) : Function.Surjective (Y k s) := by
  intro x
  by_cases h₀ : x≤low k s
  · refine ⟨lo+x-low k s,?_⟩
    rw [Y_lo k s _ (by linarith)]; ring
  · by_cases h₁ : high k s≤x
    · refine ⟨hi+x-high k s,?_⟩
      rw [Y_hi k s _ (by linarith)]; ring
    · have hc : Continuous (y (K k) s) := by unfold y; fun_prop
      obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show lo≤hi by norm_num) hc.continuousOn
        (show x ∈ Icc (y (K k) s lo) (y (K k) s hi) from ⟨le_of_not_ge h₀,le_of_not_ge h₁⟩)
      exact ⟨t,(Y_middle k s t ht).trans he⟩

theorem Y_V (k : ℝ → ℝ) (s x : ℝ) : Y k s (V k s x)=x := by
  obtain ⟨t,rfl⟩ := Y_surjective k s x
  rw [V_Y]

theorem Y_continuous {k : ℝ → ℝ} (hk : Continuous k) : Continuous (fun p : ℝ × ℝ => Y k p.1 p.2) := by
  have hk' := K_continuous hk
  unfold Y y clip
  fun_prop

theorem V_continuous {k : ℝ → ℝ} (hk : Continuous k) : Continuous (fun p : ℝ × ℝ => V k p.1 p.2) := by
  have hk' := K_continuous hk
  unfold V v disc low high y clip
  fun_prop (disch := intro p; exact mul_ne_zero (by norm_num) (K_pos k p.1).ne')

variable (k h : ℝ → ℝ)

def chart (hk : Continuous k) (hh : Continuous h) : R3 ≃ₜ R3 where
  toFun p := (p.1,Y k p.1 p.2.1,p.2.2+z h p.1 p.2.1)
  invFun p := (p.1,V k p.1 p.2.1,p.2.2-z h p.1 (V k p.1 p.2.1))
  left_inv := by rintro ⟨s,t,z₀⟩; dsimp; rw [V_Y,add_sub_cancel_right]
  right_inv := by rintro ⟨s,x,z₀⟩; dsimp; rw [Y_V,sub_add_cancel]
  continuous_toFun := by
    have hc := (Y_continuous hk).comp (continuous_fst.prodMk continuous_snd.fst : Continuous (fun p : R3 => (p.1,p.2.1)))
    unfold z
    fun_prop
  continuous_invFun := by
    have hc := (V_continuous hk).comp (continuous_fst.prodMk continuous_snd.fst : Continuous (fun p : R3 => (p.1,p.2.1)))
    unfold z
    fun_prop

/-- The extension is unchanged on an open germ larger than the box. -/
def germ : Set R3 := {p | k p.1∈Ioo (1/4) (11/4) ∧ p.2.1∈Ioo lo hi}

theorem germ_open (hk : Continuous k) : IsOpen (germ k) := by
  unfold germ
  exact (isOpen_Ioo.preimage (hk.comp continuous_fst)).inter (isOpen_Ioo.preimage continuous_snd.fst)

theorem box_germ (hk : ∀ s∈Icc (0:ℝ) 1,k s∈Icc (1/2:ℝ) (8/3)) : box⊆germ k := by
  intro p hp
  have h := hk _ hp.1
  exact ⟨⟨by linarith [h.1],by linarith [h.2]⟩,⟨by change (-1/16:ℝ)<p.2.1; linarith [hp.2.1.1],by change p.2.1<(9/4:ℝ); linarith [hp.2.1.2]⟩⟩

theorem germ_domain : germ k⊆domain k := by
  intro p hp
  have he : K k p.1=k p.1 := clip_eq ⟨hp.1.1.le,hp.1.2.le⟩
  refine ⟨by linarith [hp.1.1],?_⟩
  have hs := slope_positive k p.1 p.2.1 hp.2.2.le
  simpa only [SmoothThreeLane.slope,he] using hs

theorem chart_agrees (hk : Continuous k) (hh : Continuous h) {p : R3} (hp : p∈germ k) :
    chart k h hk hh p=forward k h p := by
  change (p.1,Y k p.1 p.2.1,p.2.2+z h p.1 p.2.1)=_
  rw [Y_middle k p.1 p.2.1 ⟨hp.2.1.le,hp.2.2.le⟩]
  have he : K k p.1=k p.1 := clip_eq ⟨hp.1.1.le,hp.1.2.le⟩
  simp [forward,y,he]

theorem chart_smoothOn (hk : ContDiff ℝ ∞ k) (hh : ContDiff ℝ ∞ h) :
    ContDiffOn ℝ ∞ (chart k h hk.continuous hh.continuous) (germ k) :=
  (forward_smooth k h hk hh).contDiffOn.congr (fun _ hp => chart_agrees k h _ _ hp)

theorem chart_inv_smoothOn (hk : ContDiff ℝ ∞ k) (hh : ContDiff ℝ ∞ h) :
    ContDiffOn ℝ ∞ (chart k h hk.continuous hh.continuous).symm
      (chart k h hk.continuous hh.continuous '' germ k) := by
  let C := chart k h hk.continuous hh.continuous
  let P := SmoothThreeLane.chart k h hk hh
  have hsub : C '' germ k⊆P.target := by
    rintro _ ⟨q,hq,rfl⟩
    rw [chart_agrees k h _ _ hq]
    exact P.mapsTo (germ_domain k hq)
  apply ((backward_smooth k h hk hh).mono hsub).congr
  rintro _ ⟨q,hq,rfl⟩
  change C.symm (C q)=P.symm (C q)
  rw [C.symm_apply_apply,show C q=P q from chart_agrees k h _ _ hq,P.left_inv (germ_domain k hq)]

#print axioms V_Y
#print axioms Y_V
#print axioms chart
#print axioms box_germ
#print axioms chart_agrees
#print axioms chart_smoothOn
#print axioms chart_inv_smoothOn
end KnotGeometry.SmoothThreeLaneGlobal
