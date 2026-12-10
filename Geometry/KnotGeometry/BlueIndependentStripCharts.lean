import KnotGeometry.SmoothStripChart
import KnotGeometry.BlueIndependentMarks

/-! Independent compact planar strip charts around the A/B quadratic
 box footprints. The larger rational strips are suitable for the
 compatible triangulation. Their exact quadratic germs contain the
 original closed model box in their interiors. -/
noncomputable section
namespace KnotGeometry.BlueIndependentStripCharts
open Set PolygonRealization SmoothThreeLane SmoothStripChart
open BlueSmoothBoxes
open scoped ContDiff

abbrev LA : ℝ := 39
abbrev UA : ℝ := 57
abbrev LB : ℝ := 79/2
abbrev UB : ℝ := 61

theorem kA_wide (s : ℝ) (hs : s∈Icc s₀ s₁) : kA s∈Icc (93/40:ℝ) (107/40) := by
  unfold kA; change (-1/40:ℝ)≤s ∧ s≤41/40 at hs; exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
theorem kB_wide (s : ℝ) (hs : s∈Icc s₀ s₁) : kB s∈Icc (19/40:ℝ) (61/40) := by
  unfold kB; change (-1/40:ℝ)≤s ∧ s≤41/40 at hs; exact ⟨by linarith [hs.1],by linarith [hs.2]⟩

private theorem wide_mono (k : ℝ → ℝ) (s : ℝ) (hk : k s∈Icc (19/40:ℝ) (107/40)) :
    StrictMonoOn (y k s) (Icc (SmoothStripChart.center-a) (SmoothStripChart.center+a)) := by
  intro x hx z hz hxz
  have hh : x+z-1≤(49/15:ℝ) := by have h₁ := hx.2; have h₂ := hz.2; norm_num at h₁ h₂; linarith
  have h₀ := mul_le_mul_of_nonneg_left hh (show 0≤k s by linarith [hk.1])
  have h₁ := mul_le_mul_of_nonneg_right hk.2 (by norm_num : (0:ℝ)≤49/15)
  have hp : 0<10+k s-k s*(x+z) := by linarith
  have he : y k s z-y k s x=(z-x)*(10+k s-k s*(x+z)) := by unfold y; ring
  exact sub_pos.mp (he ▸ mul_pos (sub_pos.mpr hxz) hp)

private theorem monoA (s : ℝ) (hs : s∈Icc s₀ s₁) : StrictMonoOn (y kA s) (Icc (SmoothStripChart.center-a) (SmoothStripChart.center+a)) :=
  wide_mono kA s ⟨by linarith [(kA_wide s hs).1],(kA_wide s hs).2⟩
private theorem monoB (s : ℝ) (hs : s∈Icc s₀ s₁) : StrictMonoOn (y kB s) (Icc (SmoothStripChart.center-a) (SmoothStripChart.center+a)) :=
  wide_mono kB s ⟨(kB_wide s hs).1,by linarith [(kB_wide s hs).2]⟩
private theorem lowA (s : ℝ) (hs : s∈Icc s₀ s₁) : LA<y kA s (SmoothStripChart.center-a) := by
  unfold y; norm_num; linarith [(kA_wide s hs).2]
private theorem highA (s : ℝ) (hs : s∈Icc s₀ s₁) : y kA s (SmoothStripChart.center+a)<UA := by
  unfold y; norm_num; linarith [(kA_wide s hs).1]
private theorem lowB (s : ℝ) (hs : s∈Icc s₀ s₁) : LB<y kB s (SmoothStripChart.center-a) := by
  unfold y; norm_num; linarith [(kB_wide s hs).2]
private theorem highB (s : ℝ) (hs : s∈Icc s₀ s₁) : y kB s (SmoothStripChart.center+a)<UB := by
  unfold y; norm_num; linarith [(kB_wide s hs).1]
private theorem kAc : Continuous kA := by unfold kA; fun_prop
private theorem kBc : Continuous kB := by unfold kB; fun_prop

def uA (p : R2) : ℝ := (5*p.1-3*p.2-734)/2
def uB (p : R2) : ℝ := (159-p.1-2*p.2)/2

def affineA : R2 ≃ₜ R2 where
  toFun p := ((734+2*p.1+3*unnormY LA UA p.2)/5,unnormY LA UA p.2)
  invFun p := (uA p,normY LA UA p.2)
  left_inv := by rintro ⟨s,t⟩; apply Prod.ext <;> norm_num [uA,unnormY,normY] <;> ring
  right_inv := by rintro ⟨x,y⟩; apply Prod.ext <;> norm_num [uA,unnormY,normY] <;> ring
  continuous_toFun := by unfold unnormY; fun_prop
  continuous_invFun := by unfold uA normY; fun_prop

def affineB : R2 ≃ₜ R2 where
  toFun p := (unnormY LB UB p.2,(159-2*p.1-unnormY LB UB p.2)/2)
  invFun p := (uB p,normY LB UB p.1)
  left_inv := by rintro ⟨s,t⟩; apply Prod.ext <;> norm_num [uB,unnormY,normY] <;> ring
  right_inv := by rintro ⟨x,y⟩; apply Prod.ext <;> norm_num [uB,unnormY,normY] <;> ring
  continuous_toFun := by unfold unnormY; fun_prop
  continuous_invFun := by unfold uB normY; fun_prop

def chartA : RelativeChartMotion.Chart (X := R2) (K := Rect) :=
  SmoothStripChart.chart kA LA UA (by norm_num) kAc monoA lowA highA affineA

def chartB : RelativeChartMotion.Chart (X := R2) (K := Rect) :=
  SmoothStripChart.chart kB LB UB (by norm_num) kBc monoB lowB highB affineB

def stripA : Set R2 := {p | uA p∈Icc s₀ s₁ ∧ p.2∈Icc LA UA}
def stripB : Set R2 := {p | uB p∈Icc s₀ s₁ ∧ p.1∈Icc LB UB}

theorem rangeA : range chartA.map=stripA := by
  rw [chartA,chart_range,affineA.image_eq_preimage]
  ext p
  change uA p∈Icc s₀ s₁ ∧ normY LA UA p.2∈Icc (-b) b ↔ uA p∈Icc s₀ s₁ ∧ p.2∈Icc LA UA
  norm_num [normY,Set.mem_Icc]
  intro _ _; constructor <;> rintro ⟨hl,hh⟩ <;> exact ⟨by linarith,by linarith⟩
theorem rangeB : range chartB.map=stripB := by
  rw [chartB,chart_range,affineB.image_eq_preimage]
  ext p
  change uB p∈Icc s₀ s₁ ∧ normY LB UB p.1∈Icc (-b) b ↔ uB p∈Icc s₀ s₁ ∧ p.1∈Icc LB UB
  norm_num [normY,Set.mem_Icc]
  intro _ _; constructor <;> rintro ⟨hl,hh⟩ <;> exact ⟨by linarith,by linarith⟩

theorem baseA (p : Rect) : uA (chartA.map p)=p.1.val := by
  change (affineA.symm (affineA (coords (H kA LA UA _ kAc monoA lowA highA p)))).1=p.1.val
  rw [Homeomorph.symm_apply_apply]; rfl
theorem baseB (p : Rect) : uB (chartB.map p)=p.1.val := by
  change (affineB.symm (affineB (coords (H kB LB UB _ kBc monoB lowB highB p)))).1=p.1.val
  rw [Homeomorph.symm_apply_apply]; rfl

theorem sideA (p : Rect) (hp : p.2.val= -b ∨ p.2.val=b) :
    chartA.map p=affineA (coords p) := by
  unfold chartA SmoothStripChart.chart
  simp only [Function.comp_apply]
  rw [H_side _ _ _ _ _ _ _ _ _ hp]
theorem sideB (p : Rect) (hp : p.2.val= -b ∨ p.2.val=b) :
    chartB.map p=affineB (coords p) := by
  unfold chartB SmoothStripChart.chart
  simp only [Function.comp_apply]
  rw [H_side _ _ _ _ _ _ _ _ _ hp]

theorem germA (p : Rect) (hp : p.2.val∈Icc (-a) a) (z : ℝ) :
    chartA.map p=projection (A (p.1.val,p.2.val+SmoothStripChart.center,z)) := by
  rw [chartA,chart_germ _ _ _ _ _ _ _ _ _ _ hp]
  change ((734+2*p.1.val+3*unnormY LA UA (normY LA UA (y kA p.1.val (p.2.val+SmoothStripChart.center))))/5,
    unnormY LA UA (normY LA UA (y kA p.1.val (p.2.val+SmoothStripChart.center))))=_
  rw [unnorm_norm LA UA (by norm_num)]
  rfl

theorem germB (p : Rect) (hp : p.2.val∈Icc (-a) a) (z : ℝ) :
    chartB.map p=projection (B (p.1.val,p.2.val+SmoothStripChart.center,z)) := by
  rw [chartB,chart_germ _ _ _ _ _ _ _ _ _ _ hp]
  change (unnormY LB UB (normY LB UB (y kB p.1.val (p.2.val+SmoothStripChart.center))),
    (159-2*p.1.val-unnormY LB UB (normY LB UB (y kB p.1.val (p.2.val+SmoothStripChart.center))))/2)=_
  rw [unnorm_norm LB UB (by norm_num)]
  rfl

/-- The original model rectangle has a strict margin in all directions. -/
theorem original_inside (s v : ℝ) (hs : s∈Icc (0:ℝ) 1) (hv : v∈Icc (-1/40:ℝ) (17/8)) :
    s∈Ioo s₀ s₁ ∧ v-SmoothStripChart.center∈Ioo (-a) a := by
  change ((-1/40:ℝ)<s ∧ s<41/40) ∧ (-(13/12:ℝ)<v-21/20 ∧ v-21/20<13/12)
  exact ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,⟨by linarith [hv.1],by linarith [hv.2]⟩⟩

#print axioms kA_wide
#print axioms kB_wide
#print axioms rangeA
#print axioms rangeB
#print axioms baseA
#print axioms baseB
#print axioms germA
#print axioms germB
#print axioms original_inside
end KnotGeometry.BlueIndependentStripCharts
