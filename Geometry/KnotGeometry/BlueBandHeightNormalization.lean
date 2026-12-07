import KnotGeometry.BlueBandPlanarize
import KnotGeometry.TwoPointSlab

/-! Remove the source-radius dependence from the planarized band.
Use two ordered height marks on each fibre, with a cutoff at the
sides of the collar. The lower passage is fixed, and on the upper
passage the entire marked interval is carried monotonically to the
fixed standard interval. -/
noncomputable section
namespace KnotGeometry.BlueBandHeightNormalization
open Set PolygonCycle PolygonRealization SlabMoves FramedTubes FramingCoordinates
open BlueSeamAffine BlueRadialBand BlueBandStrip BlueBandPlanarize
open GraphDisks CollarStraightening StraightenedRegions PanelDisks Figure2Realizations
open TwoPointSlab
set_option maxHeartbeats 1500000

/-- The nonconstant radius-dependent profile is confined to q < 2. -/
theorem lower_profile (ρ q v : ℝ) (hq : 2≤q) : hValue ρ q v 0=(v-1/2)/10 := by
  unfold hValue hCenter cc dd
  rw [weight_lower _ hq]
  ring

def taper (p : Plane) : ℝ := hat 30 10 p.1 * max 0 (min 1 (210-p.2))

theorem taper_bounds (p : Plane) : 0≤taper p ∧ taper p≤1 := by
  have h : 0≤hat 30 10 p.1 ∧ hat 30 10 p.1≤1 := by
    unfold hat
    exact ⟨le_max_left _ _,max_le zero_le_one (by have := abs_nonneg (p.1-30); linarith)⟩
  have h' : 0≤max 0 (min 1 (210-p.2)) ∧ max 0 (min 1 (210-p.2))≤1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  exact ⟨mul_nonneg h.1 h'.1,by simpa [taper] using mul_le_mul h.2 h'.2 h'.1 zero_le_one⟩

theorem taper_continuous : Continuous taper := by unfold taper hat; fun_prop

theorem taper_at (q : ℝ) (hq : 0≤q) : taper (30,200-q)=1 := by
  unfold taper
  rw [hat_at]
  change 1*max 0 (min 1 (210-(200-q)))=1
  rw [min_eq_left (by linarith),max_eq_right zero_le_one,one_mul]

def a (ρ : ℝ) (p : Plane) : ℝ := mix (1/4) (5*hValue ρ (qClip p.2) 0 0+1/2) (taper p)
def b (ρ : ℝ) (p : Plane) : ℝ := mix (3/4) (5*hValue ρ (qClip p.2) 1 0+1/2) (taper p)

theorem marks_bounds (ρ : ℝ) (p : Plane) : 0<a ρ p ∧ a ρ p<b ρ p ∧ b ρ p<1 := by
  have h0 := abs_le.mp (height_bound ρ (qClip p.2) zeroTime (qClip_bounds p.2).1)
  have h1 := abs_le.mp (height_bound ρ (qClip p.2) oneTime (qClip_bounds p.2).1)
  change -(2/25:ℝ)≤hValue ρ (qClip p.2) 0 0 ∧ hValue ρ (qClip p.2) 0 0≤2/25 at h0
  change -(2/25:ℝ)≤hValue ρ (qClip p.2) 1 0 ∧ hValue ρ (qClip p.2) 1 0≤2/25 at h1
  obtain ⟨hw,hw'⟩ := taper_bounds p
  have hlo : (1/10:ℝ)≤a ρ p := mix_ge (by norm_num) (by linarith [h0.1]) hw hw'
  have hhi : b ρ p≤9/10 := mix_le (by norm_num) (by linarith [h1.2]) hw hw'
  have hgap : b ρ p-a ρ p=mix (1/2) (5*cc ρ (qClip p.2)) (taper p) := by
    unfold a b mix hValue
    ring
  have hpos : 0<min (1/2:ℝ) (5*cc ρ (qClip p.2)) := lt_min (by norm_num) (by linarith [slope_pos ρ (qClip p.2)])
  have hh : min (1/2:ℝ) (5*cc ρ (qClip p.2))≤b ρ p-a ρ p := by
    rw [hgap]
    exact mix_ge (min_le_left _ _) (min_le_right _ _) hw hw'
  exact ⟨by linarith,by linarith,by linarith⟩

theorem a_continuous (ρ : ℝ) : Continuous (a ρ) := by
  have hq : Continuous (fun p : Plane => qClip p.2) := by unfold qClip; fun_prop
  have ht := taper_continuous
  unfold a mix hValue hCenter cc dd weight BlueSeamAffine.radius
  fun_prop

theorem b_continuous (ρ : ℝ) : Continuous (b ρ) := by
  have hq : Continuous (fun p : Plane => qClip p.2) := by unfold qClip; fun_prop
  have ht := taper_continuous
  unfold b mix hValue hCenter cc dd weight BlueSeamAffine.radius
  fun_prop

def heightChart : R3 ≃ₜ Space where
  toFun p := ((p.1,p.2.1),5*p.2.2+1/2)
  invFun p := (p.1.1,p.1.2,(p.2-1/2)/5)
  left_inv := by rintro ⟨x,y,z⟩; norm_num <;> ring
  right_inv := by rintro ⟨⟨x,y⟩,z⟩; norm_num <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def normalize (ρ : ℝ) : R3 ≃ₜ R3 := heightChart.trans
  ((TwoPointSlab.homeo (a ρ) (b ρ) (1/4) (3/4) (a_continuous ρ) (b_continuous ρ)
    (marks_bounds ρ) (by norm_num) (by norm_num) (by norm_num)).trans heightChart.symm)

def normHeight (ρ : ℝ) (p : Plane) (z : ℝ) : ℝ :=
  (TwoPointSlab.value (a ρ) (b ρ) (1/4) (3/4) p (5*z+1/2)-1/2)/5

theorem normalize_value (ρ x y z : ℝ) : normalize ρ (x,y,z)=(x,y,normHeight ρ (x,y) z) := rfl

theorem normHeight_strict (ρ : ℝ) (p : Plane) : StrictMono (normHeight ρ p) := by
  intro z w hzw
  have h := TwoPointSlab.value_strict (a ρ) (b ρ) (1/4) (3/4) (a_continuous ρ) (b_continuous ρ)
    (marks_bounds ρ) (by norm_num) (by norm_num) (by norm_num) p (show 5*z+1/2<5*w+1/2 by linarith)
  unfold normHeight
  linarith

theorem normHeight_off (ρ : ℝ) (p : Plane) (z : ℝ) (hz : z≤ -1/10 ∨ 1/10≤z) : normHeight ρ p z=z := by
  have h : 5*z+1/2≤0 ∨ 1≤5*z+1/2 := hz.imp (by intro h; linarith) (by intro h; linarith)
  unfold normHeight
  rw [TwoPointSlab.value_off _ _ _ _ (marks_bounds ρ) (by norm_num) (by norm_num) (by norm_num) p _ h]
  ring

theorem marks_at (ρ q : ℝ) (hq : 0≤q) (hq' : q≤finishQ) :
    a ρ (30,200-q)=5*hValue ρ q 0 0+1/2 ∧ b ρ (30,200-q)=5*hValue ρ q 1 0+1/2 := by
  unfold a b
  rw [taper_at q hq,show (30,200-q).2=200-q by rfl,qClip_at q hq hq']
  simp [mix]

theorem normalize_band (ρ q : ℝ) (v : Time) (hq : 0≤q) (hq' : q≤finishQ) :
    normalize ρ (30,200-q,hValue ρ q v.val 0)=(30,200-q,BlueSourceBand.height v) := by
  rw [normalize_value]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  unfold normHeight BlueSourceBand.height
  obtain ⟨ha,hb⟩ := marks_at ρ q hq hq'
  have he : 5*hValue ρ q v.val 0+1/2=a ρ (30,200-q)+(b ρ (30,200-q)-a ρ (30,200-q))*v.val := by
    rw [ha,hb]
    unfold hValue
    ring
  rw [he,TwoPointSlab.value_affine _ _ _ _ (marks_bounds ρ) (by norm_num) (by norm_num) (by norm_num) _ _ v.property.1 v.property.2]
  ring

theorem marks_off (ρ : ℝ) (p : Plane) (h : p.1≤20 ∨ 40≤p.1 ∨ p.2≤198 ∨ 210≤p.2) :
    a ρ p=1/4 ∧ b ρ p=3/4 := by
  have ht : taper p=0 ∨ 2≤qClip p.2 := by
    rcases h with hx|hx|hy|hy
    · left; unfold taper; rw [hat_off (by norm_num) (Or.inl (by linarith)),zero_mul]
    · left; unfold taper; rw [hat_off (by norm_num) (Or.inr (by linarith)),zero_mul]
    · right; unfold qClip; exact (le_min (by linarith [finish_pos]) (by linarith)).trans (le_max_right _ _)
    · left; unfold taper; rw [max_eq_left ((min_le_right _ _).trans (by linarith)),mul_zero]
  rcases ht with ht|ht
  · simp [a,b,mix,ht]
  · unfold a b
    rw [lower_profile _ _ _ ht,lower_profile _ _ _ ht]
    norm_num [mix] <;> constructor <;> ring

theorem normalize_fixed (ρ x y z : ℝ)
    (h : x≤20 ∨ 40≤x ∨ y≤198 ∨ 210≤y ∨ z≤ -1/10 ∨ 1/10≤z) : normalize ρ (x,y,z)=(x,y,z) := by
  rw [normalize_value]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  rcases h with h|h|h|h|h|h
  all_goals first
    | exact normHeight_off ρ _ _ (Or.inl h)
    | exact normHeight_off ρ _ _ (Or.inr h)
    | have hm := marks_off ρ (x,y) (by tauto)
      unfold normHeight
      rw [TwoPointSlab.value_identity _ _ _ _ (by norm_num) (by norm_num) _ _ hm.1 hm.2]
      ring

/-- Apart from the upper marked passage, all original retained A
strands are fixed pointwise by the normalization. -/
theorem normalize_retained (ρ : ℝ) (p : R3) (hp : p∈transportedA) (hy : p.2.1≠200) : normalize ρ p=p := by
  rcases p with ⟨x,y,z⟩
  by_cases hb : (x,y,z)∈box gridA
  · have hm : (x,y,z)∈markedA := by rw [← A_exact_region]; exact ⟨hp,hb⟩
    rcases hm with hm|hm
    · obtain ⟨s,_,_,he⟩ := hm
      exact (hy (congrArg (fun p : R3 => p.2.1) he)).elim
    · obtain ⟨s,_,_,he⟩ := hm
      have hy : y=2200/23 := congrArg (fun p : R3 => p.2.1) he
      exact normalize_fixed ρ x y z (Or.inr (Or.inr (Or.inl (by linarith))))
  · apply normalize_fixed
    by_contra hn
    push_neg at hn
    apply hb
    refine ⟨?_,?_⟩
    · change 20≤x ∧ x≤40 ∧ 80≤y ∧ y≤210
      exact ⟨hn.1.le,hn.2.1.le,by linarith [hn.2.2.1],hn.2.2.2.1.le⟩
    · change -(↑MarkedDiskCollars.width : ℝ) ≤ z ∧ z ≤ (↑MarkedDiskCollars.width : ℝ)
      constructor <;> norm_num [MarkedDiskCollars.width] <;> linarith [hn.2.2.2.2.1,hn.2.2.2.2.2]

#print axioms lower_profile
#print axioms taper_bounds
#print axioms marks_bounds
#print axioms normalize_value
#print axioms normHeight_strict
#print axioms normHeight_off
#print axioms marks_at
#print axioms normalize_band
#print axioms normalize_fixed
#print axioms normalize_retained
end KnotGeometry.BlueBandHeightNormalization
