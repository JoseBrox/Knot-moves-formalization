import KnotGeometry.BlueStandardSurvivor

/-! A modified straightening of the original graph-disk collar. The
extended transverse tilt separates the projections of the standard
legs without changing the original retained curves in the chart. -/
noncomputable section
namespace KnotGeometry.BlueSeparatedChart
open Set PolygonCycle PolygonRealization SlabMoves
open GraphDisks PanelDisks MarkedDiskCollars SourcePassages CollarStraightening StraightenedRegions
open BlueStandardBandCore BlueStandardSurvivor BlueRadialBand
set_option maxHeartbeats 1500000

def lowerY (s : ℝ) : ℝ := 2200/23+240*s/23

def ramp (s y : ℝ) : ℝ := max 0 (min 1 ((y-lowerY s)/2))
def topTaper (y : ℝ) : ℝ := max 0 (min 1 ((210-y)/10))
def newHat (y s : ℝ) : ℝ := max (hat 200 10 y) (ramp s y*topTaper y)
def bias (y : ℝ) : ℝ := max 0 (min 1 ((200-y)/10))
def gate (s : ℝ) : ℝ := max 0 (min 1 (2-20*|s|))

theorem clamp_bounds (r : ℝ) : 0≤max 0 (min 1 r) ∧ max 0 (min 1 r)≤1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem hat_bounds (y : ℝ) : 0≤hat 200 10 y ∧ hat 200 10 y≤1 := by
  unfold hat
  exact ⟨le_max_left _ _,max_le zero_le_one (by have := abs_nonneg (y-200); linarith)⟩

theorem newHat_bounds (y s : ℝ) : 0≤newHat y s ∧ newHat y s≤1 := by
  have hh := hat_bounds y
  have hr := clamp_bounds ((y-lowerY s)/2)
  have ht := clamp_bounds ((210-y)/10)
  exact ⟨hh.1.trans (le_max_left _ _),max_le hh.2 (by simpa [ramp,topTaper] using mul_le_mul hr.2 ht.2 ht.1 zero_le_one)⟩

def oldCenter (p : Plane) := CollarStraightening.center (1/2) (1/4) 200 10 p

def rawCenter (y s : ℝ) : ℝ := max (2/5) (min (3/5) (1/2+s*newHat y s/4-ramp s y*bias y/20))

def newCenter (p : Plane) : ℝ := mix (oldCenter p) (rawCenter p.1 p.2) (gate p.2)

theorem old_bounds (p : Plane) : (19/40:ℝ)≤oldCenter p ∧ oldCenter p≤21/40 := by
  unfold oldCenter CollarStraightening.center
  rw [abs_of_nonneg (by norm_num : 0≤(1/4:ℝ))]
  constructor
  · exact (by norm_num : (19/40:ℝ)≤1/2-(1/4)/10).trans (le_max_left _ _)
  · apply max_le (by norm_num)
    exact (min_le_left _ _).trans (by norm_num)

theorem old_pos (p : Plane) : 0<oldCenter p ∧ oldCenter p<1 := by
  have h := old_bounds p
  constructor <;> linarith

theorem newCenter_bounds (p : Plane) : 0<newCenter p ∧ newCenter p<1 := by
  have h := old_bounds p
  have h' : (2/5:ℝ)≤rawCenter p.1 p.2 ∧ rawCenter p.1 p.2≤3/5 := ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have hw := clamp_bounds (2-20*|p.2|)
  exact ⟨(by norm_num : (0:ℝ)<2/5).trans_le (mix_ge (by linarith [h.1]) h'.1 hw.1 hw.2),
    (mix_le (by linarith [h.2]) h'.2 hw.1 hw.2).trans_lt (by norm_num)⟩

theorem newCenter_continuous : Continuous newCenter := by
  unfold newCenter oldCenter rawCenter newHat ramp topTaper bias gate lowerY CollarStraightening.center hat mix
  fun_prop

theorem newCenter_off_height (y s : ℝ) (hs : 1/10≤|s|) : newCenter (y,s)=oldCenter (y,s) := by
  have hg : gate s=0 := by
    unfold gate
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  simp [newCenter,hg,mix]

theorem rawCenter_value (y s : ℝ) (hs : |s|≤1/10) : rawCenter y s=1/2+s*newHat y s/4-ramp s y*bias y/20 := by
  have hn := newHat_bounds y s
  have hh : |s*newHat y s|≤1/10 := by
    rw [abs_mul,abs_of_nonneg hn.1]
    exact (mul_le_mul_of_nonneg_left hn.2 (abs_nonneg s)).trans (by simpa using hs)
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  have hr := clamp_bounds ((y-lowerY s)/2)
  have hb := clamp_bounds ((200-y)/10)
  have h0 : 0≤ramp s y*bias y := mul_nonneg hr.1 hb.1
  have h1 : ramp s y*bias y≤1 := by simpa [ramp,bias] using mul_le_mul hr.2 hb.2 hb.1 zero_le_one
  unfold rawCenter
  rw [min_eq_right (by linarith),max_eq_right (by linarith)]

theorem oldCenter_value (y s : ℝ) (hs : |s|≤1/10) : oldCenter (y,s)=1/2+s*hat 200 10 y/4 := by
  have hh := hat_bounds y
  have h : |s*hat 200 10 y|≤1/10 := by
    rw [abs_mul,abs_of_nonneg hh.1]
    exact (mul_le_mul_of_nonneg_left hh.2 (abs_nonneg s)).trans (by simpa using hs)
  obtain ⟨hl,hu⟩ := abs_le.mp h
  unfold oldCenter CollarStraightening.center
  change max (1/2-|(1/4:ℝ)|/10) (min (1/2+|(1/4:ℝ)|/10) (1/2+(1/4)*s*hat 200 10 y))=_
  rw [abs_of_nonneg (by norm_num : 0≤(1/4:ℝ)),min_eq_right (by linarith),max_eq_right (by linarith)]
  ring

theorem newCenter_eq_of_hat (y s : ℝ) (h : newHat y s=hat 200 10 y) (hb : ramp s y*bias y=0) : newCenter (y,s)=oldCenter (y,s) := by
  by_cases hs : 1/10≤|s|
  · exact newCenter_off_height y s hs
  · have hs' := (lt_of_not_ge hs).le
    unfold newCenter
    rw [rawCenter_value _ _ hs',h,hb,zero_div,sub_zero,← oldCenter_value _ _ hs']
    simp [mix]
    ring

theorem newCenter_upper (s : ℝ) : newCenter (200,s)=oldCenter (200,s) := by
  apply newCenter_eq_of_hat
  · rw [hat_at]
    exact le_antisymm (newHat_bounds 200 s).2 (by unfold newHat; rw [hat_at]; exact le_max_left _ _)
  · simp [bias]

theorem newCenter_lower (s : ℝ) (hs : |s|≤1/10) : newCenter (lowerY s,s)=oldCenter (lowerY s,s) := by
  apply newCenter_eq_of_hat
  · have hh : hat 200 10 (lowerY s)=0 := hat_off (by norm_num) (Or.inl (by unfold lowerY; linarith [(abs_le.mp hs).2]))
    simp [newHat,ramp,hh]
  · simp [ramp]

theorem newCenter_off_y (y s : ℝ) (hy : y≤80 ∨ 210≤y) : newCenter (y,s)=oldCenter (y,s) := by
  by_cases hs : 1/10≤|s|
  · exact newCenter_off_height y s hs
  have hr : y≤80 → ramp s y=0 := by
    intro hy
    unfold ramp lowerY
    exact max_eq_left ((min_le_right _ _).trans (by linarith [(abs_le.mp (lt_of_not_ge hs).le).1]))
  apply newCenter_eq_of_hat
  · rcases hy with hy|hy
    · have hh : hat 200 10 y=0 := hat_off (by norm_num) (Or.inl (by linarith))
      simp [newHat,hh,hr hy]
    · have hh : hat 200 10 y=0 := hat_off (by norm_num) (Or.inr (by linarith))
      have ht : topTaper y=0 := by
        unfold topTaper
        exact max_eq_left ((min_le_right _ _).trans (by linarith))
      simp [newHat,hh,ht]
  · rcases hy with hy|hy
    · simp [hr hy]
    · have hb : bias y=0 := by
        unfold bias
        exact max_eq_left ((min_le_right _ _).trans (by linarith))
      simp [hb]

def newAx : R3 ≃ₜ R3 := (xChart 20 40 (by norm_num)).trans
  ((SlabMoves.vertical newCenter (fun _ => 1/2) newCenter_continuous continuous_const newCenter_bounds
    (fun _ => by norm_num)).trans (xChart 20 40 (by norm_num)).symm)

theorem newAx_value (x y s : ℝ) : newAx (x,y,s)=(20+20*warp (newCenter (y,s)) (1/2) ((x-20)/20),y,s) := by
  change (20+(40-20)*warp (newCenter (y,s)) (1/2) ((x-20)/(40-20)),y,s)=_
  norm_num

theorem ax_value (x y s : ℝ) : ax (x,y,s)=(20+20*warp (oldCenter (y,s)) (1/2) ((x-20)/20),y,s) := by
  unfold ax
  rw [xStraight_value]
  norm_num [oldCenter]

theorem newAx_eq (x y s : ℝ) (h : newCenter (y,s)=oldCenter (y,s)) : newAx (x,y,s)=ax (x,y,s) := by
  rw [newAx_value,ax_value,h]

theorem newAx_off (x y s : ℝ) (h : x≤20 ∨ 40≤x ∨ y≤80 ∨ 210≤y ∨ 1/10≤|s|) : newAx (x,y,s)=ax (x,y,s) := by
  rcases h with hx|hx|hy|hy|hs
  · rw [newAx_value,ax_value,warp_below (newCenter_bounds _).1 (by linarith),warp_below (old_pos _).1 (by linarith)]
  · rw [newAx_value,ax_value,warp_above (newCenter_bounds _).2 (by linarith),warp_above (old_pos _).2 (by linarith)]
  · exact newAx_eq _ _ _ (newCenter_off_y _ _ (Or.inl hy))
  · exact newAx_eq _ _ _ (newCenter_off_y _ _ (Or.inr hy))
  · exact newAx_eq _ _ _ (newCenter_off_height _ _ hs)

def chart : R3 ≃ₜ R3 := (flatten gridA).trans (newAx.trans ay)

/-- The modified chart agrees with the original on every retained source point. -/
theorem chart_retained (p : R3) (hp : p∈other Figure2Realizations.panelA 2) : chart p=chartA p := by
  change ay (newAx (flatten gridA p))=ay (ax (flatten gridA p))
  congr 1
  by_cases hb : chartA p∈box gridA
  · have hm : chartA p∈markedA := by rw [← A_exact_region]; exact ⟨⟨p,hp,rfl⟩,hb⟩
    rcases hm with hm|hm
    · obtain ⟨s,hs,hs',he⟩ := hm
      have hf : flatten gridA p=(30+5*s,200,s) := by
        apply straightA.injective
        rw [← flatA0 s hs hs',A0_straight s hs hs']
        exact he
      rw [hf]
      exact newAx_eq _ _ _ (newCenter_upper s)
    · obtain ⟨s,hs,hs',he⟩ := hm
      have hf : flatten gridA p=(30,lowerY s,s) := by
        apply straightA.injective
        change straightA (flatten gridA p)=straightA (30,2200/23+240*s/23,s)
        rw [← flatA1 s hs hs',A1_straight s hs hs']
        exact he
      rw [hf]
      exact newAx_eq _ _ _ (newCenter_lower s (abs_le.mpr ⟨hs,hs'⟩))
  · rcases hf : flatten gridA p with ⟨x,y,s⟩
    apply newAx_off
    by_contra hn
    push_neg at hn
    apply hb
    rw [chartA_box]
    change gridA.insideR p ∧ -(width:ℝ)≤gridA.diffR p ∧ gridA.diffR p≤(width:ℝ)
    have hxy : p.1=x ∧ p.2.1=y ∧ gridA.diffR p=s := ⟨congrArg Prod.fst hf,congrArg (fun q : R3 => q.2.1) hf,congrArg (fun q : R3 => q.2.2) hf⟩
    obtain ⟨hx,hy,hz⟩ := hxy
    refine ⟨?_,?_⟩
    · change 20≤p.1 ∧ p.1≤40 ∧ 80≤p.2.1 ∧ p.2.1≤210
      rw [hx,hy]
      exact ⟨hn.1.le,hn.2.1.le,hn.2.2.1.le,hn.2.2.2.1.le⟩
    · rw [hz]
      have hh := abs_lt.mp hn.2.2.2.2
      norm_num [width]
      exact ⟨hh.1.le,hh.2.le⟩

#print axioms newHat_bounds
#print axioms newCenter_bounds
#print axioms newCenter_upper
#print axioms newCenter_lower
#print axioms newAx_off
#print axioms chart_retained
end KnotGeometry.BlueSeparatedChart
