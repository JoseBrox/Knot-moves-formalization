import KnotGeometry.BlueSeparatedChart

/-! Read the complete inverse image of the two straight standard legs
in the modified chart. Their physical projections are piecewise affine;
the leftward bias near the lower attachment avoids the horizontal
retained lower edge. -/
noncomputable section
namespace KnotGeometry.BlueSeparatedLegs
open Set PolygonCycle PolygonRealization SlabMoves
open GraphDisks PanelDisks MarkedDiskCollars SourcePassages CollarStraightening StraightenedRegions
open BlueSeparatedChart BlueStandardBandCore BlueStandardSurvivor BlueRadialBand
open FramingCoordinates
set_option maxHeartbeats 1500000

theorem ramp_at (s : ℝ) : ramp s (lowerY s)=0 := by simp [ramp]

theorem ramp_one (s y : ℝ) (hy : lowerY s+2≤y) : ramp s y=1 := by
  unfold ramp
  rw [min_eq_left (by linarith),max_eq_right zero_le_one]

theorem ramp_positive (s y : ℝ) (hy : lowerY s<y) : 0<ramp s y := by
  unfold ramp
  exact (lt_min zero_lt_one (by linarith : 0<(y-lowerY s)/2)).trans_le (le_max_right _ _)

theorem newHat_on (s y : ℝ) (hs : |s|≤1/10) (hy : y≤200) : newHat y s=ramp s y := by
  have ht : topTaper y=1 := by unfold topTaper; rw [min_eq_left (by linarith),max_eq_right zero_le_one]
  unfold newHat
  rw [ht,mul_one]
  by_cases h : y≤190
  · rw [hat_off (by norm_num) (Or.inl (by linarith)),max_eq_right (show 0≤ramp s y from (clamp_bounds ((y-lowerY s)/2)).1)]
  · rw [ramp_one s y (by unfold lowerY; linarith [(abs_le.mp hs).2]),max_eq_right (hat_bounds y).2]

theorem newCenter_on (s y : ℝ) (hs : |s|≤1/20) (hy : y≤200) :
    newCenter (y,s)=1/2+(5*s-bias y)*ramp s y/20 := by
  have hg : gate s=1 := by unfold gate; rw [min_eq_left (by linarith),max_eq_right zero_le_one]
  have hs' : |s|≤1/10 := hs.trans (by norm_num)
  unfold newCenter
  rw [hg,rawCenter_value _ _ hs',newHat_on s y hs' hy]
  simp [mix]
  ring

def flatLeg (s y : ℝ) : R3 := (30+(5*s-bias y)*ramp s y,y,s)

def physicalLeg (s y : ℝ) : R3 := (flatten gridA).symm (flatLeg s y)

theorem physicalLeg_projection (s y : ℝ) : projection (physicalLeg s y)=(30+(5*s-bias y)*ramp s y,y) := rfl

theorem flatLeg_continuous (s : ℝ) : Continuous (flatLeg s) := by unfold flatLeg bias ramp; fun_prop

theorem physicalLeg_continuous (s : ℝ) : Continuous (physicalLeg s) := (flatten gridA).symm.continuous.comp (flatLeg_continuous s)

theorem newAx_leg (s y : ℝ) (hs : |s|≤1/20) (hy : y≤200) : newAx (flatLeg s y)=(30,y,s) := by
  unfold flatLeg
  rw [newAx_value]
  have he : (30+(5*s-bias y)*ramp s y-20)/20=newCenter (y,s) := by rw [newCenter_on _ _ hs hy]; ring
  rw [he,warp_at (newCenter_bounds _).1 (newCenter_bounds _).2]
  norm_num

def ayY (s y : ℝ) : ℝ := (ay (30,y,s)).2.1

theorem ay_value (s y : ℝ) : ay (30,y,s)=(30,ayY s y,s) := rfl

theorem ayY_strict (s : ℝ) : StrictMono (ayY s) := by
  have hc : Continuous (ayY s) := (continuous_fst.comp continuous_snd).comp (ay.continuous.comp (by fun_prop))
  have hi : Function.Injective (ayY s) := by
    intro x y he
    have hh : ay (30,x,s)=ay (30,y,s) := by rw [ay_value,ay_value,he]
    exact congrArg (fun p : R3 => p.2.1) (ay.injective hh)
  rcases hc.strictMono_of_inj hi with h|h
  · exact h
  · have hh := h (show (0:ℝ)<200 by norm_num)
    have h0 : ay (30,0,s)=(30,0,s) := by
      unfold ay; exact yStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num) (Or.inl (by norm_num))
    have h1 : ay (30,200,s)=(30,200,s) := by
      unfold ay; exact yStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num) (Or.inr (Or.inl (by norm_num)))
    unfold ayY at hh
    rw [h0,h1] at hh
    norm_num at hh

theorem ayY_lower (s : ℝ) (hs : |s|≤1/10) : ayY s (lowerY s)=2200/23 := by
  have h : ay (30,lowerY s,s)=(30,2200/23,s) := by
    unfold ay
    apply yStraight_at _ _ _ _ _ _ _ _ _ rfl _ _ (abs_le.mp hs).1 (abs_le.mp hs).2
    · unfold lowerY; ring
    · norm_num
  exact congrArg (fun p : R3 => p.2.1) h

theorem ayY_upper (s : ℝ) : ayY s 200=200 := by
  have h : ay (30,200,s)=(30,200,s) := by
    unfold ay; exact yStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num) (Or.inr (Or.inl (by norm_num)))
  exact congrArg (fun p : R3 => p.2.1) h

theorem ayY_interval (s : ℝ) (hs : |s|≤1/20) : ayY s '' Icc (lowerY s) 200=Icc (2200/23) 200 := by
  have hm := (ayY_strict s).monotone
  have hl := ayY_lower s (hs.trans (by norm_num))
  have hu := ayY_upper s
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hl ▸ hm hx.1,hu ▸ hm hx.2⟩
  · intro hy
    obtain ⟨⟨a,b,c⟩,he⟩ := ay.surjective (30,y,s)
    have hx : a=30 := congrArg Prod.fst he
    have hz : c=s := congrArg (fun p : R3 => p.2.2) he
    subst a; subst c
    rw [ay_value] at he
    have hb : ayY s b=y := congrArg (fun p : R3 => p.2.1) he
    refine ⟨b,⟨?_,?_⟩,hb⟩
    · by_contra hn
      have hh := ayY_strict s (lt_of_not_ge hn)
      rw [hb,hl] at hh
      linarith [hy.1]
    · by_contra hn
      have hh := ayY_strict s (lt_of_not_ge hn)
      rw [hb,hu] at hh
      linarith [hy.2]

theorem chart_leg (s y : ℝ) (hs : |s|≤1/20) (hy : y≤200) : chart (physicalLeg s y)=(30,ayY s y,s) := by
  change ay (newAx ((flatten gridA) ((flatten gridA).symm (flatLeg s y))))=_
  rw [Homeomorph.apply_symm_apply,newAx_leg _ _ hs hy,ay_value]

theorem standardLeg_eq (v : Time) : standardLeg v=(fun y : ℝ => (30,y,BlueSourceBand.height v)) '' Icc (2200/23) 200 := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    refine ⟨200-q,⟨?_,by linarith [hq.1]⟩,rfl⟩
    unfold finishQ at hq
    linarith [hq.2]
  · rintro ⟨y,hy,rfl⟩
    refine ⟨200-y,⟨by linarith [hy.2],?_⟩,?_⟩
    · unfold finishQ; linarith [hy.1]
    · simp

theorem height_small (v : Time) : |BlueSourceBand.height v|≤1/20 := by
  have h := v.property
  unfold BlueSourceBand.height
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

def leg (v : Time) : Set R3 := physicalLeg (BlueSourceBand.height v) '' Icc (lowerY (BlueSourceBand.height v)) 200

/-- The entire physical leg, not just its endpoints, is carried to the
standard leg by the modified straightening chart. -/
theorem leg_image (v : Time) : chart '' leg v=standardLeg v := by
  unfold leg
  rw [Set.image_image,standardLeg_eq]
  ext p
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨ayY (BlueSourceBand.height v) y,?_,(chart_leg _ _ (height_small v) hy.2).symm⟩
    rw [← ayY_interval _ (height_small v)]
    exact ⟨y,hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    rw [← ayY_interval _ (height_small v)] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨x,hx,chart_leg _ _ (height_small v) hx.2⟩

#print axioms newHat_on
#print axioms newCenter_on
#print axioms newAx_leg
#print axioms ayY_strict
#print axioms ayY_interval
#print axioms physicalLeg_projection
#print axioms leg_image
end KnotGeometry.BlueSeparatedLegs
