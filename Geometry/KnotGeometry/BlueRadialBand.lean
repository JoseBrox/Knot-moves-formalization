import KnotGeometry.BlueSeamAffine

/-! The radialized central band in the actual A source. Its whole
projection stays strictly inside the blue graph disk footprint and
its graph height stays within the certified slab. Both attaching
arcs agree exactly with the previously audited band. The central
plane extends continuously to radius zero, which enables compact
uniform separation from the nonmarked source edges. -/
noncomputable section
namespace KnotGeometry.BlueRadialBand
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open BlueActualDetour BlueRoundCoordinates BlueReferenceSystem
open GraphDisks StraightenedRegions CollarStraightening PanelDisks Figure2Realizations
open BlueParallelBand (rad rad_bounds rad_eq timeValue timeValue_bounds)
open BlueSeamAffine
open scoped Topology
set_option maxHeartbeats 6000000

def finishQ : ℝ := 200-2200/23
theorem finish_pos : 2<finishQ := by norm_num [finishQ]

def qAt (ρ : ℝ) (u : Time) : ℝ := mix (rad ρ) finishQ u.val

theorem q_bounds (ρ : ℝ) (u : Time) : rad ρ≤qAt ρ u ∧ qAt ρ u≤finishQ := by
  have hr := (rad_bounds ρ).2
  have he : rad ρ≤finishQ := by linarith [finish_pos]
  exact ⟨mix_ge le_rfl he u.property.1 u.property.2,
    mix_le he le_rfl u.property.1 u.property.2⟩

theorem q_zero (ρ : ℝ) : qAt ρ zeroTime=rad ρ := by
  simp [qAt,mix,zeroTime]
theorem q_one (ρ : ℝ) : qAt ρ oneTime=finishQ := by
  simp [qAt,mix,oneTime]

theorem q_injective (ρ : ℝ) : Function.Injective (qAt ρ) := by
  intro u v h
  have hn : finishQ-rad ρ≠0 := by linarith [finish_pos,(rad_bounds ρ).2]
  have hh : (finishQ-rad ρ)*(u.val-v.val)=0 := by
    unfold qAt mix at h
    linear_combination h
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hn))

def planar (ρ : ℝ) (p : BlueActualDetour.Rect) : R3 :=
  forward ρ (qAt ρ p.1,p.2.val,0)

def flat (ρ : ℝ) (p : BlueActualDetour.Rect) : R3 := ax (planar ρ p)
def band (ρ : ℝ) (p : BlueActualDetour.Rect) : R3 := chartA.symm (flat ρ p)

theorem flat_value (ρ : ℝ) (p : BlueActualDetour.Rect) : chartA (band ρ p)=flat ρ p :=
  chartA.apply_symm_apply _

theorem flat_y (ρ : ℝ) (p : BlueActualDetour.Rect) :
    (flat ρ p).2.1=200-qAt ρ p.1 := rfl
theorem flat_z (ρ : ℝ) (p : BlueActualDetour.Rect) :
    (flat ρ p).2.2=hValue ρ (qAt ρ p.1) p.2.val 0 := rfl

theorem physical_value (ρ : ℝ) (hρ : 0<ρ) (p : BlueActualDetour.Rect) :
    band ρ p=physical ρ hρ (qAt ρ p.1,p.2.val,0) := rfl

theorem band_injective (ρ : ℝ) (hρ : 0<ρ) : Function.Injective (band ρ) := by
  intro p p' h
  rw [physical_value ρ hρ,physical_value ρ hρ] at h
  have hh := (physical ρ hρ).injective h
  apply Prod.ext
  · exact q_injective ρ (congrArg Prod.fst hh)
  · apply Subtype.ext
    exact congrArg (fun x : R3 => x.2.1) hh

theorem band_joint : Continuous (fun x : ℝ × BlueActualDetour.Rect => band x.1 x.2) := by
  have hr : Continuous rad := by unfold rad; fun_prop
  have hq : Continuous (fun x : ℝ × BlueActualDetour.Rect => qAt x.1 x.2.1) := by
    unfold qAt mix
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd.fst)).mul
      (hr.comp continuous_fst)).add ((continuous_subtype_val.comp continuous_snd.fst).mul continuous_const)
  have hb : Continuous beta := by
    unfold beta
    exact continuous_const.div (continuous_const.mul
      (continuous_const.sub (hr.div_const 120))) (fun x => by
        have h := (rad_bounds x).2
        nlinarith)
  have hm : Continuous middle := by
    unfold middle
    exact (continuous_const.sub (hr.div_const 120)).div
      (continuous_const.sub (hr.div_const 120)) (fun x => by
        have h := (rad_bounds x).2
        linarith)
  have hv : Continuous (fun x : ℝ × BlueActualDetour.Rect => x.2.2.val) :=
    continuous_subtype_val.comp continuous_snd.snd
  apply chartA.symm.continuous.comp
  apply ax.continuous.comp
  change Continuous (fun x : ℝ × BlueActualDetour.Rect =>
    (xValue x.1 (qAt x.1 x.2.1) x.2.2.val 0,200-qAt x.1 x.2.1,
      hValue x.1 (qAt x.1 x.2.1) x.2.2.val 0))
  unfold xValue hValue xCenter hCenter aa bb cc dd weight BlueSeamAffine.radius
  fun_prop

theorem planar_x (ρ q : ℝ) (v : Time) :
    xValue ρ q v.val 0=mix 30 (20+20*time ρ v.val) (weight q) := by
  unfold xValue xCenter aa bb time mix
  ring

theorem base_height (ρ q : ℝ) (v : Time) :
    (4-q/120)*time ρ v.val-2+q/120=
      BlueSourceBand.height v+(q-rad ρ)*(1-time ρ v.val)/120 := by
  rw [time_marked]
  have hn : 4-rad ρ/120≠0 := by linarith [(rad_bounds ρ).2]
  have ht : timeValue ρ v*(4-rad ρ/120)=BlueSourceBand.height v+2-rad ρ/120 := by
    unfold timeValue
    exact div_mul_cancel₀ _ hn
  linear_combination ht

theorem planar_h (ρ q : ℝ) (v : Time) :
    hValue ρ q v.val 0=mix (BlueSourceBand.height v)
      ((4-q/120)*time ρ v.val-2+q/120) (weight q) := by
  unfold hValue hCenter cc dd time mix BlueSourceBand.height
  ring

theorem x_inside (ρ q : ℝ) (v : Time) :
    20<xValue ρ q v.val 0 ∧ xValue ρ q v.val 0<40 := by
  rw [planar_x,time_marked]
  obtain ⟨ht,ht'⟩ := timeValue_bounds ρ v
  obtain ⟨hw,hw'⟩ := weight_bounds q
  let l := min (30:ℝ) (20+20*timeValue ρ v)
  let u := max (30:ℝ) (20+20*timeValue ρ v)
  have hl : 20<l := lt_min (by norm_num) (by linarith)
  have hu : u<40 := max_lt (by norm_num) (by linarith)
  exact ⟨hl.trans_le (mix_ge (min_le_left _ _) (min_le_right _ _) hw hw'),
    (mix_le (le_max_left _ _) (le_max_right _ _) hw hw').trans_lt hu⟩

theorem height_small (v : Time) :
    -(1/20:ℝ)≤BlueSourceBand.height v ∧ BlueSourceBand.height v≤1/20 := by
  unfold BlueSourceBand.height
  exact ⟨by linarith [v.property.1],by linarith [v.property.2]⟩

theorem h_inside (ρ q : ℝ) (v : Time) (hq : rad ρ≤q) :
    -(1/10:ℝ)<hValue ρ q v.val 0 ∧ hValue ρ q v.val 0<1/10 := by
  rw [planar_h]
  obtain ⟨hv,hv'⟩ := height_small v
  by_cases h : 2≤q
  · rw [weight_lower _ h]
    simp [mix]
    exact ⟨by linarith,by linarith⟩
  have hq0 : 0≤q := (rad_bounds ρ).1.trans hq
  have hq2 : q-rad ρ≤2 := by linarith [(rad_bounds ρ).1]
  have ht := timeValue_bounds ρ v
  rw [base_height,time_marked]
  have hp : 0≤(q-rad ρ)*(1-timeValue ρ v) :=
    mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr ht.2.le)
  have hp' : (q-rad ρ)*(1-timeValue ρ v)≤2 := calc
    _ ≤ 2*(1-timeValue ρ v) := mul_le_mul_of_nonneg_right hq2 (sub_nonneg.mpr ht.2.le)
    _ ≤ 2 := by linarith [ht.1]
  obtain ⟨hw,hw'⟩ := weight_bounds q
  have hb : -(1/20:ℝ)≤mix (BlueSourceBand.height v)
      (BlueSourceBand.height v+(q-rad ρ)*(1-timeValue ρ v)/120) (weight q) :=
    mix_ge hv (by linarith) hw hw'
  have hb' : mix (BlueSourceBand.height v)
      (BlueSourceBand.height v+(q-rad ρ)*(1-timeValue ρ v)/120) (weight q)≤1/15 :=
    mix_le (by linarith) (by linarith) hw hw'
  exact ⟨by linarith,by linarith⟩

theorem ax_inner (p : R3) : gridA.innerR (ax p) ↔ gridA.innerR p := by
  apply preserve_of_fixed_outside
  rintro ⟨x,y,z⟩ h
  change ¬ ((20:ℝ)<x ∧ x<40 ∧ 80<y ∧ y<210) at h
  by_cases hx : x≤20 ∨ 40≤x
  · unfold ax
    apply xStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num)
    exact hx.elim Or.inl (fun h => Or.inr (Or.inl h))
  · push_neg at hx
    by_cases hy : y≤80
    · unfold ax
      apply xStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num)
      exact Or.inr (Or.inr (Or.inl (by linarith)))
    · have hyy : 210≤y := by
        by_contra hn
        exact h ⟨hx.1,hx.2,lt_of_not_ge hy,lt_of_not_ge hn⟩
      unfold ax
      apply xStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num)
      exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))

theorem flat_inner (ρ : ℝ) (p : BlueActualDetour.Rect) : gridA.innerR (flat ρ p) := by
  change gridA.innerR (ax (planar ρ p))
  rw [ax_inner]
  obtain ⟨hx,hx'⟩ := x_inside ρ (qAt ρ p.1) p.2
  obtain ⟨hq,hq'⟩ := q_bounds ρ p.1
  have h0 := (rad_bounds ρ).1.trans hq
  change 20<xValue ρ (qAt ρ p.1) p.2.val 0 ∧
    xValue ρ (qAt ρ p.1) p.2.val 0<40 ∧
    80<200-qAt ρ p.1 ∧ 200-qAt ρ p.1<210
  unfold finishQ at hq'
  exact ⟨hx,hx',by linarith,by linarith⟩

theorem flat_box (ρ : ℝ) (p : BlueActualDetour.Rect) : flat ρ p∈box gridA := by
  have hi := flat_inner ρ p
  have hh := h_inside ρ (qAt ρ p.1) p.2 (q_bounds ρ p.1).1
  rw [← flat_z] at hh
  exact ⟨⟨hi.1.le,hi.2.1.le,hi.2.2.1.le,hi.2.2.2.le⟩,
    by simpa [MarkedDiskCollars.width] using And.intro hh.1.le hh.2.le⟩

theorem blue_avoid (ρ : ℝ) (p : BlueActualDetour.Rect) : (blueSphere (band ρ p)).val.2≠0 := by
  intro h
  have hm : blueChart (band ρ p)∈RedRoundCoordinates.roundCore :=
    (blue_actual_core _).mpr ((blue_sphere_core_iff _).mp h)
  have he : blueChart (band ρ p)=blueRounded (flat ρ p) := by
    change blueRounded (chartA (band ρ p))=_
    rw [flat_value]
  rw [he] at hm
  exact (ne_of_lt ((blueRounded_inner _).mpr (flat_inner ρ p))) hm.1

theorem upper_side (ρ : ℝ) (v : Time) :
    band ρ (zeroTime,v)=BlueParallelBand.band ρ (zeroTime,v) := by
  rw [BlueParallelBand.upper_side]
  apply chartA.injective
  rw [flat_value]
  change ax (forward ρ (qAt ρ zeroTime,v.val,0))=
    ay (ax (flatten gridA (BlueParallelBand.physicalTop ρ v)))
  -- At the actual radii the upper affine formula uses radius ρ, not a capped large radius.
  -- The transverse slope is zero, so the center is independent of the radius cap.
  rw [q_zero]
  have hh : forward ρ (rad ρ,v.val,0)=
      (20+20*time ρ v.val,200-rad ρ,(4-rad ρ/120)*time ρ v.val-2+rad ρ/120+rad ρ*0) := by
    unfold forward xValue hValue xCenter hCenter aa bb cc dd time
    simp only [Prod.fst,Prod.snd,weight_upper _ (rad_bounds ρ).2]
    apply Prod.ext
    · ring
    · apply Prod.ext
      · rfl
      · ring
  rw [hh]
  rw [time_marked]
  have ht : flatten gridA (BlueParallelBand.physicalTop ρ v)=
    (20+20*timeValue ρ v,200-rad ρ,BlueSourceBand.height v) := by
    change (20+20*timeValue ρ v,200-rad ρ,gridA.diffR (BlueParallelBand.physicalTop ρ v))=_
    rw [BlueParallelBand.top_height]
  have hs : (4-rad ρ/120)*timeValue ρ v-2+rad ρ/120+rad ρ*0=BlueSourceBand.height v := by
    have hh := base_height ρ (rad ρ) v
    rw [time_marked] at hh
    simpa using hh
  rw [hs,ht]
  let q : R3 := ax (20+20*timeValue ρ v,200-rad ρ,BlueSourceBand.height v)
  have hy : q.2.1=200-rad ρ := rfl
  change q=ay q
  symm
  change ay (q.1,q.2.1,q.2.2)=(q.1,q.2.1,q.2.2)
  unfold ay
  apply yStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num)
  exact Or.inr (Or.inl (by rw [hy]; linarith [(rad_bounds ρ).2]))

theorem lower_side (ρ : ℝ) (v : Time) :
    band ρ (oneTime,v)=BlueParallelBand.band ρ (oneTime,v) := by
  rw [BlueParallelBand.lower_side]
  change chartA.symm (ax (forward ρ (qAt ρ oneTime,v.val,0)))=
    chartA.symm (BlueSourceBand.flatBand 0 (oneTime,v))
  rw [q_one,forward_lower ρ finishQ v.val 0 finish_pos.le]
  apply congrArg chartA.symm
  have hf : ((30-0,200-finishQ,(v.val-1/2)/10) : R3)=
    (30,2200/23,BlueSourceBand.height v) := by norm_num [finishQ,BlueSourceBand.height]
  rw [hf]
  have ha : ax (30,2200/23,BlueSourceBand.height v)=(30,2200/23,BlueSourceBand.height v) := by
    unfold ax
    apply xStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num)
    exact Or.inr (Or.inr (Or.inl (by norm_num)))
  rw [ha]
  simp [BlueSourceBand.flatBand,oneTime] <;> ring

/-- All source intersections are confined to the marked endpoints.
When the radius is positive, only the lower attaching arc remains. -/
theorem source_sides (ρ : ℝ) (p : BlueActualDetour.Rect) (h : band ρ p∈other panelA 2) :
    p.1=oneTime ∨ (p.1=zeroTime ∧ rad ρ=0) := by
  have hm : flat ρ p∈transportedA := ⟨band ρ p,h,flat_value ρ p⟩
  have hb : flat ρ p∈markedA := by
    rw [← A_exact_region]
    exact ⟨hm,flat_box ρ p⟩
  rcases hb with ⟨s,_,_,h⟩|⟨s,_,_,h⟩
  · have hy := congrArg (fun x : R3 => x.2.1) h
    change (flat ρ p).2.1=200 at hy
    rw [flat_y] at hy
    have hr : rad ρ=0 := by linarith [(q_bounds ρ p.1).1,(rad_bounds ρ).1]
    have hq : qAt ρ p.1=qAt ρ zeroTime := by rw [q_zero,hr]; linarith
    exact Or.inr ⟨q_injective ρ hq,hr⟩
  · have hy := congrArg (fun x : R3 => x.2.1) h
    change (flat ρ p).2.1=2200/23 at hy
    rw [flat_y] at hy
    have hq : qAt ρ p.1=qAt ρ oneTime := by rw [q_one]; unfold finishQ; linarith
    exact Or.inl (q_injective ρ hq)

/-- At the zero-radius limit, any intersection with a retained core
also occurs in the old verified band with the identical parameter. -/
theorem zero_intersection (p : BlueActualDetour.Rect) (i : Fin 3)
    (q : Domain (BlueReferenceSystem.P i).n) (h : band 0 p=polygonMap (BlueReferenceSystem.P i) q) :
    BlueParallelBand.band 0 p=polygonMap (BlueReferenceSystem.P i) q := by
  have hm : band 0 p∈other panelA 2 :=
    ⟨⟨BlueReferenceSystem.idx i,q⟩,BlueReferenceSystem.idx_not_blue i,h.symm⟩
  rcases source_sides 0 p hm with hu|⟨hu,_⟩
  · have hp : p=(oneTime,p.2) := Prod.ext hu rfl
    exact (congrArg (BlueParallelBand.band 0) hp).trans
      ((lower_side 0 p.2).symm.trans ((congrArg (band 0) hp).symm.trans h))
  · have hp : p=(zeroTime,p.2) := Prod.ext hu rfl
    exact (congrArg (BlueParallelBand.band 0) hp).trans
      ((upper_side 0 p.2).symm.trans ((congrArg (band 0) hp).symm.trans h))

#print axioms q_injective
#print axioms band_injective
#print axioms band_joint
#print axioms planar_h
#print axioms h_inside
#print axioms flat_inner
#print axioms flat_box
#print axioms blue_avoid
#print axioms upper_side
#print axioms lower_side
#print axioms source_sides
#print axioms zero_intersection
end KnotGeometry.BlueRadialBand
