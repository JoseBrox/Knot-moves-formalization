import KnotGeometry.BlueUpperChartGerms

/-! Exact equality of the four inverse-coordinate germs with the
independently defined actual source chart. All equalities are on
closed neighborhoods, not merely at the puncture. -/
noncomputable section
namespace KnotGeometry.BlueUpperChartExact
open Set BoxGermExtension FibreGermExtension BlueUpperChartGerms
open PolygonRealization PolygonCycle GraphDisks PanelDisks
open BlueRoundCoordinates CollarStraightening StraightenedRegions SlabMoves
open RedRoundCoordinates (squareRadius squareComplex roundHomeo)
open scoped Topology
set_option maxHeartbeats 2500000

def first (p : Point) : Point := ((roundU ((p.1.2,p.2),p.1.1),p.1.2),p.2)
def second (p : Point) : Point := ((p.1.1,roundV ((p.1.1,p.2),p.1.2)),p.2)
def third (p : Point) : Point := ((p.1.1,warpV ((p.1.1,p.2),p.1.2)),p.2)
def fourth (p : Point) : Point := (p.1,flattenL p)
def germ (p : Point) : Point := fourth (third (second (first p)))

theorem first_continuous : Continuous first := by
  unfold first
  exact ((roundU_continuous.comp (by fun_prop)).prodMk (by fun_prop)).prodMk continuous_snd

theorem second_continuous : Continuous second := by
  unfold second
  exact ((by fun_prop : Continuous (fun p : Point => p.1.1)).prodMk (roundV_continuous.comp (by fun_prop))).prodMk continuous_snd

theorem third_continuous : Continuous third := by
  unfold third
  exact ((by fun_prop : Continuous (fun p : Point => p.1.1)).prodMk (warpV_continuous.comp (by fun_prop))).prodMk continuous_snd

theorem fourth_continuous : Continuous fourth := continuous_fst.prodMk flattenL_continuous

theorem first_axis (h : ℝ) : first ((0,0),h)=((0,0),h) := by simp [first,roundU_axis]
theorem second_axis (h : ℝ) : second ((0,0),h)=((0,0),h) := by simp [second,roundV_axis]
theorem third_axis (h : ℝ) : third ((0,0),h)=((0,0),h) := by simp [third,warpV_axis]
theorem fourth_axis (h : ℝ) : fourth ((0,0),h)=((0,0),h) := Prod.ext rfl (flattenL_axis h)

theorem puncture : blueDiskPoint 0 = (⟨0,q⟩ : ℂ) := by
  change (blueRounded (30,200,0)).1= _
  change RedRoundCoordinates.roundComplex (blueAffineChart (30,200,0)).1= _
  have he : (blueAffineChart (30,200,0)).1=(⟨0,q⟩:ℂ) := by
    apply Complex.ext <;> norm_num [blueAffineChart,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im]
  rw [he]
  have hn : ‖(⟨0,q⟩:ℂ)‖=q := by
    rw [Complex.norm_def,Complex.normSq_apply]
    norm_num [Real.sqrt_sq (show 0≤q by norm_num)]
  rw [RedRoundCoordinates.roundComplex,hn,squareRadius]
  norm_num [abs_of_pos (show 0<q by norm_num)]

/-- The two inverse-rounding coordinates recover the actual square
coordinates including the longitudinal scale. -/
theorem unround_exact (u v l : ℝ) (hu : |u|≤1) (hv : |v|≤1)
    (hu' : |roundU ((v,l),u)|≤1) :
    blueRounded.symm (circular u v l) =
      (30-5*roundV ((roundU ((v,l),u),l),v),200+roundU ((v,l),u),l/5) := by
  let w : ℂ := ⟨-v/65,q+u/65⟩
  let U := roundU ((v,l),u)
  let V := roundV ((U,l),v)
  have hY : 0<q+u/65 := by linarith [(abs_le.mp hu).1]
  have hdom : |w.re|≤w.im := by
    change |-v/65|≤q+u/65
    rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<65)]
    linarith [hv,(abs_le.mp hu).1]
  have hr : ‖w‖=Real.sqrt ((v/65)^2+(q+u/65)^2) := by
    rw [Complex.norm_def,Complex.normSq_apply]
    congr 1
    change (-v/65)*(-v/65)+(q+u/65)*(q+u/65)=_
    ring
  have hU : q+U/65=‖w‖ := by unfold U roundU; rw [hr]; ring
  have hUclip : clip 1 U=U := clip_eq 1 U (abs_le.mp hu')
  have hsq : ‖w‖^2-(v/65)^2=(q+u/65)^2 := by
    rw [hr,Real.sq_sqrt (by positivity)]
    ring
  have hden : Real.sqrt (max (1/4) ((q+clip 1 U/65)^2-(v/65)^2))=q+u/65 := by
    rw [max_eq_right (roundV_denom U v hv).le,hUclip,hU,hsq,Real.sqrt_sq hY.le]
  have hV : V=(2/65)*v*‖w‖/(q+u/65) := by
    unfold V roundV
    rw [hden,hUclip,hU]
  have hs : squareComplex w=(⟨-V/2,q+U/65⟩:ℂ) := by
    unfold squareComplex squareRadius
    rw [max_eq_right (hdom.trans (le_abs_self _))]
    change (‖w‖/|q+u/65|) • w= _
    rw [abs_of_pos hY]
    apply Complex.ext
    · rw [Complex.smul_re]
      change ‖w‖/(q+u/65)*(-v/65)= -V/2
      rw [hV]
      ring
    · rw [Complex.smul_im]
      change ‖w‖/(q+u/65)*(q+u/65)=q+U/65
      rw [hU,div_mul_cancel₀ _ hY.ne']
  change blueAffineChart.symm (squareComplex w,2*l) = (30-5*V,200+U,l/5)
  rw [hs]
  apply Prod.ext
  · change 30+10*(-V/2)=30-5*V
    ring
  · apply Prod.ext
    · change 145+65*(q+U/65)=200+U
      ring
    · change 2*l/10=l/5
      ring

theorem unwarp_exact (u v h : ℝ) (hu : |u|≤1) (hh : |h|≤1/2) :
    straightA.symm (30-5*v,200+u,h/5)=(30+unwarpX u h v,200+u,h/5) := by
  have hc : shift h=h := clip_eq (1/2) h (abs_le.mp hh)
  have hcenter := center_bounds (1/2) (1/4) 200 10
    (by rw [abs_of_nonneg (by norm_num : 0≤(1/4:ℝ))]; norm_num)
    (by rw [abs_of_nonneg (by norm_num : 0≤(1/4:ℝ))]; norm_num) (200+u,h/5)
  have hax : ax (30+unwarpX u h v,200+u,h/5)=(30-5*v,200+u,h/5) := by
    unfold ax
    rw [xStraight_value]
    apply Prod.ext
    · change 20+(40-20)*warp (CollarStraightening.center (1/2) (1/4) 200 10 (200+u,h/5)) (1/2) ((30+unwarpX u h v-20)/(40-20))=30-5*v
      rw [show (40:ℝ)-20=20 by norm_num]
      unfold unwarpX
      rw [hc,show (30+(20*warp (1/2) (CollarStraightening.center (1/2) (1/4) 200 10 (200+u,h/5)) ((10-5*v)/20)-10)-20)/20 =
        warp (1/2) (CollarStraightening.center (1/2) (1/4) 200 10 (200+u,h/5)) ((10-5*v)/20) by ring]
      rw [warp_inverse (show (0:ℝ)<1/2 by norm_num) (show (1/2:ℝ)<1 by norm_num) hcenter.1 hcenter.2]
      ring
    · rfl
  have hay : ay (30-5*v,200+u,h/5)=(30-5*v,200+u,h/5) := by
    unfold ay
    exact yStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num) (Or.inr (Or.inl (by linarith [(abs_le.mp hu).1])))
  apply straightA.injective
  rw [Homeomorph.apply_symm_apply]
  change _=ay (ax (30+unwarpX u h v,200+u,h/5))
  rw [hax,hay]

theorem unwarp_flatten_exact (u v h : ℝ) (hu : |u|≤1) (hh : |h|≤1/2)
    (hl : |unwarpX u h v|≤1) :
    chartA.symm (30-5*v,200+u,h/5)=
      physical u (warpV ((u,h),v)) (flattenL ((u,warpV ((u,h),v)),h)) := by
  have hc : shift h=h := clip_eq (1/2) h (abs_le.mp hh)
  have he : flattenL ((u,warpV ((u,h),v)),h)=unwarpX u h v := by
    unfold flattenL warpV
    simp only [Prod.fst,Prod.snd]
    rw [hc]
    field_simp [(coeff_pos u).ne'] <;> ring
  rw [he]
  change (flatten gridA).symm (straightA.symm (30-5*v,200+u,h/5))= _
  rw [unwarp_exact u v h hu hh]
  change (30+unwarpX u h v,200+u,h/5+heightR gridA.terms (30+unwarpX u h v,200+u))= _
  rw [graph_upper _ _ hl hu]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · unfold physical warpV
      simp only [Prod.fst,Prod.snd]
      rw [hc]
      ring

theorem exact_germ (u v l : ℝ) (hu : |u|≤1) (hv : |v|≤1) (hl : |l|≤1/2)
    (hu' : |roundU ((v,l),u)|≤1)
    (hx : |unwarpX (roundU ((v,l),u)) l (roundV ((roundU ((v,l),u),l),v))|≤1) :
    blueChart.symm (circular u v l) = physical (germ ((u,v),l)).1.1 (germ ((u,v),l)).1.2 (germ ((u,v),l)).2 := by
  change chartA.symm (blueRounded.symm (circular u v l))= _
  rw [unround_exact u v l hu hv hu',unwarp_flatten_exact _ _ _ hu' hl hx]
  rfl

#print axioms first_continuous
#print axioms second_continuous
#print axioms third_continuous
#print axioms fourth_continuous
#print axioms puncture
#print axioms unround_exact
#print axioms unwarp_exact
#print axioms unwarp_flatten_exact
#print axioms exact_germ
end KnotGeometry.BlueUpperChartExact
