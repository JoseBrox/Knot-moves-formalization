import KnotGeometry.BluePolarCompression
import KnotGeometry.BoxGermExtension

/-! Factor the inverse of the actual blue source chart at the upper
puncture into increasing fibre germs. Coordinates are physical normal
(u,v) and longitudinal offset l: (30+l,200+u,l/10+v).
The other end of the chart has circular transverse coordinates
(-v/65,11/13+u/65) and height 2*l. -/
noncomputable section
namespace KnotGeometry.BlueUpperChartGerms
open Set BoxGermExtension FibreGermExtension
open PolygonRealization PolygonCycle GraphDisks PanelDisks
open BlueRoundCoordinates CollarStraightening StraightenedRegions SlabMoves
open RedRoundCoordinates (squareRadius squareComplex roundHomeo)
open scoped Topology
set_option maxHeartbeats 2000000

abbrev q : ℝ := 11/13

def physical (u v l : ℝ) : R3 := (30+l,200+u,l/10+v)
def circular (u v l : ℝ) : StereographicExterior.Space := (⟨-v/65,q+u/65⟩,2*l)

def coeff (u : ℝ) : ℝ := 1/5-max 0 (clip 1 u)/100+min 0 (clip 1 u)/2400
def intercept (u : ℝ) : ℝ := min 0 (clip 1 u)/240

theorem coeff_pos (u : ℝ) : 0<coeff u := by
  obtain ⟨hl,hu⟩ := clip_bounds 1 (by norm_num) u
  have h₁ : max 0 (clip 1 u)≤1 := max_le (by norm_num) hu
  have h₂ : -1≤min 0 (clip 1 u) := le_min (by norm_num) hl
  unfold coeff
  linarith

theorem graph_upper_positive (l u : ℝ) (hl : |l|≤1) (hu : 0≤u) (hu' : u≤1) :
    heightR gridA.terms (30+l,200+u)= -l/10+u*l/100 := by
  have hL := abs_le.mp hl
  have hx : Ramp.evalR (.interval 20 40) (30+l)=(10+l)/20 := by
    change max 0 (min 1 ((30+l-20)/(40-20)))=_
    rw [show (30+l-20)/(40-20)=(10+l)/20 by ring,min_eq_right (by linarith [hL.2]),max_eq_right (by linarith [hL.1])]
  have h₀ : Ramp.evalR (.interval 80 90) (200+u)=1 := by
    change max 0 (min 1 ((200+u-80)/(90-80)))=1
    rw [min_eq_left (by linarith),max_eq_right (by norm_num)]
  have h₁ : Ramp.evalR (.interval 90 100) (200+u)=1 := by
    change max 0 (min 1 ((200+u-90)/(100-90)))=1
    rw [min_eq_left (by linarith),max_eq_right (by norm_num)]
  have h₂ : Ramp.evalR (.interval 100 200) (200+u)=1 := by
    change max 0 (min 1 ((200+u-100)/(200-100)))=1
    rw [min_eq_left (by linarith),max_eq_right (by norm_num)]
  have h₃ : Ramp.evalR (.interval 200 210) (200+u)=u/10 := by
    change max 0 (min 1 ((200+u-200)/(210-200)))=_
    rw [show (200+u-200)/(210-200)=u/10 by ring,min_eq_right (by linarith),max_eq_right (by linarith)]
  simp only [heightR,gridA,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Term.evalR,
    Prod.fst,Prod.snd,hx,h₀,h₁,h₂,h₃]
  norm_num [Ramp.evalR] <;> ring

theorem graph_upper (l u : ℝ) (hl : |l|≤1) (hu : |u|≤1) :
    heightR gridA.terms (30+l,200+u)=(1/10-coeff u)*l+intercept u := by
  have hc := clip_eq 1 u (abs_le.mp hu)
  unfold coeff intercept
  rw [hc]
  by_cases h : 0≤u
  · rw [graph_upper_positive l u hl h (abs_le.mp hu).2,max_eq_right h,min_eq_left h]
    ring
  · have h' : u≤0 := le_of_not_ge h
    have hl' := abs_le.mp hl
    have hu' := abs_le.mp hu
    have hg := BlueParallelBand.graph_value ((10+l)/20) (-u) (by constructor <;> linarith) (by constructor <;> linarith)
    rw [show 20+20*((10+l)/20)=30+l by ring,show 200- -u=200+u by ring] at hg
    rw [hg,max_eq_left h',min_eq_right h']
    ring

/-- First inverse rounding coordinate: the old square height. -/
def roundU (p : Point) : ℝ := 65*(Real.sqrt ((p.1.1/65)^2+(q+p.2/65)^2)-q)

/-- Second inverse rounding coordinate: the old square horizontal
coordinate. The harmless clamping makes a globally continuous germ. -/
def roundV (p : Point) : ℝ :=
  (2/65)*p.2*(q+clip 1 p.1.1/65)/Real.sqrt (max (1/4) ((q+clip 1 p.1.1/65)^2-(p.2/65)^2))

def shift (h : ℝ) : ℝ := clip (1/2) h

def unwarpX (u h v : ℝ) : ℝ :=
  20*warp (1/2) (center (1/2) (1/4) 200 10 (200+u,shift h/5)) ((10-5*v)/20)-10

def warpV (p : Point) : ℝ := shift p.1.2/5-coeff p.1.1*unwarpX p.1.1 p.1.2 p.2+intercept p.1.1

def flattenL (p : Point) : ℝ := (p.2/5-p.1.2+intercept p.1.1)/coeff p.1.1

theorem roundU_continuous : Continuous roundU := by unfold roundU; fun_prop

theorem roundV_continuous : Continuous roundV := by
  unfold roundV clip
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  exact ne_of_gt (Real.sqrt_pos.2 ((by norm_num : (0:ℝ)<1/4).trans_le (le_max_left _ _)))

theorem warpV_continuous : Continuous warpV := by
  unfold warpV unwarpX shift coeff intercept clip warp tent CollarStraightening.center hat
  -- The only nonconstant denominators are the two interior warp centers;
  -- here the source center is the constant 1/2.
  fun_prop

theorem flattenL_continuous : Continuous flattenL := by
  unfold flattenL
  exact (by unfold intercept clip; fun_prop : Continuous (fun p : Point => p.2/5-p.1.2+intercept p.1.1)).div
    (by unfold coeff clip; fun_prop) (fun p => (coeff_pos p.1.1).ne')

theorem warp_strict (a b : ℝ) (ha : 0<a) (ha' : a<1) (hb : 0<b) (hb' : b<1) : StrictMono (warp a b) := by
  have hc : Continuous (warp a b) := by unfold warp tent; fun_prop
  have hi : Function.Injective (warp a b) := Function.LeftInverse.injective (warp_inverse ha ha' hb hb')
  apply hc.strictMonoOn_of_inj_rigidity hi (show (-2:ℝ)< -1 by norm_num)
  intro x hx y hy hxy
  rw [warp_below ha (hy.2.trans (by norm_num)),warp_below ha (hx.2.trans (by norm_num))] at *
  exact hxy

theorem roundU_strict (p : ℝ × ℝ) : StrictMonoOn (fun x => roundU (p,x)) (Icc (-1) 1) := by
  intro x hx y hy hxy
  have hx0 : 0<q+x/65 := by linarith [hx.1]
  have hxy' : q+x/65<q+y/65 := by linarith
  have hsq : (q+x/65)^2<(q+y/65)^2 := by nlinarith [mul_pos (sub_pos.mpr hxy') (show 0<(q+x/65)+(q+y/65) by linarith)]
  have h := Real.sqrt_lt_sqrt (by positivity : 0≤(p.1/65)^2+(q+x/65)^2) (add_lt_add_left hsq ((p.1/65)^2))
  unfold roundU
  linarith

/-- On the needed small box the denominator is strictly positive and
the clamp in the inverse rounding is inactive. -/
theorem radius_lower (u : ℝ) : 4/5<q+clip 1 u/65 := by
  have h := (clip_bounds 1 (by norm_num) u).1
  linarith

theorem roundV_denom (u v : ℝ) (hv : |v|≤1) : (1/4:ℝ)<(q+clip 1 u/65)^2-(v/65)^2 := by
  have h := radius_lower u
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  have hsq : v^2≤1 := by nlinarith [mul_nonneg (show 0≤v+1 by linarith) (show 0≤1-v by linarith)]
  nlinarith

theorem roundV_strict (p : ℝ × ℝ) : StrictMonoOn (fun x => roundV (p,x)) (Icc (-1) 1) := by
  let r := q+clip 1 p.1/65
  have hr : 0<r := (by norm_num : (0:ℝ)<4/5).trans (radius_lower p.1)
  let d := fun v : ℝ => Real.sqrt (max (1/4) (r^2-(v/65)^2))
  have hd (v : ℝ) : 0<d v := Real.sqrt_pos.2 ((by norm_num : (0:ℝ)<1/4).trans_le (le_max_left _ _))
  have hconst : 0<(2/65)*r := by positivity
  have hp (x y : ℝ) (hx : 0≤x) (hxy : x<y) : x/d x<y/d y := by
    have hsq : (x/65)^2≤(y/65)^2 := by nlinarith [mul_nonneg (show 0≤y-x by linarith) (show 0≤x+y by linarith)]
    have he : d y≤d x := Real.sqrt_le_sqrt (max_le_max_left _ (sub_le_sub_left hsq _))
    apply (div_lt_div_iff₀ (hd x) (hd y)).2
    exact (mul_le_mul_of_nonneg_left he hx).trans_lt (mul_lt_mul_of_pos_right hxy (hd x))
  have hodd (x : ℝ) : d (-x)=d x := by unfold d; rw [show (-x/65)^2=(x/65)^2 by ring]
  intro x hx y hy hxy
  have h : x/d x<y/d y := by
    by_cases h₁ : 0≤x
    · exact hp x y h₁ hxy
    · by_cases h₂ : y≤0
      · have hh := hp (-y) (-x) (by linarith) (by linarith)
        rw [hodd,hodd,neg_div,neg_div] at hh
        linarith
      · exact lt_of_lt_of_le (div_neg_of_neg_of_pos (lt_of_not_ge h₁) (hd x)) (div_nonneg (le_of_not_ge h₂) (hd y).le)
  have hh := mul_lt_mul_of_pos_left h hconst
  change (2/65)*x*r/d x<(2/65)*y*r/d y
  convert hh using 1 <;> ring

theorem warpV_strict (p : ℝ × ℝ) : StrictMono (fun x => warpV (p,x)) := by
  have hc := center_bounds (1/2) (1/4) 200 10 (by rw [abs_of_nonneg (by norm_num : 0≤(1/4:ℝ))]; norm_num) (by rw [abs_of_nonneg (by norm_num : 0≤(1/4:ℝ))]; norm_num) (200+p.1,shift p.2/5)
  intro x y hxy
  have hw := warp_strict (1/2) (center (1/2) (1/4) 200 10 (200+p.1,shift p.2/5)) (by norm_num) (by norm_num) hc.1 hc.2
    (show (10-5*y)/20<(10-5*x)/20 by linarith)
  have hh : unwarpX p.1 p.2 y<unwarpX p.1 p.2 x := by unfold unwarpX; linarith
  have hm := mul_lt_mul_of_pos_left hh (coeff_pos p.1)
  unfold warpV
  linarith

theorem flattenL_strict (p : ℝ × ℝ) : StrictMono (fun x => flattenL (p,x)) := by
  intro x y hxy
  unfold flattenL
  exact (div_lt_div_iff_of_pos_right (coeff_pos p.1)).2 (by linarith)

theorem roundU_axis (h : ℝ) : roundU ((0,h),0)=0 := by
  unfold roundU
  norm_num [Real.sqrt_sq (show 0≤q by norm_num)]

theorem roundV_axis (h : ℝ) : roundV ((0,h),0)=0 := by simp [roundV]

theorem warpV_axis (h : ℝ) : warpV ((0,h),0)=0 := by
  have hc := clip_bounds (1/2) (by norm_num) h
  have hl : -(1/10:ℝ)≤shift h/5 := by unfold shift; linarith [hc.1]
  have hu : shift h/5≤1/10 := by unfold shift; linarith [hc.2]
  have ha := center_at (1/2) (1/4) 200 10 (shift h/5) hl hu
  unfold warpV unwarpX
  rw [show (200:ℝ)+0=200 by ring,ha,show ((10:ℝ)-5*0)/20=1/2 by norm_num,
    warp_at (show (0:ℝ)<1/2 by norm_num) (show (1/2:ℝ)<1 by norm_num)]
  norm_num [coeff,intercept,clip] <;> ring

theorem flattenL_axis (h : ℝ) : flattenL ((0,0),h)=h := by
  unfold flattenL
  norm_num [coeff,intercept,clip] <;> ring

#print axioms graph_upper
#print axioms roundU_continuous
#print axioms roundV_continuous
#print axioms warpV_continuous
#print axioms flattenL_continuous
#print axioms roundU_strict
#print axioms roundV_strict
#print axioms warpV_strict
#print axioms flattenL_strict
#print axioms roundU_axis
#print axioms roundV_axis
#print axioms warpV_axis
#print axioms flattenL_axis
end KnotGeometry.BlueUpperChartGerms
