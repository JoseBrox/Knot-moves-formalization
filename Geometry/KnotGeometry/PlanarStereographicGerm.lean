import KnotGeometry.PlanarGermExtension
import KnotGeometry.BluePolarTube

/-! Stereographic meridian-section coordinates factor through two
strictly increasing planar germs, with exact agreement on a radial
restriction of the actual spherical product tube. -/
noncomputable section
namespace KnotGeometry.PlanarStereographicGerm
open Set FramedTubes FramingCoordinates StereographicExterior CoreTubeFilling
open PlanarGermExtension BluePolarTube
set_option maxHeartbeats 1500000

/-- Use a positive denominator everywhere; the clamp is inactive
near the origin. -/
def denominator (x : ℝ) : ℝ := max (1/2) (1-x)
def hcoord (p : ℝ × ℝ) : ℝ := p.2/denominator p.1

def rcoord (p : ℝ × ℝ) : ℝ := Real.sqrt ((1+p.2)/denominator p.2-p.1^2)-1

def first (z : ℂ) : ℂ := ⟨z.re,hcoord (z.re,z.im)⟩
def second (z : ℂ) : ℂ := ⟨rcoord (z.im,z.re),z.im⟩
def stereographic (z : ℂ) : ℂ := second (first z)

theorem denominator_pos (x : ℝ) : 0<denominator x := (by norm_num : (0:ℝ)<1/2).trans_le (le_max_left _ _)

theorem denominator_eq (x : ℝ) (hx : x≤1/2) : denominator x=1-x := max_eq_right (by linarith)

theorem hcoord_continuous : Continuous hcoord := by
  unfold hcoord
  exact continuous_snd.div (by unfold denominator; fun_prop) (fun p => (denominator_pos p.1).ne')

theorem rcoord_continuous : Continuous rcoord := by
  unfold rcoord
  exact ((((by fun_prop : Continuous (fun p : ℝ × ℝ => 1+p.2)).div
    (by unfold denominator; fun_prop) (fun p => (denominator_pos p.2).ne')).sub (by fun_prop)).sqrt).sub continuous_const

theorem first_continuous : Continuous first :=
  Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk (hcoord_continuous.comp (Complex.continuous_re.prodMk Complex.continuous_im)))

theorem second_continuous : Continuous second :=
  Complex.equivRealProdCLM.symm.continuous.comp ((rcoord_continuous.comp (Complex.continuous_im.prodMk Complex.continuous_re)).prodMk Complex.continuous_im)

theorem first_zero : first 0=0 := by apply Complex.ext <;> norm_num [first,hcoord,denominator]
theorem second_zero : second 0=0 := by apply Complex.ext <;> norm_num [second,rcoord,denominator]

theorem first_realized : Realized first := by
  apply fibre_im hcoord hcoord_continuous (by norm_num [hcoord,denominator]) 1 (by norm_num)
  intro x hx a ha b hb hab
  exact (div_lt_div_iff_of_pos_right (denominator_pos x)).mpr hab

theorem rcoord_strict (h : ℝ) (hh : |h|≤1/4) : StrictMonoOn (fun x => rcoord (h,x)) (Icc (-(1/4:ℝ)) (1/4)) := by
  intro x hx y hy hxy
  have hxd : 0<1-x := by linarith [hx.2]
  have hyd : 0<1-y := by linarith [hy.2]
  have hxy' : (1+x)/(1-x)<(1+y)/(1-y) := by
    apply (div_lt_div_iff₀ hxd hyd).mpr
    nlinarith
  have hratio : (1/2:ℝ)≤(1+x)/(1-x) := by
    apply (le_div_iff₀ hxd).mpr
    linarith [hx.1]
  have hsq : h^2≤1/16 := by
    obtain ⟨hl,hu⟩ := abs_le.mp hh
    nlinarith [mul_nonneg (show 0≤h+1/4 by linarith) (show 0≤1/4-h by linarith)]
  unfold rcoord
  simp only [Prod.fst,Prod.snd]
  rw [denominator_eq x (hx.2.trans (by norm_num)),denominator_eq y (hy.2.trans (by norm_num))]
  exact sub_lt_sub_right (Real.sqrt_lt_sqrt (by linarith : 0≤(1+x)/(1-x)-h^2) (sub_lt_sub_right hxy' _)) _

theorem second_realized : Realized second :=
  fibre_re rcoord rcoord_continuous (by norm_num [rcoord,denominator]) (1/4) (by norm_num) rcoord_strict

theorem stereographic_realized : Realized stereographic :=
  realized_comp first_realized second_realized first_continuous.continuousAt first_zero

theorem stereographic_continuous : Continuous stereographic := second_continuous.comp first_continuous

theorem stereographic_zero : stereographic 0=0 := by rw [stereographic,first_zero,second_zero]

/-- On the exact input complex normal disk, the two real germs are
the stereographic radius minus one and the height. -/
theorem exact_stereographic (k : ℝ) (hk : 0<k) (hk' : k<1) (z : Disk)
    (hx : k*z.val.re≤1/2) :
    stereographic (k • z.val)= (⟨BluePolarTube.rad k z-1,BluePolarTube.ht k z⟩ : ℂ) := by
  let x := k*z.val.re
  let y := k*z.val.im
  have hd : 0<1-x := denom_pos k hk.le hk' z
  have hrad : normalRadius k z.val=Real.sqrt (1-x^2-y^2) := by
    unfold normalRadius
    rw [Complex.norm_def,Real.sq_sqrt (Complex.normSq_nonneg _),Complex.normSq_apply,Complex.smul_re,Complex.smul_im]
    congr 1
    change 1-(x*x+y*y)=1-x^2-y^2
    ring
  have hradpos := rad_pos k hk hk' z
  have hs : (BluePolarTube.rad k z)^2=(1+x)/(1-x)-(y/(1-x))^2 := by
    unfold BluePolarTube.rad
    rw [hrad]
    change (Real.sqrt (1-x^2-y^2)/(1-x))^2=_
    have hnon : 0≤1-x^2-y^2 := by
      have h := mul_le_of_le_one_right hk.le (diskNorm z)
      have hn : ‖k • z.val‖≤1 := by rw [norm_smul,Real.norm_of_nonneg hk.le]; exact h.trans hk'.le
      have hsq : ‖k • z.val‖^2≤1 := by nlinarith [norm_nonneg (k • z.val)]
      rw [Complex.norm_def,Real.sq_sqrt (Complex.normSq_nonneg _),Complex.normSq_apply,Complex.smul_re,Complex.smul_im] at hsq
      change x*x+y*y≤1 at hsq
      nlinarith
    rw [div_pow,Real.sq_sqrt hnon]
    field_simp [hd.ne'] <;> ring
  have he : Real.sqrt ((1+x)/(1-x)-(y/(1-x))^2)=BluePolarTube.rad k z := by rw [← hs,Real.sqrt_sq hradpos.le]
  apply Complex.ext
  · change Real.sqrt ((1+(k • z.val).re)/denominator (k • z.val).re-
      ((k • z.val).im/denominator (k • z.val).re)^2)-1=BluePolarTube.rad k z-1
    rw [Complex.smul_re,Complex.smul_im,smul_eq_mul,smul_eq_mul,denominator_eq _ hx]
    exact congrArg (fun r : ℝ => r-1) he
  · change (k • z.val).im/denominator (k • z.val).re=BluePolarTube.ht k z
    rw [Complex.smul_re,Complex.smul_im,smul_eq_mul,smul_eq_mul,denominator_eq _ hx]
    rfl

#print axioms first_realized
#print axioms rcoord_strict
#print axioms stereographic_realized
#print axioms exact_stereographic
end KnotGeometry.PlanarStereographicGerm
