import KnotGeometry.PlanarStereographicGerm

/-! Convert a centered positive polar coordinate germ to Cartesian
coordinates, then rotate and translate it inside the unit disk by
explicit boundary-relative motions. -/
noncomputable section
namespace KnotGeometry.PlanarAngleGerm
open Set FramedTubes FramingCoordinates DiskPointTransport
open PlanarGermExtension PlateauPointTransport
set_option maxHeartbeats 1500000

/-- Realizability depends only on the germ at zero. -/
theorem realized_congr {f g : ℂ → ℂ} (hf : Realized f) (δ : ℝ) (hδ : 0<δ)
    (he : ∀ z,‖z‖<δ → f z=g z) : Realized g := by
  obtain ⟨H,hH,d,hd,hh⟩ := hf
  exact ⟨H,hH,min d δ,lt_min hd hδ,fun z hz => (hh z (hz.trans_le (min_le_left _ _))).trans (he z (hz.trans_le (min_le_right _ _)))⟩

variable (r κ : ℝ) (hr : 0<r) (hκ : 0<κ)

def imagCoord (p : ℝ × ℝ) : ℝ := (r+p.1)*Real.sin (κ*p.2)
def realCoord (p : ℝ × ℝ) : ℝ := Real.sqrt ((r+p.2)^2-p.1^2)-r

def first (z : ℂ) : ℂ := ⟨z.re,imagCoord r κ (z.re,z.im)⟩
def second (z : ℂ) : ℂ := ⟨realCoord r (z.im,z.re),z.im⟩

def polar (z : ℂ) : ℂ := (r+z.re:ℝ) • (Circle.exp (κ*z.im)).val-(r:ℂ)

theorem first_continuous : Continuous (first r κ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk (by fun_prop))

theorem first_zero : first r κ 0=0 := by apply Complex.ext <;> simp [first,imagCoord]

include hr hκ in
theorem first_realized : Realized (first r κ) := by
  let η := min (r/2) (Real.pi/(4*κ))
  have hη : 0<η := lt_min (by positivity) (div_pos Real.pi_pos (by positivity))
  refine fibre_im (imagCoord r κ) (by unfold imagCoord; fun_prop) (by simp [imagCoord]) η hη ?_
  intro x hx a ha b hb hab
  have hηr : η≤r/2 := min_le_left _ _
  have hηπ : η≤Real.pi/(4*κ) := min_le_right _ _
  have hηπ' : 4*κ*η≤Real.pi := by simpa [mul_comm (4*κ) η] using (le_div_iff₀ (by positivity : 0<4*κ)).mp hηπ
  have hpos : 0<r+x := by linarith [(abs_le.mp hx).1]
  have h₁ : -(Real.pi/2)≤κ*a := by
    have h := mul_le_mul_of_nonneg_left ha.1 hκ.le
    nlinarith [Real.pi_pos]
  have h₂ : κ*b≤Real.pi/2 := by
    have h := mul_le_mul_of_nonneg_left hb.2 hκ.le
    nlinarith [Real.pi_pos]
  exact mul_lt_mul_of_pos_left (Real.sin_lt_sin_of_lt_of_le_pi_div_two h₁ h₂ (mul_lt_mul_of_pos_left hab hκ)) hpos

include hr in
theorem second_realized : Realized (second r) := by
  refine fibre_re (realCoord r) (by unfold realCoord; fun_prop) (by simp [realCoord,Real.sqrt_sq hr.le]) (r/4) (by positivity) ?_
  intro y hy x hx x' hx' hxx'
  have hpos : 0<r+x := by linarith [hx.1]
  have hpos' : 0<r+x' := by linarith [hx'.1]
  have hy' := abs_le.mp hy
  have hsq : y^2≤(r/4)^2 := by nlinarith [mul_nonneg (show 0≤y+r/4 by linarith [hy'.1]) (show 0≤r/4-y by linarith [hy'.2])]
  have hbase : 0≤(r+x)^2-y^2 := by
    nlinarith [mul_nonneg (show 0≤r+x-r/4 by linarith [hx.1]) (show 0≤r+x+r/4 by linarith)]
  have hstrict : (r+x)^2-y^2<(r+x')^2-y^2 := by
    nlinarith [mul_pos (sub_pos.mpr hxx') (show 0<2*r+x+x' by linarith)]
  exact sub_lt_sub_right (Real.sqrt_lt_sqrt hbase hstrict) _

theorem exp_re (θ : ℝ) : (Circle.exp θ).val.re=Real.cos θ := by
  rw [Circle.coe_exp,Complex.exp_re]
  simp [Complex.mul_re,Complex.mul_im]

theorem exp_im (θ : ℝ) : (Circle.exp θ).val.im=Real.sin θ := by
  rw [Circle.coe_exp,Complex.exp_im]
  simp [Complex.mul_re,Complex.mul_im]

/-- This is an exact factorization on a positive polar neighborhood,
with the positive square-root branch proved, not assumed. -/
theorem exact_polar (z : ℂ) (hx : 0<r+z.re) (hθ : -(Real.pi/2)<κ*z.im ∧ κ*z.im<Real.pi/2) :
    second r (first r κ z)=polar r κ z := by
  have hc : 0<Real.cos (κ*z.im) := Real.cos_pos_of_mem_Ioo hθ
  have he : (r+z.re)^2-((r+z.re)*Real.sin (κ*z.im))^2=((r+z.re)*Real.cos (κ*z.im))^2 := by
    have h := congrArg (fun x : ℝ => (r+z.re)^2*x) (Real.sin_sq_add_cos_sq (κ*z.im))
    change (r+z.re)^2*(Real.sin (κ*z.im)^2+Real.cos (κ*z.im)^2)=(r+z.re)^2*1 at h
    calc
      _ = (r+z.re)^2*1-(r+z.re)^2*(Real.sin (κ*z.im)^2) := by ring
      _ = (r+z.re)^2*(Real.sin (κ*z.im)^2+Real.cos (κ*z.im)^2)-(r+z.re)^2*(Real.sin (κ*z.im)^2) := by rw [h]
      _ = _ := by ring
  apply Complex.ext
  · simp only [second,first,polar,realCoord,imagCoord,Complex.sub_re,Complex.smul_re,smul_eq_mul,Complex.ofReal_re]
    change Real.sqrt ((r+z.re)^2-((r+z.re)*Real.sin (κ*z.im))^2)-r=(r+z.re)*(Circle.exp (κ*z.im)).val.re-r
    rw [he,Real.sqrt_sq (mul_nonneg hx.le hc.le),exp_re]
  · simp only [second,first,polar,realCoord,imagCoord,Complex.sub_im,Complex.smul_im,smul_eq_mul,Complex.ofReal_im]
    change (r+z.re)*Real.sin (κ*z.im)=(r+z.re)*(Circle.exp (κ*z.im)).val.im-0
    rw [exp_im,sub_zero]

include hr hκ in
theorem polar_realized : Realized (polar r κ) := by
  let δ := min (r/2) (Real.pi/(4*κ))
  have hδ : 0<δ := lt_min (by positivity) (div_pos Real.pi_pos (by positivity))
  apply realized_congr (realized_comp (first_realized r κ hr hκ) (second_realized r hr) (first_continuous r κ).continuousAt (first_zero r κ)) δ hδ
  intro z hz
  have hre := (Complex.abs_re_le_norm z).trans_lt (hz.trans_le (min_le_left _ _))
  have him := (Complex.abs_im_le_norm z).trans_lt (hz.trans_le (min_le_right _ _))
  have hh := (lt_div_iff₀ (by positivity : 0<4*κ)).mp him
  have hθ : |κ*z.im|<Real.pi/2 := by rw [abs_mul,abs_of_pos hκ]; nlinarith [Real.pi_pos]
  exact exact_polar r κ z (by linarith [(abs_lt.mp hre).1]) (abs_lt.mp hθ)

theorem polar_continuous : Continuous (polar r κ) := by
  unfold polar
  exact ((by fun_prop : Continuous (fun z : ℂ => r+z.re)).smul
    (continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop)))).sub continuous_const

theorem polar_zero : polar r κ 0=0 := by
  simp [polar,Circle.exp_zero,Complex.real_smul]

/-- A radius-dependent circle multiplication is globally invertible
since it preserves the radius exactly. -/
def rotation (θ : ℝ) (z : ℂ) : ℂ := (Circle.exp (θ*plateau (1/4) (1/2) z)).val*z

theorem rotation_norm (θ : ℝ) (z : ℂ) : ‖rotation θ z‖=‖z‖ := by rw [rotation,norm_mul,circleNorm,one_mul]

theorem rotation_inverse (θ : ℝ) (z : ℂ) : rotation (-θ) (rotation θ z)=z := by
  have he : plateau (1/4) (1/2) (rotation θ z)=plateau (1/4) (1/2) z := by unfold plateau; rw [rotation_norm]
  unfold rotation at *
  rw [he,neg_mul,Circle.exp_neg,Circle.coe_inv,← mul_assoc,inv_mul_cancel₀ (by rw [← norm_ne_zero_iff,circleNorm]; norm_num),one_mul]

theorem rotation_continuous (θ : ℝ) : Continuous (rotation θ) := by
  unfold rotation
  exact (continuous_subtype_val.comp (Circle.exp.continuous.comp (by unfold plateau; fun_prop))).mul continuous_id

def rotateHomeo (θ : ℝ) : ℂ ≃ₜ ℂ where
  toFun := rotation θ
  invFun := rotation (-θ)
  left_inv := rotation_inverse θ
  right_inv := by intro z; simpa using rotation_inverse (-θ) z
  continuous_toFun := rotation_continuous θ
  continuous_invFun := rotation_continuous (-θ)

theorem rotation_realized (w : Circle) : Realized (fun z => w.val*z) := by
  let θ := Complex.arg w.val
  refine ⟨rotateHomeo θ,?_,1/4,by norm_num,?_⟩
  · intro z hz
    have hn : 1≤‖z‖ := by simpa [unitOpen,Metric.mem_ball,dist_zero_right,not_lt] using hz
    change (Circle.exp (θ*plateau (1/4) (1/2) z)).val*z=z
    rw [plateau_off _ _ (by norm_num) _ ((by norm_num : (1/2:ℝ)≤1).trans hn),mul_zero,Circle.exp_zero]
    simp
  · intro z hz
    change (Circle.exp (θ*plateau (1/4) (1/2) z)).val*z=w.val*z
    rw [plateau_small _ _ _ hz.le,mul_one,Circle.exp_arg w]

theorem translation_realized (d : ℂ) (hd : ‖d‖<1) : Realized (fun z => z+d) := by
  let a := (1-‖d‖)/4
  let b := 1-a
  have ha : 0<a := by dsimp [a]; linarith
  have hab : a<b := by dsimp [a,b]; linarith [norm_nonneg d]
  have hd' : ‖d‖<b-a := by dsimp [a,b]; linarith
  refine ⟨move a b hab d hd',?_,a,ha,fun z hz => move_small a b hab d hd' z hz.le⟩
  intro z hz
  have hn : 1≤‖z‖ := by simpa [unitOpen,Metric.mem_ball,dist_zero_right,not_lt] using hz
  apply move_off
  dsimp [b]
  linarith

#print axioms first_realized
#print axioms second_realized
#print axioms exact_polar
#print axioms polar_realized
#print axioms rotation_inverse
#print axioms rotation_realized
#print axioms translation_realized
end KnotGeometry.PlanarAngleGerm
