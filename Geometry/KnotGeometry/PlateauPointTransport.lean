import KnotGeometry.DiskPointTransport

/-! Recenter a disk with an exact translation on a small central disk
and the identity on an entire outer annulus. This is stronger than
moving one point: it supplies exact polar coordinates for a complete
thin transported meridian tube. -/
noncomputable section
namespace KnotGeometry.PlateauPointTransport
open Set Metric Function DiskPointTransport

def plateau (a b : ℝ) (z : ℂ) : ℝ := max 0 (1-max 0 (‖z‖-a)/(b-a))

theorem plateau_small (a b : ℝ) (z : ℂ) (hz : ‖z‖≤a) : plateau a b z=1 := by
  simp [plateau,max_eq_left (sub_nonpos.mpr hz)]

theorem plateau_off (a b : ℝ) (hab : a<b) (z : ℂ) (hz : b≤‖z‖) : plateau a b z=0 := by
  unfold plateau
  rw [max_eq_right (by linarith : 0≤‖z‖-a)]
  apply max_eq_left
  have h := (le_div_iff₀ (sub_pos.mpr hab)).2 (show 1*(b-a)≤‖z‖-a by linarith)
  linarith

theorem plateau_lipschitz (a b : ℝ) (hab : a<b) (z w : ℂ) :
    |plateau a b z-plateau a b w|≤‖z-w‖/(b-a) := by
  unfold plateau
  apply (max_zero_lipschitz _ _).trans
  rw [show 1-max 0 (‖z‖-a)/(b-a)-(1-max 0 (‖w‖-a)/(b-a))=
      -(max 0 (‖z‖-a)-max 0 (‖w‖-a))/(b-a) by ring,abs_div,abs_neg,abs_of_pos (sub_pos.mpr hab)]
  apply (div_le_div_iff_of_pos_right (sub_pos.mpr hab)).mpr
  apply (max_zero_lipschitz _ _).trans
  rw [sub_sub_sub_cancel_right]
  exact abs_norm_sub_norm_le z w

def translate (a b : ℝ) (d z : ℂ) : ℂ := z+plateau a b z • d

def equation (a b : ℝ) (d y z : ℂ) : ℂ := y-plateau a b z • d

theorem contracts (a b : ℝ) (hab : a<b) (d : ℂ) (hd : ‖d‖<b-a) (y : ℂ) :
    ContractingWith (contractionConstant (b-a) (sub_pos.mpr hab) d) (equation a b d y) := by
  constructor
  · change ‖d‖/(b-a)<1
    exact (div_lt_one (sub_pos.mpr hab)).mpr hd
  · apply LipschitzWith.of_dist_le_mul
    intro z w
    change dist (y-plateau a b z • d) (y-plateau a b w • d)≤(‖d‖/(b-a))*dist z w
    rw [dist_eq_norm,dist_eq_norm]
    have he : (y-plateau a b z • d)-(y-plateau a b w • d)=(plateau a b w-plateau a b z) • d := by
      rw [sub_smul]
      abel
    rw [he,norm_smul,Real.norm_eq_abs,abs_sub_comm]
    calc
      _ ≤ (‖z-w‖/(b-a))*‖d‖ := mul_le_mul_of_nonneg_right (plateau_lipschitz a b hab z w) (norm_nonneg _)
      _ = _ := by ring

def inverse (a b : ℝ) (hab : a<b) (d : ℂ) (hd : ‖d‖<b-a) (y : ℂ) : ℂ :=
  (contracts a b hab d hd y).fixedPoint (equation a b d y)

theorem inverse_continuous (a b : ℝ) (hab : a<b) (d : ℂ) (hd : ‖d‖<b-a) :
    Continuous (inverse a b hab d hd) := by
  let K := contractionConstant (b-a) (sub_pos.mpr hab) d
  have hk : 0<1-(K:ℝ) := sub_pos.mpr ((div_lt_one (sub_pos.mpr hab)).mpr hd)
  let L : NNReal := ⟨1/(1-(K:ℝ)),by positivity⟩
  apply (show LipschitzWith L (inverse a b hab d hd) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have he := (contracts a b hab d hd x).fixedPoint_lipschitz_in_map
    (contracts a b hab d hd y) (C:=dist x y) (fun z => by unfold equation; rw [dist_sub_right])
  change dist (inverse a b hab d hd x) (inverse a b hab d hd y)≤(1/(1-(K:ℝ)))*dist x y
  calc
    _ ≤ dist x y/(1-(K:ℝ)) := he
    _ = _ := by ring

def move (a b : ℝ) (hab : a<b) (d : ℂ) (hd : ‖d‖<b-a) : ℂ ≃ₜ ℂ where
  toFun := translate a b d
  invFun := inverse a b hab d hd
  left_inv := by
    intro z
    change inverse a b hab d hd (translate a b d z)=z
    symm
    apply (contracts a b hab d hd (translate a b d z)).fixedPoint_unique
    change equation a b d (translate a b d z) z=z
    unfold equation translate
    abel
  right_inv := by
    intro y
    have he := (contracts a b hab d hd y).fixedPoint_isFixedPt
    change y-plateau a b (inverse a b hab d hd y) • d=inverse a b hab d hd y at he
    change inverse a b hab d hd y+plateau a b (inverse a b hab d hd y) • d=y
    exact (sub_eq_iff_eq_add.mp he).symm
  continuous_toFun := by unfold translate plateau; fun_prop
  continuous_invFun := inverse_continuous a b hab d hd

theorem move_small (a b : ℝ) (hab : a<b) (d : ℂ) (hd : ‖d‖<b-a) (z : ℂ) (hz : ‖z‖≤a) :
    move a b hab d hd z=z+d := by
  change z+plateau a b z • d=z+d
  rw [plateau_small _ _ _ hz,one_smul]

theorem move_off (a b : ℝ) (hab : a<b) (d : ℂ) (hd : ‖d‖<b-a) (z : ℂ) (hz : b≤‖z‖) :
    move a b hab d hd z=z := by
  change z+plateau a b z • d=z
  rw [plateau_off _ _ hab _ hz,zero_smul,add_zero]

theorem inverse_off (a b : ℝ) (hab : a<b) (d : ℂ) (hd : ‖d‖<b-a) (z : ℂ) (hz : b≤‖z‖) :
    (move a b hab d hd).symm z=z := by
  apply (move a b hab d hd).injective
  rw [Homeomorph.apply_symm_apply,move_off _ _ _ _ _ _ hz]

#print axioms plateau_lipschitz
#print axioms contracts
#print axioms move
#print axioms move_small
#print axioms move_off
#print axioms inverse_off
end KnotGeometry.PlateauPointTransport
