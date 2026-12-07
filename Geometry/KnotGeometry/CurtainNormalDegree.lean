import KnotGeometry.CurtainVertexNormal
import KnotGeometry.GraphPhaseComparison

/-! The exact physical normal map of a mixed puncture has local
degree equal to the sign of that crossing, despite its unequal
piecewise-affine source slopes. -/
noncomputable section
namespace KnotGeometry.CurtainNormalDegree
open Set PolygonCycle PolygonRealization BoundaryDegree GlobalFraming
open FramingCoordinates SolidTorusExtension MixedCurtain CurtainVertexNormal
open AnnularCellShrink SquarePhaseDegree
open scoped ComplexConjugate Topology
set_option maxHeartbeats 200000

variable (P Q : Polygon) (i : Edge P.n) (j : Edge Q.n)
variable (hc : Certified P Q i j)

abbrev Size := RectangleShrink.Size unitCell

def rawNormal (S : Size) (p : Perimeter) : ℂ :=
  normal P Q i j (paramX (centered S p)) (paramY (centered S p))

theorem rawNormal_continuous (S : Size) : Continuous (rawNormal P Q i j S) := by
  have hx : Continuous (fun p : Perimeter => paramX (centered S p)) :=
    ((continuous_fst.comp (smallXY_continuous S)).subtype_mk _)
  have hy : Continuous (fun p : Perimeter => paramY (centered S p)) :=
    ((continuous_snd.comp (smallXY_continuous S)).subtype_mk _)
  change Continuous ((fun p : Interval × Interval => normal P Q i j p.1 p.2) ∘ (fun p : Perimeter => (paramX (centered S p),paramY (centered S p))))
  exact (normal_continuous P Q i j).comp (hx.prodMk hy)

include hc in
theorem rawNormal_ne (S : Size) (p : Perimeter) : rawNormal P Q i j S p≠0 := by
  unfold rawNormal
  apply normal_ne P Q i j hc
  by_cases hx : paramX (centered S p)=mid
  · right
    intro hy
    exact smallXY_ne S p (Prod.ext (congrArg Subtype.val hx) (congrArg Subtype.val hy))
  · exact Or.inl hx

include hc in
theorem small_exists (ρ : ℝ) (hρ : 0<ρ) : ∃ S : Size, ∀ p : Perimeter, ‖rawNormal P Q i j S p‖<ρ := by
  let f : Interval × Interval → ℂ := fun p => normal P Q i j p.1 p.2
  have hf : Continuous f := normal_continuous P Q i j
  have hz : f (mid,mid)=0 := normal_center P Q i j hc
  obtain ⟨d,hd,h⟩ := Metric.continuousAt_iff.mp hf.continuousAt ρ hρ
  let δ := min (d/2) (1/4)
  have hδ : 0<δ := lt_min (by positivity) (by norm_num)
  have hd' : δ<d := (min_le_left _ _).trans_lt (by linarith)
  have hδ' : δ≤1/4 := min_le_right _ _
  let S : Size := ⟨δ,hδ,by change (0:ℝ)≤1/2-δ; linarith,by change (1:ℝ)/2+δ≤1; linarith,
    by change (0:ℝ)≤1/2-δ; linarith,by change (1:ℝ)/2+δ≤1; linarith⟩
  refine ⟨S,?_⟩
  intro p
  have hp := bound p
  have hxy : dist (paramX (centered S p),paramY (centered S p)) (mid,mid)<d := by
    rw [Prod.dist_eq,max_lt_iff]
    change |1/2+δ*p.val.1-1/2|<d ∧ |1/2+δ*p.val.2-1/2|<d
    rw [show (1:ℝ)/2+δ*p.val.1-1/2=δ*p.val.1 by ring,
      show (1:ℝ)/2+δ*p.val.2-1/2=δ*p.val.2 by ring,abs_mul,abs_mul,abs_of_pos hδ]
    exact ⟨(mul_le_of_le_one_right hδ.le hp.1).trans_lt hd',(mul_le_of_le_one_right hδ.le hp.2).trans_lt hd'⟩
  have he := h hxy
  change dist (rawNormal P Q i j S p) (f (mid,mid))<ρ at he
  rwa [hz,dist_zero_right] at he

def normalPhase (S : Size) (p : Perimeter) : Circle := unitFactor (rawNormal P Q i j S p) (rawNormal_ne P Q i j hc S p)

theorem normalPhase_continuous (S : Size) : Continuous (normalPhase P Q i j hc S) :=
  continuous_unitFactor _ (rawNormal_continuous P Q i j S) (rawNormal_ne P Q i j hc S)

def ideal (p : Perimeter) : ℂ := ⟨(eps P i:ℝ)*p.val.1,p.val.2⟩

theorem eps_sq : (eps P i:ℝ)^2=1 := by unfold eps; split <;> norm_num

theorem eps_ne : (eps P i:ℝ)≠0 := by unfold eps; split <;> norm_num

theorem ideal_ne (p : Perimeter) : ideal P i p≠0 := by
  intro h
  have hx := congrArg Complex.re h
  have hy := congrArg Complex.im h
  change (eps P i:ℝ)*p.val.1=0 at hx
  change p.val.2=0 at hy
  have hx' := (mul_eq_zero.mp hx).resolve_left (eps_ne P i)
  have hp := (square_mem p.val).mp p.property
  rw [hx',hy] at hp
  norm_num at hp

def target (p : Perimeter) : Circle := unitFactor (ideal P i p) (ideal_ne P i p)

theorem ideal_continuous : Continuous (ideal P i) :=
  Complex.equivRealProdCLM.symm.continuous.comp (((continuous_const.mul (continuous_fst.comp continuous_subtype_val))).prodMk (continuous_snd.comp continuous_subtype_val))

theorem target_continuous : Continuous (target P i) :=
  continuous_unitFactor _ (ideal_continuous P i) (ideal_ne P i)

theorem factor_conj (z : ℂ) (hz : z≠0) (hn : conj z≠0) :
    unitFactor (conj z) hn=(unitFactor z hz)⁻¹ := by
  apply Subtype.ext
  rw [Circle.coe_inv_eq_conj]
  change conj z/(‖conj z‖:ℂ)=conj (z/(‖z‖:ℂ))
  rw [Complex.norm_conj,map_div₀,Complex.conj_ofReal]

theorem target_pos (h : (P.at i).positive=true) (p : Perimeter) : target P i p=SquarePhaseDegree.phase p := by
  have he : ideal P i p=xy p.val := by apply Complex.ext <;> simp [ideal,eps,h,xy]
  unfold target SquarePhaseDegree.phase
  congr 1

theorem target_neg (h : (P.at i).positive=false) (p : Perimeter) : target P i p=quarter^2*(SquarePhaseDegree.phase p)⁻¹ := by
  have he : ideal P i p=(((quarter^2:Circle):ℂ)*conj (xy p.val)) := by
    rw [pow_two,Circle.coe_mul]
    apply Complex.ext <;> simp [ideal,eps,h,xy,quarter,circleOf,Complex.I_sq,Complex.mul_re,Complex.mul_im]
  have hn : conj (xy p.val)≠0 := by intro h; exact xy_ne p (by simpa using congrArg conj h)
  calc
    _ = unitFactor (((quarter^2:Circle):ℂ)*conj (xy p.val)) (mul_ne_zero (Circle.coe_ne_zero _) hn) := by unfold target; congr 1
    _ = quarter^2*unitFactor (conj (xy p.val)) hn := factor_mul _ _ _
    _ = _ := by rw [factor_conj _ (xy_ne p) hn]; rfl

theorem changeAngle_congr {F G : Perimeter → Circle} (hf : Continuous F) (hg : Continuous G)
    (h : ∀ p,F p=G p) : changeAngle F hf=changeAngle G hg := by
  have he : F=G := funext h
  subst G
  rfl

theorem target_degree : changeAngle (target P i) (target_continuous P i)=(eps P i:ℝ)*(2*Real.pi) := by
  cases h : (P.at i).positive
  · calc
      _ = changeAngle (fun p => quarter^2*(SquarePhaseDegree.phase p)⁻¹) (continuous_const.mul phase_continuous.inv) := changeAngle_congr _ _ (target_neg P i h)
      _ = changeAngle (fun p => (SquarePhaseDegree.phase p)⁻¹) phase_continuous.inv := changeAngle_const_mul _ _ _
      _ = (-1:ℝ)*(2*Real.pi) := by
        have he := changeAngle_pow SquarePhaseDegree.phase phase_continuous (-1)
        simp only [zpow_neg_one,Int.cast_neg,Int.cast_one,square_degree] at he
        exact he
      _ = _ := by simp [eps,h]
  · rw [changeAngle_congr _ phase_continuous (target_pos P i h),square_degree]
    simp [eps,h]

/-- A nonzero common sign in either coordinate prevents opposite
normal phases. -/
theorem factors_not_opposite (z w : ℂ) (hz : z≠0) (hw : w≠0)
    (h : 0<z.re*w.re ∨ 0<z.im*w.im) :
    (unitFactor z hz : ℂ)≠ -(unitFactor w hw : ℂ) := by
  intro he
  have hnz := norm_pos_iff.mpr hz
  have hnw := norm_pos_iff.mpr hw
  rcases h with h|h
  · have hr := congrArg Complex.re he
    change (unitFactor z hz).val.re= -(unitFactor w hw).val.re at hr
    rw [factor_re,factor_re] at hr
    rcases mul_pos_iff.mp h with ⟨a,b⟩|⟨a,b⟩
    · linarith [div_pos a hnz,div_pos b hnw]
    · linarith [div_neg_of_neg_of_pos a hnz,div_neg_of_neg_of_pos b hnw]
  · have hr := congrArg Complex.im he
    change (unitFactor z hz).val.im= -(unitFactor w hw).val.im at hr
    rw [factor_im,factor_im] at hr
    rcases mul_pos_iff.mp h with ⟨a,b⟩|⟨a,b⟩
    · linarith [div_pos a hnz,div_pos b hnw]
    · linarith [div_neg_of_neg_of_pos a hnz,div_neg_of_neg_of_pos b hnw]

include hc in
theorem normal_agrees (S : Size) (p : Perimeter) :
    0<(rawNormal P Q i j S p).re*(ideal P i p).re ∨
    0<(rawNormal P Q i j S p).im*(ideal P i p).im := by
  by_cases hx : p.val.1=0
  · right
    have hy : p.val.2≠0 := by
      intro hy
      have hh := (square_mem p.val).mp p.property
      rw [hx,hy] at hh
      norm_num at hh
    have hX : paramX (centered S p)=mid := Subtype.ext (by change 1/2+S.δ*p.val.1=1/2; rw [hx]; ring)
    unfold rawNormal
    rw [hX,center_imag P Q i j hc]
    change 0<4*(1/2+S.δ*p.val.2-1/2)*p.val.2
    rw [show 4*(1/2+S.δ*p.val.2-1/2)*p.val.2=4*S.δ*p.val.2^2 by ring]
    exact mul_pos (mul_pos (by norm_num) S.pos) (sq_pos_of_ne_zero hy)
  · left
    let s := paramX (centered S p)
    change 0<(normal P Q i j s (paramY (centered S p))).re*((eps P i:ℝ)*p.val.1)
    -- Keep the products parenthesized as in the actual ideal coordinate.
    have he : (normal P Q i j s (paramY (centered S p))).re*((eps P i:ℝ)*p.val.1)=
        slope P i s*S.δ*p.val.1^2 := by
      rw [normal_real P Q i j hc]
      unfold horizontalOffset
      change (eps P i:ℝ)*slope P i s*(1/2+S.δ*p.val.1-1/2)*((eps P i:ℝ)*p.val.1)=_
      calc
        _ = (eps P i:ℝ)^2*(slope P i s*S.δ*p.val.1^2) := by ring
        _ = _ := by rw [eps_sq,one_mul]
    rw [he]
    exact mul_pos (mul_pos (slope_pos P Q i j hc s) S.pos) (sq_pos_of_ne_zero hx)

include hc in
theorem normal_degree (S : Size) : changeAngle (normalPhase P Q i j hc S) (normalPhase_continuous P Q i j hc S)=(eps P i:ℝ)*(2*Real.pi) := by
  have hn (p : Perimeter) : (normalPhase P Q i j hc S p:ℂ)≠ -(target P i p:ℂ) :=
    factors_not_opposite _ _ _ _ (normal_agrees P Q i j hc S p)
  obtain ⟨a,ha,he⟩ := GraphPhaseComparison.continuous_phase_correction
    (normalPhase P Q i j hc S) (target P i) (normalPhase_continuous P Q i j hc S) (target_continuous P i) hn
  rw [correction_invariant _ _ _ _ a ha he,target_degree]

#print axioms small_exists
#print axioms target_degree
#print axioms normal_agrees
#print axioms normal_degree
end KnotGeometry.CurtainNormalDegree
