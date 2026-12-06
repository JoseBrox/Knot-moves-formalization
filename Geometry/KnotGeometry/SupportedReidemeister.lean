import KnotGeometry.SmoothPairCancellation
import KnotGeometry.ReidemeisterModels

/-! Compactly supported smooth realizations of the existing R1, R2
and R3 local models. Instead of cutting off a shear in its translation
coordinate (which need not be invertible), conjugate a radial rotation
by exact smooth moving-centre coordinates. The endpoint arcs agree
pointwise with ReidemeisterModels, and all lower strands stay fixed
for R2/R3. Application to an actual marked diagram region still
requires its geometric charts and the retained-complement check. -/
noncomputable section
namespace KnotGeometry.SupportedReidemeister
open SlabMoves ReidemeisterModels
open scoped ContDiff Manifold
set_option maxHeartbeats 10000000

def wide (x : ℝ) : ℝ := Real.smoothTransition (9-x^2)
theorem wide_smooth : ContDiff ℝ ∞ wide :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
theorem wide_one {x : ℝ} (h : x^2≤4) : wide x=1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem wide_zero {x : ℝ} (h : 9≤x^2) : wide x=0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

def rotateMotion (t : ℝ) : Space ≃ₘ[ℝ] Space :=
  horizontal (SmoothPairCancellation.planar 0) wide wide_smooth t

theorem rotate_value (t : ℝ) (p : Space) :
    rotateMotion t p=(SmoothPairCancellation.rotate 0 (t*wide p.2) p.1,p.2) := rfl
theorem rotate_joint :
    Continuous (fun p : ℝ × Space => rotateMotion p.1 p.2) :=
  horizontal_joint _ _ _
theorem rotate_start (p : Space) : rotateMotion 0 p=p := by
  rw [rotate_value,zero_mul,SmoothPairCancellation.rotate_zero]
theorem rotate_fixed (t : ℝ) (p : Space)
    (h : 9≤p.2^2 ∨ 1≤SmoothPairCancellation.radiusSq 0 p.1) :
    rotateMotion t p=p := by
  rw [rotate_value]
  apply Prod.ext
  · rcases h with h|h
    · rw [wide_zero h,mul_zero,SmoothPairCancellation.rotate_zero]
    · exact SmoothPairCancellation.rotate_off 0 _ _ h
  · rfl

theorem half_turn (p : Plane) (hp : SmoothPairCancellation.radiusSq 0 p≤1/4) :
    SmoothPairCancellation.rotate 0 1 p=(-p.1,-p.2) := by
  unfold SmoothPairCancellation.rotate
  rw [SmoothPairCancellation.cutoff_inside 0 p hp]
  simp [Real.sin_pi,Real.cos_pi]

def r1Forward (p : Space) : Space :=
  (((p.1.1-p.2^2)/4,(p.1.2-p.2^3)/4),p.2)
def r1Back (p : Space) : Space :=
  ((4*p.1.1+p.2^2,4*p.1.2+p.2^3),p.2)

def r1Chart : Space ≃ₘ[ℝ] Space where
  toEquiv := ⟨r1Forward,r1Back,
    by
      rintro ⟨⟨x,y⟩,z⟩
      apply Prod.ext
      · apply Prod.ext <;> dsimp [r1Forward,r1Back] <;> ring
      · rfl,
    by
      rintro ⟨⟨x,y⟩,z⟩
      apply Prod.ext
      · apply Prod.ext <;> dsimp [r1Forward,r1Back] <;> ring
      · rfl⟩
  contMDiff_toFun := (show ContDiff ℝ ∞ r1Forward by unfold r1Forward; simp only [div_eq_mul_inv]; fun_prop).contMDiff
  contMDiff_invFun := (show ContDiff ℝ ∞ r1Back by unfold r1Back; fun_prop).contMDiff

/-- Smooth conjugation, also proving joint continuity of the family. -/
def conjugate (C : Space ≃ₘ[ℝ] Space) (t : ℝ) : Space ≃ₘ[ℝ] Space :=
  C.trans ((rotateMotion t).trans C.symm)
theorem conjugate_value (C : Space ≃ₘ[ℝ] Space) (t : ℝ) (p : Space) :
    conjugate C t p=C.symm (rotateMotion t (C p)) := rfl
theorem homeo_conjugate_joint (C : Space ≃ₜ Space)
    (H : ℝ × Space → Space) (hH : Continuous H) :
    Continuous (fun p : ℝ × Space => C.symm (H (p.1,C p.2))) :=
  C.symm.continuous.comp (hH.comp (continuous_fst.prodMk (C.continuous.comp continuous_snd)))

set_option maxHeartbeats 1000000 in
theorem conjugate_joint (C : Space ≃ₘ[ℝ] Space) :
    Continuous (fun p : ℝ × Space => conjugate C p.1 p.2) := by
  have h := homeo_conjugate_joint C.toHomeomorph
    (fun p : ℝ × Space => rotateMotion p.1 p.2) rotate_joint
  exact h
theorem conjugate_start (C : Space ≃ₘ[ℝ] Space) (p : Space) :
    conjugate C 0 p=p := by rw [conjugate_value,rotate_start]; exact C.symm_apply_apply p
theorem conjugate_fixed (C : Space ≃ₘ[ℝ] Space) (t : ℝ) (p : Space)
    (h : 9≤(C p).2^2 ∨ 1≤SmoothPairCancellation.radiusSq 0 (C p).1) :
    conjugate C t p=p := by
  rw [conjugate_value,rotate_fixed _ _ h]
  exact C.symm_apply_apply p

def r1 (t : ℝ) : Space ≃ₘ[ℝ] Space := conjugate r1Chart t

theorem r1_before (x : ℝ) : r1Chart (R1before x)=((0,-bump x*x/4),x) := by
  change r1Forward (R1before x)=_
  unfold r1Forward R1before
  apply Prod.ext
  · apply Prod.ext <;> dsimp only <;> ring
  · rfl
theorem r1_after (x : ℝ) : r1Chart (R1after x)=((0,bump x*x/4),x) := by
  change r1Forward (R1after x)=_
  unfold r1Forward R1after
  apply Prod.ext
  · apply Prod.ext <;> dsimp only <;> ring
  · rfl

theorem r1_endpoint (x : ℝ) : r1 1 (R1before x)=R1after x := by
  apply r1Chart.injective
  change r1Chart (r1Chart.symm (rotateMotion 1 (r1Chart (R1before x))))=_
  rw [Diffeomorph.apply_symm_apply]
  change rotateMotion 1 (r1Chart (R1before x))=r1Chart (R1after x)
  rw [r1_before,r1_after,rotate_value]
  by_cases hx : x^2≤4
  · have hb := bump_nonneg x
    have hb' := bump_le_one x
    have hsq : (bump x*x)^2≤4 := calc
      _ = bump x^2*x^2 := by ring
      _ ≤ 1*x^2 := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hb (sub_nonneg.mpr hb')]) (sq_nonneg x)
      _ ≤ 4 := by simpa using hx
    have hr : SmoothPairCancellation.radiusSq 0 (0,-bump x*x/4)≤1/4 := by
      unfold SmoothPairCancellation.radiusSq
      dsimp only
      nlinarith
    rw [wide_one hx,one_mul,half_turn _ hr]
    apply Prod.ext
    · apply Prod.ext <;> ring
    · rfl
  · rw [bump_zero (le_of_lt (lt_of_not_ge hx))]
    simp [SmoothPairCancellation.rotate]

theorem r1_fixed (t : ℝ) (p : Space)
    (h : 9≤p.2^2 ∨ 16≤(p.1.1-p.2^2)^2+(p.1.2-p.2^3)^2) :
    r1 t p=p := by
  apply conjugate_fixed
  rcases h with h|h
  · exact Or.inl h
  · right
    change 1≤SmoothPairCancellation.radiusSq 0
      ((p.1.1-p.2^2)/4,(p.1.2-p.2^3)/4)
    unfold SmoothPairCancellation.radiusSq
    dsimp only
    nlinarith

/-- Rotate in the transverse (y,z) plane, elliptically scaled to
exclude the whole lower half-space, about the moving top-arc centre. -/
def highForward (c : ℝ → ℝ) (p : Space) : Space :=
  (((p.1.2-c p.1.1)/2,2*(p.2-1/2)),p.1.1)
def highBack (c : ℝ → ℝ) (p : Space) : Space :=
  ((p.2,2*p.1.1+c p.2),p.1.2/2+1/2)

def highChart (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) : Space ≃ₘ[ℝ] Space where
  toEquiv := ⟨highForward c,highBack c,
    by
      rintro ⟨⟨x,y⟩,z⟩
      apply Prod.ext
      · apply Prod.ext <;> dsimp [highForward,highBack] <;> ring
      · dsimp [highForward,highBack]; ring,
    by
      rintro ⟨⟨x,y⟩,z⟩
      apply Prod.ext
      · apply Prod.ext <;> dsimp [highForward,highBack] <;> ring
      · rfl⟩
  contMDiff_toFun := (show ContDiff ℝ ∞ (highForward c) by unfold highForward; simp only [div_eq_mul_inv]; fun_prop).contMDiff
  contMDiff_invFun := (show ContDiff ℝ ∞ (highBack c) by unfold highBack; simp only [div_eq_mul_inv]; fun_prop).contMDiff

def high (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (t : ℝ) : Space ≃ₘ[ℝ] Space :=
  conjugate (highChart c hc) t

theorem high_endpoint (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (x : ℝ) :
    high c hc 1 ((x,c x-bump x),1/2)=((x,c x+bump x),1/2) := by
  apply (highChart c hc).injective
  change highChart c hc ((highChart c hc).symm
    (rotateMotion 1 (highChart c hc ((x,c x-bump x),1/2))))=_
  rw [Diffeomorph.apply_symm_apply]
  have h₀ : highChart c hc ((x,c x-bump x),1/2)=((-bump x/2,0),x) := by
    change (((c x-bump x-c x)/2,2*(1/2-1/2)),x)=_
    apply Prod.ext
    · apply Prod.ext <;> ring
    · rfl
  have h₁ : highChart c hc ((x,c x+bump x),1/2)=((bump x/2,0),x) := by
    change (((c x+bump x-c x)/2,2*(1/2-1/2)),x)=_
    apply Prod.ext
    · apply Prod.ext <;> ring
    · rfl
  change rotateMotion 1 (highChart c hc ((x,c x-bump x),1/2))=
    highChart c hc ((x,c x+bump x),1/2)
  rw [h₀,h₁,rotate_value]
  by_cases hx : x^2≤4
  · have hb := bump_nonneg x
    have hb' := bump_le_one x
    have hr : SmoothPairCancellation.radiusSq 0 (-bump x/2,0)≤1/4 := by
      unfold SmoothPairCancellation.radiusSq
      dsimp only
      nlinarith [mul_nonneg hb (sub_nonneg.mpr hb')]
    rw [wide_one hx,one_mul,half_turn _ hr]
    apply Prod.ext
    · apply Prod.ext <;> ring
    · rfl
  · rw [bump_zero (le_of_lt (lt_of_not_ge hx))]
    simp [SmoothPairCancellation.rotate]

theorem high_fixed (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (t : ℝ) (p : Space)
    (h : 9≤p.1.1^2 ∨ p.2≤0 ∨ 1≤p.2 ∨ 4≤(p.1.2-c p.1.1)^2) :
    high c hc t p=p := by
  apply conjugate_fixed
  rcases h with h|h|h|h
  · exact Or.inl h
  all_goals
    right
    change 1≤SmoothPairCancellation.radiusSq 0
      ((p.1.2-c p.1.1)/2,2*(p.2-1/2))
    unfold SmoothPairCancellation.radiusSq
    dsimp only
  · have hz : (2*(p.2-1/2))^2≥1 := by
      nlinarith [sq_nonneg p.2]
    nlinarith [sq_nonneg ((p.1.2-c p.1.1)/2)]
  · have hz : (2*(p.2-1/2))^2≥1 := by
      nlinarith [sq_nonneg (p.2-1)]
    nlinarith [sq_nonneg ((p.1.2-c p.1.1)/2)]
  · nlinarith [sq_nonneg (2*(p.2-1/2))]

def r2Center (x : ℝ) : ℝ := x^2-1+bump x
theorem r2Center_smooth : ContDiff ℝ ∞ r2Center :=
  ((contDiff_id.pow 2).sub contDiff_const).add bump_smooth

def r2 (t : ℝ) : Space ≃ₘ[ℝ] Space := high r2Center r2Center_smooth t
def r3 (t : ℝ) : Space ≃ₘ[ℝ] Space := high (fun _ => 0) contDiff_const t

theorem r2_endpoint (x : ℝ) : r2 1 (R2overBefore x)=R2overAfter x := by
  have h := high_endpoint r2Center r2Center_smooth x
  have h₀ : ((x,r2Center x-bump x),(1/2:ℝ))=R2overBefore x := by
    unfold r2Center R2overBefore
    congr 2
    ring
  have h₁ : ((x,r2Center x+bump x),(1/2:ℝ))=R2overAfter x := by
    unfold r2Center R2overAfter shiftProfile
    congr 2
    ring
  rw [h₀,h₁] at h
  exact h

theorem r3_endpoint (x : ℝ) : r3 1 (R3topBefore x)=R3topAfter x := by
  simpa [r3,R3topBefore,R3topAfter] using high_endpoint (fun _ => 0) contDiff_const x

theorem r2_under (t x : ℝ) : r2 t (R2under x)=R2under x :=
  high_fixed _ _ _ _ (Or.inr (Or.inl (by norm_num [R2under])))
theorem r3_middle (t x : ℝ) : r3 t (R3middle x)=R3middle x :=
  high_fixed _ _ _ _ (Or.inr (Or.inl (by norm_num [R3middle])))
theorem r3_bottom (t x : ℝ) : r3 t (R3bottom x)=R3bottom x :=
  high_fixed _ _ _ _ (Or.inr (Or.inl (by norm_num [R3bottom])))

theorem r1_joint : Continuous (fun p : ℝ × Space => r1 p.1 p.2) := conjugate_joint _
theorem r2_joint : Continuous (fun p : ℝ × Space => r2 p.1 p.2) := conjugate_joint _
theorem r3_joint : Continuous (fun p : ℝ × Space => r3 p.1 p.2) := conjugate_joint _
theorem r1_start (p : Space) : r1 0 p=p := conjugate_start _ _
theorem r2_start (p : Space) : r2 0 p=p := conjugate_start _ _
theorem r3_start (p : Space) : r3 0 p=p := conjugate_start _ _

/-- One compact support box for all three models, independent of the
isotopy time. It is intentionally larger than each individual support. -/
theorem r1_box_fixed (t : ℝ) (p : Space)
    (h : |p.1.1|≥32 ∨ |p.1.2|≥32 ∨ |p.2|≥3) : r1 t p=p := by
  by_cases hz : 9≤p.2^2
  · exact r1_fixed t p (Or.inl hz)
  have hz' : |p.2|<3 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have hc : |p.2^3|≤27 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hz'.le 3).trans (by norm_num)
  apply r1_fixed
  right
  rcases h with hx|hy|h
  · have hdist : 4≤|p.1.1-p.2^2| := by
      have hh := abs_sub_abs_le_abs_sub p.1.1 (p.2^2)
      rw [abs_of_nonneg (sq_nonneg p.2)] at hh
      linarith
    have hh : 16≤(p.1.1-p.2^2)^2 := by
      by_cases hn : 0≤p.1.1-p.2^2
      · rw [abs_of_nonneg hn] at hdist; nlinarith
      · rw [abs_of_neg (lt_of_not_ge hn)] at hdist; nlinarith
    nlinarith [sq_nonneg (p.1.2-p.2^3)]
  · have hdist : 4≤|p.1.2-p.2^3| := by
      linarith [abs_sub_abs_le_abs_sub p.1.2 (p.2^3)]
    have hh : 16≤(p.1.2-p.2^3)^2 := by
      by_cases hn : 0≤p.1.2-p.2^3
      · rw [abs_of_nonneg hn] at hdist; nlinarith
      · rw [abs_of_neg (lt_of_not_ge hn)] at hdist; nlinarith
    nlinarith [sq_nonneg (p.1.1-p.2^2)]
  · exact (not_le_of_gt hz' h).elim

#print axioms r1Chart
#print axioms highChart
#print axioms conjugate_joint
#print axioms r1_endpoint
#print axioms r1_fixed
#print axioms high_endpoint
#print axioms high_fixed
#print axioms r2_endpoint
#print axioms r3_endpoint
#print axioms r2_under
#print axioms r3_middle
#print axioms r3_bottom
#print axioms r1_joint
#print axioms r2_joint
#print axioms r3_joint
#print axioms r1_start
#print axioms r2_start
#print axioms r3_start
#print axioms r1_box_fixed
end KnotGeometry.SupportedReidemeister
