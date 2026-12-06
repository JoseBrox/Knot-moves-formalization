import KnotGeometry.SlabMoves
import KnotGeometry.GeometricBraid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A supported smooth ambient cancellation of a circular two-strand
Reidemeister-II model. The two opposite exchanges are realized by
one plane rotation which increases to a half-turn and returns to
zero. A radial cutoff fixes the inactive third lane and the complete
outside of the unit cylinder. The existing polygonal/checker markings
are not identified with this circular local model here. -/
noncomputable section
namespace KnotGeometry.SmoothPairCancellation
open Set SlabMoves
open scoped ContDiff Manifold
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000

def radiusSq (c : ℝ) (p : Plane) : ℝ := (p.1-c)^2+p.2^2

def cutoff (c : ℝ) (p : Plane) : ℝ :=
  1-Real.smoothTransition ((radiusSq c p-1/4)*(4/3))

theorem cutoff_smooth (c : ℝ) : ContDiff ℝ ∞ (cutoff c) := by
  have hr : ContDiff ℝ ∞ (radiusSq c) := by unfold radiusSq; fun_prop
  unfold cutoff
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((hr.sub contDiff_const).mul contDiff_const))

theorem cutoff_inside (c : ℝ) (p : Plane) (hp : radiusSq c p≤1/4) :
    cutoff c p=1 := by
  unfold cutoff
  rw [Real.smoothTransition.zero_of_nonpos (by nlinarith),sub_zero]

theorem cutoff_outside (c : ℝ) (p : Plane) (hp : 1≤radiusSq c p) :
    cutoff c p=0 := by
  unfold cutoff
  rw [Real.smoothTransition.one_of_one_le (by nlinarith),sub_self]

def rotate (c t : ℝ) (p : Plane) : Plane :=
  let a := Real.pi*t*cutoff c p
  (c+Real.cos a*(p.1-c)-Real.sin a*p.2,
    Real.sin a*(p.1-c)+Real.cos a*p.2)

theorem radius_rotate (c t : ℝ) (p : Plane) :
    radiusSq c (rotate c t p)=radiusSq c p := by
  let a := Real.pi*t*cutoff c p
  change (c+Real.cos a*(p.1-c)-Real.sin a*p.2-c)^2+
    (Real.sin a*(p.1-c)+Real.cos a*p.2)^2=(p.1-c)^2+p.2^2
  calc
    _ = (Real.cos a^2+Real.sin a^2)*((p.1-c)^2+p.2^2) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq,one_mul]

theorem cutoff_rotate (c t : ℝ) (p : Plane) :
    cutoff c (rotate c t p)=cutoff c p := by
  unfold cutoff
  rw [radius_rotate]

theorem rotate_add (c t u : ℝ) (p : Plane) :
    rotate c t (rotate c u p)=rotate c (t+u) p := by
  let a := Real.pi*t*cutoff c p
  let b := Real.pi*u*cutoff c p
  have he : Real.pi*(t+u)*cutoff c p=a+b := by dsimp [a,b]; ring
  change (c+Real.cos (Real.pi*t*cutoff c (rotate c u p))*((rotate c u p).1-c)-
    Real.sin (Real.pi*t*cutoff c (rotate c u p))*(rotate c u p).2,
    Real.sin (Real.pi*t*cutoff c (rotate c u p))*((rotate c u p).1-c)+
    Real.cos (Real.pi*t*cutoff c (rotate c u p))*(rotate c u p).2)=rotate c (t+u) p
  rw [cutoff_rotate]
  change
    (c+Real.cos a*(c+Real.cos b*(p.1-c)-Real.sin b*p.2-c)-
      Real.sin a*(Real.sin b*(p.1-c)+Real.cos b*p.2),
      Real.sin a*(c+Real.cos b*(p.1-c)-Real.sin b*p.2-c)+
      Real.cos a*(Real.sin b*(p.1-c)+Real.cos b*p.2)) =
    (c+Real.cos (Real.pi*(t+u)*cutoff c p)*(p.1-c)-Real.sin (Real.pi*(t+u)*cutoff c p)*p.2,
      Real.sin (Real.pi*(t+u)*cutoff c p)*(p.1-c)+Real.cos (Real.pi*(t+u)*cutoff c p)*p.2)
  rw [he,Real.cos_add,Real.sin_add]
  apply Prod.ext <;> dsimp only <;> ring

theorem rotate_zero (c : ℝ) (p : Plane) : rotate c 0 p=p := by
  unfold rotate
  apply Prod.ext <;> simp <;> ring

theorem rotate_off (c t : ℝ) (p : Plane) (hp : 1≤radiusSq c p) :
    rotate c t p=p := by
  unfold rotate
  rw [cutoff_outside c p hp]
  apply Prod.ext <;> simp <;> ring

theorem rotate_smooth (c : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => rotate c p.1 p.2) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × Plane => Real.pi*p.1*cutoff c p.2) :=
    (contDiff_const.mul contDiff_fst).mul ((cutoff_smooth c).comp contDiff_snd)
  have hx : ContDiff ℝ ∞ (fun p : ℝ × Plane => p.2.1-c) :=
    contDiff_snd.fst.sub contDiff_const
  have hy : ContDiff ℝ ∞ (fun p : ℝ × Plane => p.2.2) := contDiff_snd.snd
  have hc : ContDiff ℝ ∞ (fun p : ℝ × Plane => Real.cos (Real.pi*p.1*cutoff c p.2)) :=
    Real.contDiff_cos.comp h
  have hs : ContDiff ℝ ∞ (fun p : ℝ × Plane => Real.sin (Real.pi*p.1*cutoff c p.2)) :=
    Real.contDiff_sin.comp h
  exact ((contDiff_const.add (hc.mul hx)).sub (hs.mul hy)).prodMk
    ((hs.mul hx).add (hc.mul hy))

theorem reverse_parameter_smooth (f : ℝ × Plane → Plane) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => f (-p.1,p.2)) := by
  have hg : ContDiff ℝ ∞ (fun p : ℝ × Plane => (-p.1,p.2)) :=
    contDiff_fst.neg.prodMk contDiff_snd
  exact hf.comp hg

theorem rotate_backward_smooth (c : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => rotate c (-p.1) p.2) :=
  reverse_parameter_smooth (fun p => rotate c p.1 p.2) (rotate_smooth c)

def planar (c : ℝ) : PlanarMotion where
  forward := fun p => rotate c p.1 p.2
  backward := fun p => rotate c (-p.1) p.2
  inverse_left := by
    intro t p
    rw [rotate_add,neg_add_cancel,rotate_zero]
  inverse_right := by
    intro t p
    rw [rotate_add,add_neg_cancel,rotate_zero]
  smooth_forward := rotate_smooth c
  smooth_backward := rotate_backward_smooth c
  start := rotate_zero c

/-- The signed angular excursion of the two opposite crossings. -/
def excursion (x : ℝ) : ℝ :=
  Real.smoothTransition x-Real.smoothTransition (x-1)

theorem excursion_smooth : ContDiff ℝ ∞ excursion :=
  Real.smoothTransition.contDiff.sub (Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const))

theorem excursion_left (x : ℝ) (hx : x≤0) : excursion x=0 := by
  unfold excursion
  rw [Real.smoothTransition.zero_of_nonpos hx,
    Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero]

theorem excursion_right (x : ℝ) (hx : 2≤x) : excursion x=0 := by
  unfold excursion
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith),sub_self]

theorem excursion_first (x : ℝ) (hx : x≤1) :
    excursion x=Real.smoothTransition x := by
  unfold excursion
  rw [Real.smoothTransition.zero_of_nonpos (show x-1≤0 by linarith),sub_zero]

theorem excursion_second (x : ℝ) (hx : 1≤x) :
    excursion x=1-Real.smoothTransition (x-1) := by
  unfold excursion
  rw [Real.smoothTransition.one_of_one_le hx]

theorem excursion_half : excursion (1/2)=1/2 := by
  rw [excursion_first _ (by norm_num)]
  exact (GeometricBraid.half_iff _).mpr rfl

theorem excursion_middle : excursion 1=1 := by
  rw [excursion_first _ le_rfl,Real.smoothTransition.one_of_one_le le_rfl]

theorem excursion_three_halves : excursion (3/2)=1/2 := by
  rw [excursion_second _ (by norm_num)]
  rw [show (3/2:ℝ)-1=1/2 by ring,(GeometricBraid.half_iff _).mpr rfl]
  norm_num

def profile (sign : ℝ) (x : ℝ) : ℝ := sign*excursion x

theorem profile_smooth (sign : ℝ) : ContDiff ℝ ∞ (profile sign) :=
  contDiff_const.mul excursion_smooth

def motion (c sign s : ℝ) : Space ≃ₘ[ℝ] Space :=
  horizontal (planar c) (profile sign) (profile_smooth sign) s

theorem motion_value (c sign s : ℝ) (p : Space) :
    motion c sign s p=(rotate c (s*profile sign p.2) p.1,p.2) := rfl

theorem motion_joint (c sign : ℝ) :
    Continuous (fun p : ℝ × Space => motion c sign p.1 p.2) :=
  horizontal_joint _ _ _

theorem motion_add (c sign s t : ℝ) (p : Space) :
    motion c sign s (motion c sign t p)=motion c sign (s+t) p := by
  rw [motion_value c sign t p,motion_value,motion_value]
  apply Prod.ext
  · change rotate c (s*profile sign p.2) (rotate c (t*profile sign p.2) p.1)=
      rotate c ((s+t)*profile sign p.2) p.1
    rw [rotate_add,add_mul]
  · rfl

theorem motion_fixed (c sign s : ℝ) (p : Space)
    (hp : p.2≤0 ∨ 2≤p.2 ∨ 1≤radiusSq c p.1) :
    motion c sign s p=p := by
  rw [motion_value]
  apply Prod.ext
  · change rotate c (s*profile sign p.2) p.1=p.1
    rcases hp with h|h|h
    · rw [profile,excursion_left _ h,mul_zero,mul_zero,rotate_zero]
    · rw [profile,excursion_right _ h,mul_zero,mul_zero,rotate_zero]
    · exact rotate_off c _ _ h
  · rfl

def left (c : ℝ) : Plane := (c-1/2,0)
def right (c : ℝ) : Plane := (c+1/2,0)

def leftStrand (c sign x : ℝ) : Space := motion c sign 1 (left c,x)
def rightStrand (c sign x : ℝ) : Space := motion c sign 1 (right c,x)

theorem pair_separate (c sign x : ℝ) : leftStrand c sign x≠rightStrand c sign x := by
  intro he
  have hh := (motion c sign 1).injective he
  have h := congrArg (fun p : Space => p.1.1) hh
  change c-1/2=c+1/2 at h
  linarith

theorem left_at_half (c : ℝ) : leftStrand c (-1) (1/2)=((c,1/2),1/2) := by
  unfold leftStrand
  rw [motion_value]
  dsimp only
  have h : cutoff c (left c)=1 := cutoff_inside c _ (by unfold radiusSq left; ring_nf; norm_num)
  unfold rotate profile
  rw [excursion_half,h]
  rw [show Real.pi*(1*((-1:ℝ)*(1/2)))*1=-(Real.pi/2) by ring]
  simp [left,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two]
  <;> ring

theorem right_at_half (c : ℝ) : rightStrand c (-1) (1/2)=((c,-1/2),1/2) := by
  unfold rightStrand
  rw [motion_value]
  dsimp only
  have h : cutoff c (right c)=1 := cutoff_inside c _ (by unfold radiusSq right; ring_nf; norm_num)
  unfold rotate profile
  rw [excursion_half,h]
  rw [show Real.pi*(1*((-1:ℝ)*(1/2)))*1=-(Real.pi/2) by ring]
  simp [right,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two]
  <;> ring

theorem left_at_middle (c : ℝ) : leftStrand c (-1) 1=(right c,1) := by
  unfold leftStrand
  rw [motion_value]
  dsimp only
  have h : cutoff c (left c)=1 := cutoff_inside c _ (by unfold radiusSq left; ring_nf; norm_num)
  unfold rotate profile
  rw [excursion_middle,h]
  rw [show Real.pi*(1*((-1:ℝ)*1))*1= -Real.pi by ring]
  simp [left,right,Real.cos_neg,Real.sin_neg,Real.cos_pi,Real.sin_pi]
  <;> ring

/-- Genuine ambient diffeomorphism cancelling the complete two-strand
circular excursion, fixing its complete exterior and the inactive lane. -/
theorem cancel_pair (c sign x : ℝ) :
    motion c sign (-1) (leftStrand c sign x)=(left c,x) ∧
    motion c sign (-1) (rightStrand c sign x)=(right c,x) := by
  constructor
  · unfold leftStrand
    rw [motion_add,neg_add_cancel]
    exact horizontal_start _ _ _ _
  · unfold rightStrand
    rw [motion_add,neg_add_cancel]
    exact horizontal_start _ _ _ _

theorem inactive_fixed (c sign s x : ℝ) :
    motion c sign s ((c+3/2,0),x)=((c+3/2,0),x) := by
  apply motion_fixed
  right; right
  unfold radiusSq
  norm_num
  <;> ring_nf

#print axioms radius_rotate
#print axioms rotate_add
#print axioms rotate_smooth
#print axioms planar
#print axioms excursion_smooth
#print axioms excursion_half
#print axioms excursion_three_halves
#print axioms motion
#print axioms motion_value
#print axioms motion_joint
#print axioms motion_fixed
#print axioms pair_separate
#print axioms left_at_half
#print axioms right_at_half
#print axioms left_at_middle
#print axioms cancel_pair
#print axioms inactive_fixed
end KnotGeometry.SmoothPairCancellation
