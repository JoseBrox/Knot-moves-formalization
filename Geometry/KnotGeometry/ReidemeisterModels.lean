import KnotGeometry.SlabMoves
import Mathlib.Tactic

/-!
Explicit geometric local models of R1, R2 and R3. We prove the
ambient smooth diffeomorphisms, the exact projected coincidences,
and the fixed endpoint conditions. This is not yet a theorem that
a face in an arbitrary Gauss diagram can be put in these coordinates.

The R1 model is isolated in a height interval; the R2/R3 models
use horizontal shears in a high slab, with other strands below it.
The formulas need not be compactly supported in the other coordinates.
-/

noncomputable section

open scoped ContDiff Manifold

namespace KnotGeometry.ReidemeisterModels

open SlabMoves

def bump (x : ℝ) : ℝ := Real.smoothTransition (4-x^2)

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

theorem bump_nonneg (x : ℝ) : 0 ≤ bump x := Real.smoothTransition.nonneg _
theorem bump_le_one (x : ℝ) : bump x ≤ 1 := Real.smoothTransition.le_one _
theorem bump_one {x : ℝ} (h : x^2 ≤ 3) : bump x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem bump_zero {x : ℝ} (h : 4 ≤ x^2) : bump x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem bump_even (x : ℝ) : bump (-x) = bump x := by simp [bump]

theorem square_one {x : ℝ} (h : x^2 = 1) : x = -1 ∨ x = 1 := by
  have he : (x-1)*(x+1) = 0 := by nlinarith
  rcases mul_eq_zero.mp he with he | he
  · right; linarith
  · left; linarith

theorem square_equal {x y : ℝ} (h : x^2 = y^2) : x = y ∨ y = -x := by
  have he : (x-y)*(x+y) = 0 := by nlinarith
  rcases mul_eq_zero.mp he with he | he
  · left; linarith
  · right; linarith

theorem square_le_one {x : ℝ} (h₁ : -1 ≤ x) (h₂ : x ≤ 1) : x^2 ≤ 1 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ x+1 by linarith)]

def project (p : Space) : Plane := p.1

/-! R1: one arc, monotone in height, with a projected loop that
disappears under an explicit height-dependent horizontal shear. -/

def R1before (x : ℝ) : Space := ((x^2,x^3-bump x*x),x)
def R1after (x : ℝ) : Space := ((x^2,x^3+bump x*x),x)

def r1Angle (z : ℝ) : ℝ := 2*bump z*z

theorem r1Angle_smooth : ContDiff ℝ ∞ r1Angle :=
  (contDiff_const.mul bump_smooth).mul contDiff_id

def r1Move (t : ℝ) : Space ≃ₘ[ℝ] Space :=
  horizontal (planarShear (fun _ => 1) contDiff_const) r1Angle r1Angle_smooth t

theorem r1_moves (x : ℝ) : r1Move 1 (R1before x) = R1after x := by
  change ((x^2,x^3-bump x*x+1*r1Angle x*1),x) = ((x^2,x^3+bump x*x),x)
  simp only [r1Angle,one_mul,mul_one]
  congr 2
  ring

theorem r1_fixed (t : ℝ) (p : Space) (h : 4 ≤ p.2^2) :
    r1Move t p = p :=
  horizontal_fixed _ _ _ _ _ (by simp [r1Angle,bump_zero h])

theorem r1_before_injective : Function.Injective R1before :=
  fun _ _ h => congrArg Prod.snd h

theorem r1_after_injective : Function.Injective R1after :=
  fun _ _ h => congrArg Prod.snd h

theorem r1_before_double (s t : ℝ) :
    (s ≠ t ∧ project (R1before s) = project (R1before t)) ↔
      (s = -1 ∧ t = 1) ∨ (s = 1 ∧ t = -1) := by
  constructor
  · rintro ⟨hne,h⟩
    have hx : s^2=t^2 := congrArg Prod.fst h
    have hy : s^3-bump s*s=t^3-bump t*t := congrArg Prod.snd h
    have ht := (square_equal hx).resolve_left hne
    subst t
    rw [bump_even] at hy
    have hprod : s*(s^2-bump s)=0 := by nlinarith
    have hsn : s ≠ 0 := by
      intro he
      apply hne
      simp [he]
    have hs : s^2=bump s := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hsn)
    have hsq : s^2 ≤ 3 := hs.trans_le ((bump_le_one s).trans (by norm_num))
    rw [bump_one hsq] at hs
    rcases square_one hs with he | he
    · left; simp [he]
    · right; simp [he]
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    have hp : bump (1:ℝ)=1 := bump_one (by norm_num)
    have hn : bump (-1:ℝ)=1 := bump_one (by norm_num)
    norm_num [project,R1before,hp,hn]

theorem r1_after_projection_injective : Function.Injective (project ∘ R1after) := by
  intro s t h
  have hx : s^2=t^2 := congrArg Prod.fst h
  have hy : s^3+bump s*s=t^3+bump t*t := congrArg Prod.snd h
  rcases square_equal hx with he | he
  · exact he
  subst t
  rw [bump_even] at hy
  have hprod : s*(s^2+bump s)=0 := by nlinarith
  rcases mul_eq_zero.mp hprod with he | he
  · simp [he]
  · have hs : s=0 := by nlinarith [sq_nonneg s,bump_nonneg s]
    simp [hs]

/-! R2 and R3: a top graph in the middle of the slab. The ambient
map is smooth, the lower strands are pointwise fixed, and the graph
deformation vanishes for |x| ≥ 2. -/

def shiftProfile (x : ℝ) : ℝ := 2*bump x
theorem shiftProfile_smooth : ContDiff ℝ ∞ shiftProfile :=
  contDiff_const.mul bump_smooth

def highMove (t : ℝ) : Space ≃ₘ[ℝ] Space :=
  horizontal (planarShear shiftProfile shiftProfile_smooth) slabCutoff slabCutoff_smooth t

theorem high_moves (t x y : ℝ) :
    highMove t ((x,y),1/2) = ((x,y+t*shiftProfile x),1/2) :=
  horizontal_slice _ _ _ t (1/2) (x,y) slabCutoff_middle

theorem high_fixed_lower (t : ℝ) (p : Space) (h : p.2 ≤ 0) : highMove t p = p :=
  horizontal_fixed _ _ _ t p (slabCutoff_outside (Or.inl h))

theorem high_fixed_ends (t : ℝ) (p : Space) (h : 4 ≤ p.1.1^2) : highMove t p = p := by
  change ((p.1.1,p.1.2+(t*slabCutoff p.2)*shiftProfile p.1.1),p.2)=p
  simp [shiftProfile,bump_zero h]

def R2overBefore (x : ℝ) : Space := ((x,x^2-1),1/2)
def R2overAfter (x : ℝ) : Space := ((x,x^2-1+shiftProfile x),1/2)
def R2under (x : ℝ) : Space := ((x,0),-1)

theorem r2_moves (x : ℝ) : highMove 1 (R2overBefore x) = R2overAfter x := by
  simpa [R2overBefore,R2overAfter] using high_moves 1 x (x^2-1)

theorem r2_under_fixed (t x : ℝ) : highMove t (R2under x) = R2under x :=
  high_fixed_lower t _ (by norm_num [R2under])

theorem r2_before_crossings (x y : ℝ) :
    project (R2overBefore x) = project (R2under y) ↔
      x = y ∧ (x = -1 ∨ x = 1) := by
  constructor
  · intro h
    have hx : x=y := congrArg Prod.fst h
    have hy : x^2-1=0 := congrArg Prod.snd h
    exact ⟨hx,square_one (by linarith)⟩
  · rintro ⟨rfl,h | h⟩ <;> norm_num [project,R2overBefore,R2under,h]

theorem r2_after_no_crossings (x y : ℝ) :
    project (R2overAfter x) ≠ project (R2under y) := by
  intro h
  have hy : x^2-1+2*bump x=0 := congrArg Prod.snd h
  by_cases hs : x^2 ≤ 1
  · rw [bump_one (hs.trans (by norm_num))] at hy
    nlinarith [sq_nonneg x]
  · nlinarith [bump_nonneg x]

/-! R3: the middle and bottom graphs cross at the origin. The top
graph crosses them in opposite orders before/after a high shear. -/

def R3topBefore (x : ℝ) : Space := ((x,-bump x),1/2)
def R3topAfter (x : ℝ) : Space := ((x,bump x),1/2)
def R3middle (x : ℝ) : Space := ((x,x),-1)
def R3bottom (x : ℝ) : Space := ((x,-x),-2)

theorem r3_moves (x : ℝ) : highMove 1 (R3topBefore x) = R3topAfter x := by
  rw [R3topBefore,high_moves]
  change ((x,-bump x+1*(2*bump x)),1/2)=((x,bump x),1/2)
  congr 2
  ring

theorem r3_middle_fixed (t x : ℝ) : highMove t (R3middle x) = R3middle x :=
  high_fixed_lower t _ (by norm_num [R3middle])

theorem r3_bottom_fixed (t x : ℝ) : highMove t (R3bottom x) = R3bottom x :=
  high_fixed_lower t _ (by norm_num [R3bottom])

theorem bump_eq_self {x : ℝ} (h : bump x=x) : x=1 := by
  have h₀ : 0 ≤ x := h ▸ bump_nonneg x
  have h₁ : x ≤ 1 := h ▸ bump_le_one x
  have hs := square_le_one (show -1 ≤ x by linarith) h₁
  rw [bump_one (hs.trans (by norm_num))] at h
  exact h.symm

theorem neg_bump_eq_self {x : ℝ} (h : -bump x=x) : x = -1 := by
  have h₀ : -1 ≤ x := by linarith [bump_le_one x]
  have h₁ : x ≤ 1 := by linarith [bump_nonneg x]
  rw [bump_one ((square_le_one h₀ h₁).trans (by norm_num))] at h
  exact h.symm

theorem r3_top_before_middle (x y : ℝ) :
    project (R3topBefore x) = project (R3middle y) ↔ x=y ∧ x = -1 := by
  constructor
  · intro h
    have hx : x=y := congrArg Prod.fst h
    have hy : -bump x=y := congrArg Prod.snd h
    exact ⟨hx,neg_bump_eq_self (hy.trans hx.symm)⟩
  · rintro ⟨rfl,rfl⟩
    simp [project,R3topBefore,R3middle,bump_one (x := -1) (by norm_num)]

theorem r3_top_before_bottom (x y : ℝ) :
    project (R3topBefore x) = project (R3bottom y) ↔ x=y ∧ x=1 := by
  constructor
  · intro h
    have hx : x=y := congrArg Prod.fst h
    have hy : -bump x= -y := congrArg Prod.snd h
    exact ⟨hx,bump_eq_self (by linarith)⟩
  · rintro ⟨rfl,rfl⟩
    simp [project,R3topBefore,R3bottom,bump_one (x := 1) (by norm_num)]

theorem r3_top_after_middle (x y : ℝ) :
    project (R3topAfter x) = project (R3middle y) ↔ x=y ∧ x=1 := by
  constructor
  · intro h
    have hx : x=y := congrArg Prod.fst h
    have hy : bump x=y := congrArg Prod.snd h
    exact ⟨hx,bump_eq_self (hy.trans hx.symm)⟩
  · rintro ⟨rfl,rfl⟩
    simp [project,R3topAfter,R3middle,bump_one (x := 1) (by norm_num)]

theorem r3_top_after_bottom (x y : ℝ) :
    project (R3topAfter x) = project (R3bottom y) ↔ x=y ∧ x = -1 := by
  constructor
  · intro h
    have hx : x=y := congrArg Prod.fst h
    have hy : bump x= -y := congrArg Prod.snd h
    exact ⟨hx,neg_bump_eq_self (by linarith)⟩
  · rintro ⟨rfl,rfl⟩
    simp [project,R3topAfter,R3bottom,bump_one (x := -1) (by norm_num)]

theorem r3_middle_bottom (x y : ℝ) :
    project (R3middle x) = project (R3bottom y) ↔ x=0 ∧ y=0 := by
  constructor
  · intro h
    have hx : x=y := congrArg Prod.fst h
    have hy : x= -y := congrArg Prod.snd h
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨rfl,rfl⟩
    simp [project,R3middle,R3bottom]

/-- At the indicated ends the ambient map fixes the entire graph and
the two lower strands throughout the motion. -/
theorem r2_r3_endpoints (t x : ℝ) (h : 4 ≤ x^2) :
    highMove t (R2overBefore x) = R2overBefore x ∧
    highMove t (R3topBefore x) = R3topBefore x :=
  ⟨high_fixed_ends t _ h,high_fixed_ends t _ h⟩

#print axioms r1Move
#print axioms r1_moves
#print axioms r1_fixed
#print axioms r1_before_double
#print axioms r1_after_projection_injective
#print axioms highMove
#print axioms r2_moves
#print axioms r2_before_crossings
#print axioms r2_after_no_crossings
#print axioms r3_moves
#print axioms r3_top_before_middle
#print axioms r3_top_before_bottom
#print axioms r3_top_after_middle
#print axioms r3_top_after_bottom
#print axioms r3_middle_bottom
#print axioms r2_r3_endpoints

end KnotGeometry.ReidemeisterModels
