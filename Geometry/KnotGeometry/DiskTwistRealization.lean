import KnotGeometry.SphereFilling
import KnotGeometry.LinkFilling
import Figure2Blowdown
import Mathlib.Tactic

/-!
The actual polygonal crossing-disk strands used in Figure 2.

We interpolate the original integer vertices at their stated heights,
and construct an explicit ambient homeomorphism of C x R carrying
the untwisted paths to the twisted paths. The complex multiplier is
nonzero at every real height, not just at the integer levels.

This is a local geometric result. The multiplier is not radially
cut off, and the map is not yet identified with the surgery map of the
red unknot's solid-torus exterior.
-/
noncomputable section

open Set
open scoped ComplexConjugate

namespace KnotGeometry.DiskTwistRealization

open KnotMoves
open KnotMoves.Figure2.Blowdown

abbrev Space := ℂ × ℝ
abbrev Strand := Fin 3
abbrev Height := ↥(Icc (0 : ℝ) 6)

def clip (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clip_nonneg (x : ℝ) : 0 ≤ clip x := le_max_left _ _
theorem clip_le_one (x : ℝ) : clip x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)
@[fun_prop] theorem clip_continuous : Continuous clip := continuous_const.max (continuous_const.min continuous_id)

theorem clip_zero {x : ℝ} (h : x ≤ 0) : clip x = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

theorem clip_one {x : ℝ} (h : 1 ≤ x) : clip x = 1 := by
  simp [clip,min_eq_left h]

theorem clip_self {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) : clip x = x := by
  simp [clip,min_eq_right h',max_eq_right h]

/-- Linear scale of the actual untwisted central paths, with constant collars. -/
def baseScale (z : ℝ) : ℝ := 69+19*clip ((z-1)/4)

theorem baseScale_continuous : Continuous baseScale := by
  unfold baseScale
  fun_prop

theorem baseScale_pos (z : ℝ) : 0 < baseScale z := by
  unfold baseScale
  linarith [clip_nonneg ((z-1)/4)]

theorem baseScale_left {z : ℝ} (h : z ≤ 1) : baseScale z = 69 := by
  rw [baseScale,clip_zero (by linarith : (z-1)/4 ≤ 0)]
  ring

theorem baseScale_right {z : ℝ} (h : 5 ≤ z) : baseScale z = 88 := by
  rw [baseScale,clip_one (by linarith : 1 ≤ (z-1)/4)]
  ring

theorem baseScale_middle {z : ℝ} (h : 1 ≤ z) (h' : z ≤ 5) :
    baseScale z = 69+19*((z-1)/4) := by
  rw [baseScale,clip_self (by linarith : 0 ≤ (z-1)/4) (by linarith)]

/-- The actual PL coefficient follows the five vertices
    69, 81i, -71, -76i, 88, in four successive quarter sectors. -/
def coeff (z : ℝ) : ℂ :=
  ⟨69-69*clip (z-1)-71*clip (z-2)+71*clip (z-3)+88*clip (z-4),
    81*clip (z-1)-81*clip (z-2)-76*clip (z-3)+76*clip (z-4)⟩

theorem coeff_continuous : Continuous coeff := by
  have he (r i : ℝ) : (⟨r,i⟩ : ℂ) = (r : ℂ)+(i : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  unfold coeff
  simp only [he]
  fun_prop

theorem coeff_left {z : ℝ} (h : z ≤ 1) : coeff z = 69 := by
  have h1 := clip_zero (show z-1 ≤ 0 by linarith)
  have h2 := clip_zero (show z-2 ≤ 0 by linarith)
  have h3 := clip_zero (show z-3 ≤ 0 by linarith)
  have h4 := clip_zero (show z-4 ≤ 0 by linarith)
  apply Complex.ext <;> norm_num [coeff,h1,h2,h3,h4]

theorem coeff_right {z : ℝ} (h : 5 ≤ z) : coeff z = 88 := by
  have h1 := clip_one (show 1 ≤ z-1 by linarith)
  have h2 := clip_one (show 1 ≤ z-2 by linarith)
  have h3 := clip_one (show 1 ≤ z-3 by linarith)
  have h4 := clip_one (show 1 ≤ z-4 by linarith)
  apply Complex.ext <;> norm_num [coeff,h1,h2,h3,h4]

theorem coeff_first {z : ℝ} (h : 1 ≤ z) (h' : z ≤ 2) :
    coeff z = ⟨69*(2-z),81*(z-1)⟩ := by
  have h1 := clip_self (show 0 ≤ z-1 by linarith) (show z-1 ≤ 1 by linarith)
  have h2 := clip_zero (show z-2 ≤ 0 by linarith)
  have h3 := clip_zero (show z-3 ≤ 0 by linarith)
  have h4 := clip_zero (show z-4 ≤ 0 by linarith)
  apply Complex.ext <;> simp [coeff,h1,h2,h3,h4] <;> ring

theorem coeff_second {z : ℝ} (h : 2 ≤ z) (h' : z ≤ 3) :
    coeff z = ⟨-71*(z-2),81*(3-z)⟩ := by
  have h1 := clip_one (show 1 ≤ z-1 by linarith)
  have h2 := clip_self (show 0 ≤ z-2 by linarith) (show z-2 ≤ 1 by linarith)
  have h3 := clip_zero (show z-3 ≤ 0 by linarith)
  have h4 := clip_zero (show z-4 ≤ 0 by linarith)
  apply Complex.ext <;> simp [coeff,h1,h2,h3,h4] <;> ring

theorem coeff_third {z : ℝ} (h : 3 ≤ z) (h' : z ≤ 4) :
    coeff z = ⟨-71*(4-z),-76*(z-3)⟩ := by
  have h1 := clip_one (show 1 ≤ z-1 by linarith)
  have h2 := clip_one (show 1 ≤ z-2 by linarith)
  have h3 := clip_self (show 0 ≤ z-3 by linarith) (show z-3 ≤ 1 by linarith)
  have h4 := clip_zero (show z-4 ≤ 0 by linarith)
  apply Complex.ext <;> simp [coeff,h1,h2,h3,h4] <;> ring

theorem coeff_fourth {z : ℝ} (h : 4 ≤ z) (h' : z ≤ 5) :
    coeff z = ⟨88*(z-4),-76*(5-z)⟩ := by
  have h1 := clip_one (show 1 ≤ z-1 by linarith)
  have h2 := clip_one (show 1 ≤ z-2 by linarith)
  have h3 := clip_one (show 1 ≤ z-3 by linarith)
  have h4 := clip_self (show 0 ≤ z-4 by linarith) (show z-4 ≤ 1 by linarith)
  apply Complex.ext <;> simp [coeff,h1,h2,h3,h4] <;> ring

theorem coeff_nonzero (z : ℝ) : coeff z ≠ 0 := by
  intro he
  by_cases h1 : z ≤ 1
  · rw [coeff_left h1] at he
    norm_num at he
  by_cases h2 : z ≤ 2
  · rw [coeff_first (le_of_not_ge h1) h2] at he
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    norm_num at hr hi
    linarith
  by_cases h3 : z ≤ 3
  · rw [coeff_second (le_of_not_ge h2) h3] at he
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    norm_num at hr hi
    linarith
  by_cases h4 : z ≤ 4
  · rw [coeff_third (le_of_not_ge h3) h4] at he
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    norm_num at hr hi
    linarith
  by_cases h5 : z ≤ 5
  · rw [coeff_fourth (le_of_not_ge h4) h5] at he
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    norm_num at hr hi
    linarith
  · rw [coeff_right (le_of_not_ge h5)] at he
    norm_num at he

def baseCoeff (z : ℝ) : ℂ := (baseScale z : ℂ)
theorem baseCoeff_continuous : Continuous baseCoeff :=
  Complex.continuous_ofReal.comp baseScale_continuous
theorem baseCoeff_nonzero (z : ℝ) : baseCoeff z ≠ 0 := by
  simpa [baseCoeff] using (baseScale_pos z).ne'
theorem baseCoeff_left {z : ℝ} (h : z ≤ 1) : baseCoeff z = 69 := by
  simp [baseCoeff,baseScale_left h]
theorem baseCoeff_right {z : ℝ} (h : 5 ≤ z) : baseCoeff z = 88 := by
  simp [baseCoeff,baseScale_right h]

def factor (z : ℝ) : ℂ := coeff z / baseCoeff z
theorem factor_nonzero (z : ℝ) : factor z ≠ 0 :=
  div_ne_zero (coeff_nonzero z) (baseCoeff_nonzero z)
theorem factor_continuous : Continuous factor :=
  coeff_continuous.div baseCoeff_continuous baseCoeff_nonzero

theorem factor_left {z : ℝ} (h : z ≤ 1) : factor z = 1 := by
  rw [factor,coeff_left h,baseCoeff_left h]
  norm_num
theorem factor_right {z : ℝ} (h : 5 ≤ z) : factor z = 1 := by
  rw [factor,coeff_right h,baseCoeff_right h]
  norm_num

/-- A fibrewise multiplication by a continuous, nowhere-zero complex
    factor is an actual ambient homeomorphism, with explicit inverse. -/
def fibreHomeo (c : ℝ → ℂ) (hc : Continuous c) (hn : ∀ z, c z ≠ 0) :
    Space ≃ₜ Space where
  toFun := fun x => (c x.2*x.1,x.2)
  invFun := fun x => (x.1/c x.2,x.2)
  left_inv := by
    intro x
    apply Prod.ext
    · change c x.2*x.1 / c x.2 = x.1
      field_simp [hn x.2]
    · rfl
  right_inv := by
    intro x
    apply Prod.ext
    · change c x.2*(x.1/c x.2) = x.1
      field_simp [hn x.2]
    · rfl
  continuous_toFun := ((hc.comp continuous_snd).mul continuous_fst).prodMk continuous_snd
  continuous_invFun := (continuous_fst.div (hc.comp continuous_snd) (fun x => hn x.2)).prodMk
    continuous_snd

def diskMultiplier : Space ≃ₜ Space := fibreHomeo factor factor_continuous factor_nonzero

theorem diskMultiplier_fixed (x : Space) (h : x.2 ≤ 1 ∨ 5 ≤ x.2) :
    diskMultiplier x = x := by
  change (factor x.2*x.1,x.2) = x
  rcases h with h | h
  · rw [factor_left h,one_mul]
  · rw [factor_right h,one_mul]

/-! The spatial strands use the actual endpoints in the original checker. -/

def complexXY (p : DiskProjection.XY) : ℂ := ⟨p.1,p.2⟩
def leftEnd (i : Strand) : ℂ := complexXY (endpoints.get i).1
def rightEnd (i : Strand) : ℂ := complexXY (endpoints.get i).2.1
def direction (i : Strand) : ℂ := complexXY (endpoints.get i).2.2

def mix (a b : ℂ) (t : ℝ) : ℂ := ((1-t : ℝ) : ℂ)*a+(t : ℂ)*b

/-- A continuous height parametrization of the entire polygonal path,
    with both collars and the shared central complex coefficient. -/
def curveXY (c : ℝ → ℂ) (i : Strand) (z : ℝ) : ℂ :=
  mix (leftEnd i) (69*direction i) (clip z) +
    (c z-69)*direction i + (clip (z-5) : ℂ)*(rightEnd i-88*direction i)

def curve (c : ℝ → ℂ) (i : Strand) (z : ℝ) : Space := (curveXY c i z,z)
def baseArc := curve baseCoeff
def twistArc := curve coeff

theorem curve_continuous (c : ℝ → ℂ) (hc : Continuous c) (i : Strand) :
    Continuous (curve c i) := by
  unfold curve curveXY mix
  fun_prop

theorem curve_left (c : ℝ → ℂ) (i : Strand) {z : ℝ} (h : z ≤ 1)
    (hc : c z = 69) :
    curveXY c i z = mix (leftEnd i) (69*direction i) (clip z) := by
  simp [curveXY,hc,clip_zero (show z-5 ≤ 0 by linarith)]

theorem curve_right (c : ℝ → ℂ) (i : Strand) {z : ℝ} (h : 5 ≤ z)
    (hc : c z = 88) :
    curveXY c i z = mix (88*direction i) (rightEnd i) (clip (z-5)) := by
  simp [curveXY,mix,hc,clip_one (show 1 ≤ z by linarith)]
  ring

theorem curve_middle (c : ℝ → ℂ) (i : Strand) {z : ℝ}
    (h : 1 ≤ z) (h' : z ≤ 5) : curveXY c i z = c z*direction i := by
  simp [curveXY,mix,clip_one h,clip_zero (show z-5 ≤ 0 by linarith)]
  ring

theorem arcs_transport (i : Strand) (z : ℝ) :
    diskMultiplier (baseArc i z) = twistArc i z := by
  change (factor z*curveXY baseCoeff i z,z) = (curveXY coeff i z,z)
  apply Prod.ext
  · change factor z*curveXY baseCoeff i z = curveXY coeff i z
    by_cases h : z ≤ 1
    · rw [factor_left h,one_mul,curve_left _ _ h (baseCoeff_left h),
        curve_left _ _ h (coeff_left h)]
    by_cases h' : 5 ≤ z
    · rw [factor_right h',one_mul,curve_right _ _ h' (baseCoeff_right h'),
        curve_right _ _ h' (coeff_right h')]
    rw [curve_middle _ _ (le_of_not_ge h) (le_of_not_ge h'),
      curve_middle _ _ (le_of_not_ge h) (le_of_not_ge h'),factor]
    field_simp [baseCoeff_nonzero z] <;> ring
  · rfl

/-! Exact identification with the source's polygonal paths. -/
def point (p : DiskProjection.Point) : Space := (complexXY p.xy,p.z)

def segment (a b : Space) (t : ℝ) : Space :=
  (mix a.1 b.1 t,(1-t)*a.2+t*b.2)

theorem base_vertices (i : Strand) :
    (basePaths.get i).map point =
      [(leftEnd i,0),(69*direction i,1),(88*direction i,5),(rightEnd i,6)] := by
  fin_cases i <;> norm_num [basePaths,point,leftEnd,rightEnd,direction,endpoints,
    complexXY,DiskProjection.scale] <;>
    norm_num [Complex.ext_iff,Complex.mul_re,Complex.mul_im]

theorem twist_vertices (i : Strand) :
    (twistedPaths.get i).map point =
      [(leftEnd i,0),(69*direction i,1),(81*Complex.I*direction i,2),
       (-71*direction i,3),(-76*Complex.I*direction i,4),(88*direction i,5),
       (rightEnd i,6)] := by
  have hr : List.range 5 = [0,1,2,3,4] := rfl
  fin_cases i <;> norm_num [twistedPaths,point,leftEnd,rightEnd,direction,endpoints,
    complexXY,DiskProjection.scale,quarterTurn,scales,hr,Function.comp_def] <;>
    norm_num [Complex.ext_iff,Complex.mul_re,Complex.mul_im]

theorem left_segment (c : ℝ → ℂ) (i : Strand) (t : ℝ)
    (h : 0 ≤ t) (h' : t ≤ 1) (hc : c t = 69) :
    curve c i t = segment (leftEnd i,0) (69*direction i,1) t := by
  unfold curve segment
  rw [curve_left _ _ h' hc,clip_self h h']
  simp

theorem right_segment (c : ℝ → ℂ) (i : Strand) (t : ℝ)
    (h : 0 ≤ t) (h' : t ≤ 1) (hc : c (5+t) = 88) :
    curve c i (5+t) = segment (88*direction i,5) (rightEnd i,6) t := by
  unfold curve segment
  rw [curve_right _ _ (by linarith) hc]
  have e : 5+t-5 = t := by ring
  rw [e,clip_self h h']
  simp
  ring

theorem base_middle_segment (i : Strand) (t : ℝ) (h : 0 ≤ t) (h' : t ≤ 1) :
    baseArc i (1+4*t) = segment (69*direction i,1) (88*direction i,5) t := by
  unfold baseArc curve segment
  rw [curve_middle _ _ (by linarith) (by linarith)]
  rw [baseCoeff,baseScale_middle (by linarith) (by linarith)]
  apply Prod.ext
  · simp [mix]
    push_cast
    ring
  · ring

theorem twist_middle_segments (i : Strand) (t : ℝ) (h : 0 ≤ t) (h' : t ≤ 1) :
    twistArc i (1+t) = segment (69*direction i,1) (81*Complex.I*direction i,2) t ∧
    twistArc i (2+t) = segment (81*Complex.I*direction i,2) (-71*direction i,3) t ∧
    twistArc i (3+t) = segment (-71*direction i,3) (-76*Complex.I*direction i,4) t ∧
    twistArc i (4+t) = segment (-76*Complex.I*direction i,4) (88*direction i,5) t := by
  unfold twistArc curve segment
  constructor
  · rw [curve_middle _ _ (by linarith) (by linarith),coeff_first (by linarith) (by linarith)]
    apply Prod.ext
    · apply Complex.ext <;> simp [mix,Complex.mul_re,Complex.mul_im] <;> ring
    · ring
  constructor
  · rw [curve_middle _ _ (by linarith) (by linarith),coeff_second (by linarith) (by linarith)]
    apply Prod.ext
    · apply Complex.ext <;> simp [mix,Complex.mul_re,Complex.mul_im] <;> ring
    · ring
  constructor
  · rw [curve_middle _ _ (by linarith) (by linarith),coeff_third (by linarith) (by linarith)]
    apply Prod.ext
    · apply Complex.ext <;> simp [mix,Complex.mul_re,Complex.mul_im] <;> ring
    · ring
  · rw [curve_middle _ _ (by linarith) (by linarith),coeff_fourth (by linarith) (by linarith)]
    apply Prod.ext
    · apply Complex.ext <;> simp [mix,Complex.mul_re,Complex.mul_im] <;> ring
    · ring

/-! Separation of the three spatial paths for all real heights. -/
def detC (a b : ℂ) : ℝ := a.re*b.im-a.im*b.re

theorem mix_separated (a b c d : ℂ) (t : ℝ)
    (h : detC (a-c) (b-d) ≠ 0) : mix a b t ≠ mix c d t := by
  intro he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [mix,Complex.mul_re,Complex.mul_im] at hr hi
  have h1 : (1-t)*detC (a-c) (b-d) = 0 := by
    simp only [detC,Complex.sub_re,Complex.sub_im]
    linear_combination (b.im-d.im)*hr-(b.re-d.re)*hi
  have h2 : t*detC (a-c) (b-d) = 0 := by
    simp only [detC,Complex.sub_re,Complex.sub_im]
    linear_combination (a.re-c.re)*hi-(a.im-c.im)*hr
  exact h (by linear_combination h1+h2)

theorem left_det (i j : Strand) (h : i ≠ j) :
    detC (leftEnd i-leftEnd j) (69*direction i-69*direction j) ≠ 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [detC,leftEnd,direction,complexXY,endpoints] at h ⊢

theorem right_det (i j : Strand) (h : i ≠ j) :
    detC (88*direction i-88*direction j) (rightEnd i-rightEnd j) ≠ 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [detC,rightEnd,direction,complexXY,endpoints] at h ⊢

theorem direction_injective : Function.Injective direction := by
  intro i j h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  fin_cases i <;> fin_cases j <;> norm_num [direction,complexXY,endpoints] at hr hi ⊢

theorem baseXY_separated (i j : Strand) (h : i ≠ j) (z : ℝ) :
    curveXY baseCoeff i z ≠ curveXY baseCoeff j z := by
  by_cases h1 : z ≤ 1
  · rw [curve_left _ _ h1 (baseCoeff_left h1),curve_left _ _ h1 (baseCoeff_left h1)]
    exact mix_separated _ _ _ _ _ (left_det i j h)
  by_cases h5 : 5 ≤ z
  · rw [curve_right _ _ h5 (baseCoeff_right h5),curve_right _ _ h5 (baseCoeff_right h5)]
    exact mix_separated _ _ _ _ _ (right_det i j h)
  rw [curve_middle _ _ (le_of_not_ge h1) (le_of_not_ge h5),
    curve_middle _ _ (le_of_not_ge h1) (le_of_not_ge h5)]
  intro he
  exact h (direction_injective (mul_left_cancel₀ (baseCoeff_nonzero z) he))

def baseSystem (x : Strand × Height) : Space := baseArc x.1 x.2.val
def twistSystem (x : Strand × Height) : Space := twistArc x.1 x.2.val

theorem baseSystem_injective : Function.Injective baseSystem := by
  rintro ⟨i,z⟩ ⟨j,w⟩ he
  have hz : z = w := Subtype.ext (congrArg Prod.snd he)
  subst w
  have hij : i = j := by
    by_contra hn
    exact baseXY_separated i j hn z.val (congrArg Prod.fst he)
  subst j
  rfl

theorem twistSystem_transport (x : Strand × Height) : diskMultiplier (baseSystem x) = twistSystem x :=
  arcs_transport x.1 x.2.val

theorem twistSystem_injective : Function.Injective twistSystem := by
  intro x y he
  apply baseSystem_injective
  apply diskMultiplier.injective
  simpa only [twistSystem_transport] using he

theorem continuous_baseSystem : Continuous baseSystem := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  exact (curve_continuous baseCoeff baseCoeff_continuous i).comp continuous_subtype_val

theorem continuous_twistSystem : Continuous twistSystem := by
  have h := diskMultiplier.continuous.comp continuous_baseSystem
  simpa only [Function.comp_def,twistSystem_transport] using h

/-- Both systems are actual disjoint unions of three embedded intervals. -/
def systemImage (f : Strand × Height → Space) (hc : Continuous f) (hi : Function.Injective f) :
    (Strand × Height) ≃ₜ ↥(range f) := by
  let g : Strand × Height → ↥(range f) := fun x => ⟨f x,⟨x,rfl⟩⟩
  have hg : Continuous g := hc.subtype_mk _
  exact (Equiv.ofBijective g
    ⟨fun _ _ h => hi (congrArg Subtype.val h),by
      intro y
      obtain ⟨x,hx⟩ := y.property
      exact ⟨x,Subtype.ext hx⟩⟩).toHomeomorphOfContinuousClosed hg hg.isClosedMap

def baseEmbedding := systemImage baseSystem continuous_baseSystem baseSystem_injective
def twistEmbedding := systemImage twistSystem continuous_twistSystem twistSystem_injective

#print axioms coeff_nonzero
#print axioms diskMultiplier
#print axioms diskMultiplier_fixed
#print axioms arcs_transport
#print axioms base_vertices
#print axioms twist_vertices
#print axioms left_segment
#print axioms right_segment
#print axioms base_middle_segment
#print axioms twist_middle_segments
#print axioms baseSystem_injective
#print axioms twistSystem_injective
#print axioms baseEmbedding
#print axioms twistEmbedding

end KnotGeometry.DiskTwistRealization
