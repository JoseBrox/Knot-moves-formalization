import KnotGeometry.StraightenedRegions
import KnotGeometry.Figure2Realizations

/-!
Explicit ambient coordinates carrying the actual red graph disk of
panel C to the round unit disk. The square-to-round map is a radial
homeomorphism of the whole plane, including its center. The previous
straightening is applied to the entire source, not only to the
marked passages. This is a topological coordinate construction;
no smoothness of the original piecewise-linear embedding is claimed.
-/
noncomputable section
namespace KnotGeometry.RedRoundCoordinates
open Set PolygonRealization GraphDisks PanelDisks Figure2Realizations
open CollarStraightening StraightenedRegions

def squareRadius (z : ℂ) : ℝ := max |z.re| |z.im|

theorem squareRadius_nonneg (z : ℂ) : 0 ≤ squareRadius z :=
  (abs_nonneg z.re).trans (le_max_left _ _)

theorem squareRadius_le_norm (z : ℂ) : squareRadius z ≤ ‖z‖ :=
  max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)

theorem norm_le_squareRadius (z : ℂ) : ‖z‖ ≤ 2*squareRadius z := by
  have h := Complex.norm_le_abs_re_add_abs_im z
  have h₁ : |z.re| ≤ squareRadius z := le_max_left _ _
  have h₂ : |z.im| ≤ squareRadius z := le_max_right _ _
  linarith

theorem squareRadius_pos {z : ℂ} (h : z ≠ 0) : 0 < squareRadius z := by
  have h₁ := norm_le_squareRadius z
  have h₂ := norm_pos_iff.mpr h
  linarith

theorem squareRadius_zero : squareRadius 0 = 0 := by simp [squareRadius]

theorem squareRadius_smul (t : ℝ) (z : ℂ) (ht : 0 ≤ t) :
    squareRadius (t • z) = t*squareRadius z := by
  simp only [squareRadius,Complex.smul_re,Complex.smul_im,smul_eq_mul,
    abs_mul,abs_of_nonneg ht]
  rcases le_total |z.re| |z.im| with h | h
  · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h ht)]
  · rw [max_eq_left h,max_eq_left (mul_le_mul_of_nonneg_left h ht)]

theorem squareRadius_continuous : Continuous squareRadius :=
  Complex.continuous_re.abs.max Complex.continuous_im.abs

def roundComplex (z : ℂ) : ℂ := (squareRadius z/‖z‖) • z
def squareComplex (z : ℂ) : ℂ := (‖z‖/squareRadius z) • z

@[simp] theorem round_zero : roundComplex 0 = 0 := by simp [roundComplex]
@[simp] theorem square_zero : squareComplex 0 = 0 := by simp [squareComplex]

theorem norm_round (z : ℂ) : ‖roundComplex z‖ = squareRadius z := by
  by_cases h : z=0
  · simp [h,squareRadius_zero]
  · have ht := div_nonneg (squareRadius_nonneg z) (norm_nonneg z)
    rw [roundComplex,norm_smul,Real.norm_of_nonneg ht,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

theorem radius_square (z : ℂ) : squareRadius (squareComplex z) = ‖z‖ := by
  by_cases h : z=0
  · simp [h,squareRadius_zero]
  · rw [squareComplex,squareRadius_smul _ _ (div_nonneg (norm_nonneg _) (squareRadius_nonneg _)),
      div_mul_cancel₀ _ (squareRadius_pos h).ne']

theorem round_square (z : ℂ) : roundComplex (squareComplex z) = z := by
  by_cases h : z=0
  · simp [h]
  have hn := (norm_pos_iff.mpr h).ne'
  have hr := (squareRadius_pos h).ne'
  have he : ‖squareComplex z‖ = ‖z‖/squareRadius z*‖z‖ := by
    rw [squareComplex,norm_smul,Real.norm_of_nonneg
      (div_nonneg (norm_nonneg _) (squareRadius_nonneg _))]
  unfold roundComplex
  rw [radius_square,he,squareComplex,smul_smul]
  have hk : ‖z‖/(‖z‖/squareRadius z*‖z‖)*(‖z‖/squareRadius z) = 1 := by
    field_simp [hn,hr] <;> ring
  rw [hk,one_smul]

theorem square_round (z : ℂ) : squareComplex (roundComplex z) = z := by
  by_cases h : z=0
  · simp [h]
  have hn := (norm_pos_iff.mpr h).ne'
  have hr := (squareRadius_pos h).ne'
  have he : squareRadius (roundComplex z) = squareRadius z/‖z‖*squareRadius z := by
    rw [roundComplex,squareRadius_smul _ _ (div_nonneg (squareRadius_nonneg _) (norm_nonneg _))]
  unfold squareComplex
  rw [norm_round,he,roundComplex,smul_smul]
  have hk : squareRadius z/(squareRadius z/‖z‖*squareRadius z)*(squareRadius z/‖z‖) = 1 := by
    field_simp [hn,hr] <;> ring
  rw [hk,one_smul]

theorem round_continuous : Continuous roundComplex := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : z=0
  · subst z
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε,hε,?_⟩
    intro x hx
    rw [round_zero,dist_zero_right,norm_round]
    rw [dist_zero_right] at hx
    exact (squareRadius_le_norm x).trans_lt hx
  · exact (squareRadius_continuous.continuousAt.div continuous_norm.continuousAt
      (norm_ne_zero_iff.mpr h)).smul continuous_id.continuousAt

theorem square_continuous : Continuous squareComplex := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : z=0
  · subst z
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε/2,by positivity,?_⟩
    intro x hx
    rw [square_zero,dist_zero_right]
    rw [dist_zero_right] at hx
    have hh := norm_le_squareRadius (squareComplex x)
    rw [radius_square] at hh
    linarith
  · exact (continuous_norm.continuousAt.div squareRadius_continuous.continuousAt
      (squareRadius_pos h).ne').smul continuous_id.continuousAt

def roundHomeo : ℂ ≃ₜ ℂ where
  toFun := roundComplex
  invFun := squareComplex
  left_inv := square_round
  right_inv := round_square
  continuous_toFun := round_continuous
  continuous_invFun := square_continuous

abbrev Space := ℂ × ℝ

/-- Normalize the actual [30,80] × [100,120] rectangle and the
    half-width 1/10 collar. -/
def affineChart : R3 ≃ₜ Space where
  toFun p := (((p.1-55)/25 : ℝ) + (((p.2.1-110)/10 : ℝ) : ℂ)*Complex.I,
    10*p.2.2)
  invFun p := (55+25*p.1.re,110+10*p.1.im,p.2/10)
  left_inv := by
    rintro ⟨x,y,s⟩
    apply Prod.ext
    · simp [Complex.add_re,Complex.mul_re]; ring
    · apply Prod.ext
      · simp [Complex.add_im,Complex.mul_im]; ring
      · simp
  right_inv := by
    rintro ⟨z,s⟩
    apply Prod.ext
    · apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring
    · simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def rounded : R3 ≃ₜ Space :=
  affineChart.trans (roundHomeo.prodCongr (Homeomorph.refl ℝ))

theorem rounded_height (p : R3) : (rounded p).2 = 10*p.2.2 := rfl

theorem rounded_radius (p : R3) :
    ‖(rounded p).1‖ = max |(p.1-55)/25| |(p.2.1-110)/10| := by
  change ‖roundComplex (affineChart p).1‖ = _
  rw [norm_round]
  simp [squareRadius,affineChart,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]

theorem rounded_inside (p : R3) : ‖(rounded p).1‖ ≤ 1 ↔ gridC.insideR p := by
  rw [rounded_radius]
  simp only [max_le_iff,abs_le]
  norm_num [Rectangle.insideR,gridC]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem rounded_inner (p : R3) : ‖(rounded p).1‖ < 1 ↔ gridC.innerR p := by
  rw [rounded_radius]
  simp only [max_lt_iff,abs_lt]
  norm_num [Rectangle.innerR,gridC]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem rounded_boundary (p : R3) :
    ‖(rounded p).1‖ = 1 ↔ gridC.insideR p ∧
      (p.1=(gridC.xmin : ℝ) ∨ p.1=(gridC.xmax : ℝ) ∨
        p.2.1=(gridC.ymin : ℝ) ∨ p.2.1=(gridC.ymax : ℝ)) := by
  have he : ‖(rounded p).1‖ = 1 ↔ gridC.insideR p ∧ ¬ gridC.innerR p := by
    rw [← rounded_inside,← rounded_inner]
    exact ⟨fun h => ⟨h.le,by rw [h]; exact lt_irrefl _⟩,
      fun h => le_antisymm h.1 (le_of_not_gt h.2)⟩
  rw [he]
  constructor
  · rintro ⟨hi,hn⟩
    refine ⟨hi,?_⟩
    by_contra hb
    push_neg at hb
    exact hn ⟨lt_of_le_of_ne hi.1 hb.1.symm,lt_of_le_of_ne hi.2.1 hb.2.1,
      lt_of_le_of_ne hi.2.2.1 hb.2.2.1.symm,lt_of_le_of_ne hi.2.2.2 hb.2.2.2⟩
  · rintro ⟨hi,hb⟩
    refine ⟨hi,?_⟩
    intro hn
    rcases hb with h | h | h | h
    · exact (ne_of_lt hn.1) h.symm
    · exact (ne_of_lt hn.2.1) h
    · exact (ne_of_lt hn.2.2.1) h.symm
    · exact (ne_of_lt hn.2.2.2) h

/-- Apply the exact source straightening before rounding. -/
def redChart : R3 ≃ₜ Space := chartC.trans rounded

theorem redChart_height (p : R3) : (redChart p).2 = 10*gridC.diffR p := by
  change (rounded (straightC (flatten gridC p))).2 = _
  rw [rounded_height,C_height]
  rfl

theorem redChart_inside (p : R3) : ‖(redChart p).1‖ ≤ 1 ↔ gridC.insideR p := by
  change ‖(rounded (straightC (flatten gridC p))).1‖ ≤ 1 ↔ _
  rw [rounded_inside,C_inside]
  rfl

theorem chartC_zero (p : R3) (h : gridC.diffR p=0) :
    chartC p = (p.1,p.2.1,0) := by
  change straightC (p.1,p.2.1,gridC.diffR p) = _
  rw [h,C_zero]

def roundDisk : Set Space := {p | ‖p.1‖ ≤ 1 ∧ p.2=0}
def roundCore : Set Space := {p | ‖p.1‖ = 1 ∧ p.2=0}

theorem actual_disk (p : R3) : redChart p ∈ roundDisk ↔ onDisk gridC p := by
  change (‖(redChart p).1‖ ≤ 1 ∧ (redChart p).2=0) ↔ _
  rw [redChart_inside,redChart_height]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁,by linarith⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁,by rw [h₂]; ring⟩

theorem actual_core (p : R3) : redChart p ∈ roundCore ↔ perimeter gridC p := by
  constructor
  · rintro ⟨hr,hs⟩
    rw [redChart_height] at hs
    have hz : gridC.diffR p=0 := by linarith
    change ‖(rounded (chartC p)).1‖=1 at hr
    rw [chartC_zero p hz,rounded_boundary] at hr
    exact ⟨⟨hr.1,hz⟩,hr.2⟩
  · rintro ⟨⟨hi,hz⟩,hb⟩
    constructor
    · change ‖(rounded (chartC p)).1‖=1
      rw [chartC_zero p hz,rounded_boundary]
      exact ⟨hi,hb⟩
    · rw [redChart_height,hz,mul_zero]

def redSource : Set R3 := {p | ∃ q : Parameter panelC, q.1.val=1 ∧ linkMap panelC q=p}

theorem red_source_image : redChart '' redSource = roundCore := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (actual_core q).mpr ((panelC_disk_boundary q).mpr hq)
  · intro hp
    refine ⟨redChart.symm p,?_,redChart.apply_symm_apply p⟩
    apply (panelC_disk_boundary _).mp
    apply (actual_core _).mp
    rwa [redChart.apply_symm_apply]

/-- Points of the original source are transported, including all
    complementary arcs; exactly the red component maps to the core. -/
theorem surviving_disjoint (p : Space) (hp : p ∈ redChart '' other panelC 1) :
    p ∉ roundCore := by
  rintro h
  obtain ⟨x,⟨q,hq,rfl⟩,rfl⟩ := hp
  have hr := (actual_core _).mp h
  obtain ⟨q',hq',he⟩ := (panelC_disk_boundary _).mp hr
  have he' := linkMap_injective panelC panelC_realized.good he
  subst q'
  exact hq hq'

def diskPoint : Fin 3 → ℂ :=
  ![(rounded (40,108,0)).1,(rounded (55,110,0)).1,(rounded (220/3,110,0)).1]

theorem diskPoint_inner (i : Fin 3) : ‖diskPoint i‖ < 1 := by
  fin_cases i
  · change ‖(rounded (40,108,0)).1‖ < 1
    rw [rounded_radius]
    norm_num [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/5), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/5), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 11/15)]
  · change ‖(rounded (55,110,0)).1‖ < 1
    rw [rounded_radius]
    norm_num [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/5), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/5), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 11/15)]
  · change ‖(rounded (220/3,110,0)).1‖ < 1
    rw [rounded_radius]
    norm_num [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/5), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/5), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 11/15)]

def roundPassages : Set Space :=
  {p | ∃ i : Fin 3, -(1:ℝ) ≤ p.2 ∧ p.2 ≤ 1 ∧ p.1=diskPoint i}

theorem round_marked_image : rounded '' markedC = roundPassages := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    rcases hq with (h | h) | h
    · obtain ⟨s,hs,ht,rfl⟩ := h
      refine ⟨0,?_,?_,rfl⟩ <;> rw [rounded_height] <;> linarith
    · obtain ⟨s,hs,ht,rfl⟩ := h
      refine ⟨1,?_,?_,rfl⟩ <;> rw [rounded_height] <;> linarith
    · obtain ⟨s,hs,ht,rfl⟩ := h
      refine ⟨2,?_,?_,rfl⟩ <;> rw [rounded_height] <;> linarith
  · rintro ⟨i,hs,ht,he⟩
    let s := p.2/10
    have hl : -(1/10 : ℝ) ≤ s := by unfold s; linarith
    have hu : s ≤ 1/10 := by unfold s; linarith
    fin_cases i
    · refine ⟨(40,108,s),Or.inl (Or.inl ⟨s,hl,hu,rfl⟩),?_⟩
      exact Prod.ext he.symm (by rw [rounded_height]; dsimp [s]; ring)
    · refine ⟨(55,110,s),Or.inl (Or.inr ⟨s,hl,hu,rfl⟩),?_⟩
      exact Prod.ext he.symm (by rw [rounded_height]; dsimp [s]; ring)
    · refine ⟨(220/3,110,s),Or.inr ⟨s,hl,hu,rfl⟩,?_⟩
      exact Prod.ext he.symm (by rw [rounded_height]; dsimp [s]; ring)

/-- Complete marked strands in the round collar, with the exact source
    remainder retained by the same coordinate map. -/
theorem round_relative :
    redChart '' other panelC 1 =
      roundPassages ∪ rounded '' remainder transportedC gridC := by
  calc
    redChart '' other panelC 1 = rounded '' transportedC := by
      rw [transportedC,Set.image_image]
      rfl
    _ = rounded '' (markedC ∪ remainder transportedC gridC) :=
      congrArg (fun s : Set R3 => rounded '' s) C_relative.1
    _ = _ := by rw [Set.image_union,round_marked_image]

#print axioms roundHomeo
#print axioms norm_round
#print axioms radius_square
#print axioms affineChart
#print axioms rounded_inside
#print axioms rounded_inner
#print axioms rounded_boundary
#print axioms redChart
#print axioms actual_disk
#print axioms actual_core
#print axioms red_source_image
#print axioms surviving_disjoint
#print axioms diskPoint_inner
#print axioms round_marked_image
#print axioms round_relative
end KnotGeometry.RedRoundCoordinates
