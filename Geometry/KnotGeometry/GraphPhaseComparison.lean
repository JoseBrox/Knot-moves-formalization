import KnotGeometry.GraphMeridian
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
Comparison of actual meridional maps with the verified localized graph
phase. Two non-antipodal circle-valued maps differ by a continuous real
argument, so their winding on every closed loop agrees. This is proved
using the principal argument off its cut, not an assumed homotopy
invariance of linking. The height-sign criterion below is tailored to
the explicit compactification coordinates.
-/
noncomputable section
namespace KnotGeometry.GraphPhaseComparison
open Set PolygonRealization GraphDisks PanelDisks Figure2Realizations
open GraphMeridian FramingWinding

theorem unitExp_im (a : ℝ) : (GraphMeridian.unitExp a : ℂ).im = Real.sin a := by
  change (Circle.exp a : ℂ).im = _
  rw [Circle.coe_exp,Complex.exp_mul_I]
  simp [Complex.add_im,Complex.mul_im,Complex.sin_ofReal_re]

def heightRatio (g : Rectangle) (p : R3) : ℝ :=
  10*p.2.2/GraphMeridian.denom g p

theorem ratio_abs_le (g : Rectangle) (p : FlatComplement g) :
    |heightRatio g p.val| ≤ 1 := by
  rw [heightRatio,abs_div,abs_of_pos (denom_pos g p)]
  exact (div_le_one (denom_pos g p)).mpr (le_max_right _ _)

theorem graph_arg_up (g : Rectangle) (p : FlatComplement g) (h : 0 ≤ p.val.2.2) :
    -2*Real.pi ≤ GraphMeridian.arg g p.val ∧ GraphMeridian.arg g p.val ≤ -Real.pi := by
  have hr := (abs_le.mp (ratio_abs_le g p)).2
  have hr₀ : 0 ≤ heightRatio g p.val :=
    div_nonneg (by positivity) (denom_pos g p).le
  have h₁ := mul_le_mul_of_nonneg_left hr Real.pi_pos.le
  have h₂ := mul_nonneg Real.pi_pos.le hr₀
  change -2*Real.pi ≤ -Real.pi*(1+heightRatio g p.val) ∧
    -Real.pi*(1+heightRatio g p.val) ≤ -Real.pi
  constructor <;> linarith

theorem graph_arg_down (g : Rectangle) (p : FlatComplement g) (h : p.val.2.2 ≤ 0) :
    -Real.pi ≤ GraphMeridian.arg g p.val ∧ GraphMeridian.arg g p.val ≤ 0 := by
  have hr := (abs_le.mp (ratio_abs_le g p)).1
  have hr₀ : heightRatio g p.val ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (denom_pos g p).le
  have h₁ := mul_le_mul_of_nonneg_left hr Real.pi_pos.le
  have h₂ := mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hr₀
  change -Real.pi ≤ -Real.pi*(1+heightRatio g p.val) ∧
    -Real.pi*(1+heightRatio g p.val) ≤ 0
  constructor <;> linarith

theorem flat_im_up (g : Rectangle) (p : FlatComplement g) (h : 0 ≤ p.val.2.2) :
    0 ≤ (flatPhase g p.val : ℂ).im := by
  unfold flatPhase
  by_cases hm : 0 ≤ margin g p.val
  · rw [if_pos hm,unitExp_im]
    have ha := graph_arg_up g p h
    rw [← Real.sin_add_two_pi (GraphMeridian.arg g p.val)]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ha.1]) (by linarith [ha.2])
  · rw [if_neg hm]
    norm_num

theorem flat_im_down (g : Rectangle) (p : FlatComplement g) (h : p.val.2.2 ≤ 0) :
    (flatPhase g p.val : ℂ).im ≤ 0 := by
  unfold flatPhase
  by_cases hm : 0 ≤ margin g p.val
  · rw [if_pos hm,unitExp_im]
    have ha := graph_arg_down g p h
    exact Real.sin_nonpos_of_nonnpos_of_neg_pi_le ha.2 ha.1
  · rw [if_neg hm]
    norm_num

theorem graph_im_up (g : Rectangle) (p : GraphComplement g) (h : 0 ≤ g.diffR p.val) :
    0 ≤ (graphPhase g p : ℂ).im :=
  flat_im_up g (flatPoint g p) h

theorem graph_im_down (g : Rectangle) (p : GraphComplement g) (h : g.diffR p.val ≤ 0) :
    (graphPhase g p : ℂ).im ≤ 0 :=
  flat_im_down g (flatPoint g p) h

/-- On the flattened central plane the phase is minus one in the disk
    interior and one outside. The boundary is not in the complement. -/
theorem graph_zero (g : Rectangle) (p : GraphComplement g) (h : g.diffR p.val=0) :
    (graphPhase g p : ℂ) = @ite ℂ (g.insideR p.val) (Classical.propDecidable _) (-1) 1 := by
  classical
  by_cases hi : g.insideR p.val
  · have hm : 0 ≤ margin g (flatten g p.val) := by
      rw [margin_flat,margin_nonneg]
      exact hi
    have hz : (flatten g p.val).2.2=0 := h
    unfold graphPhase flatPhase
    rw [if_pos hm,if_pos hi]
    have he : GraphMeridian.arg g (flatten g p.val) = -Real.pi := by
      simp [GraphMeridian.arg,hz]
    rw [he]
    change (Circle.exp (-Real.pi) : ℂ) = -1
    rw [Circle.coe_exp,Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
    norm_num
  · have hm : ¬ 0 ≤ margin g (flatten g p.val) := by
      rw [margin_flat,margin_nonneg]
      exact hi
    unfold graphPhase flatPhase
    rw [if_neg hm,if_neg hi]
    rfl

section Comparison
variable {X : Type*} [TopologicalSpace X]

/-- Two continuous circle-valued maps that never have opposite values
    differ by the exponential of a genuine continuous real function. -/
theorem continuous_phase_correction (F G : X → Circle)
    (hF : Continuous F) (hG : Continuous G)
    (hne : ∀ x, (F x : ℂ) ≠ -(G x : ℂ)) :
    ∃ a : X → ℝ, Continuous a ∧ ∀ x, F x = G x*GraphMeridian.unitExp (a x) := by
  let R : X → Circle := fun x => F x * (G x)⁻¹
  have hR : Continuous R := hF.mul hG.inv
  have hr (x : X) : (R x : ℂ) ≠ -1 := by
    intro he
    have hm : (R x : ℂ)*(G x : ℂ) = (F x : ℂ) := by
      rw [← Circle.coe_mul]
      change ((F x*(G x)⁻¹*G x : Circle):ℂ)=(F x : ℂ)
      rw [mul_assoc,inv_mul_cancel,mul_one]
    rw [he,neg_one_mul] at hm
    exact hne x hm.symm
  have hs (x : X) : (R x : ℂ) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff_arg.mpr
    refine ⟨?_,Circle.coe_ne_zero _⟩
    intro he
    have hh := Circle.exp_arg (R x)
    change Circle.exp (Complex.arg (R x : ℂ))=R x at hh
    rw [he] at hh
    have hv : (Circle.exp Real.pi : ℂ)=(R x : ℂ) :=
      congrArg (fun u : _root_.Circle => (u:ℂ)) hh
    rw [Circle.coe_exp,Complex.exp_pi_mul_I] at hv
    exact hr x hv.symm
  let a : X → ℝ := fun x => Complex.arg (R x : ℂ)
  have hc : Continuous a := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hc' : Continuous (fun x : X => (R x : ℂ)) :=
      continuous_subtype_val.comp hR
    change ContinuousAt (fun x : X => Complex.arg (R x : ℂ)) x
    exact ContinuousAt.comp' (f := fun y : X => (R y : ℂ)) (g := Complex.arg)
      (Complex.continuousAt_arg (hs x)) hc'.continuousAt
  refine ⟨a,hc,?_⟩
  intro x
  have he : GraphMeridian.unitExp (a x)=R x := Circle.exp_arg (R x)
  rw [he]
  change F x=G x*(F x*(G x)⁻¹)
  rw [← mul_assoc,mul_comm (G x) (F x),mul_assoc,mul_inv_cancel,mul_one]

theorem same_side_not_opposite (F G : X → Circle) (s : X → ℝ)
    (hup : ∀ x, 0<s x → 0<(F x : ℂ).im ∧ 0≤(G x : ℂ).im)
    (hdown : ∀ x, s x<0 → (F x : ℂ).im<0 ∧ (G x : ℂ).im≤0)
    (hzero : ∀ x, s x=0 → F x=G x) :
    ∀ x, (F x : ℂ) ≠ -(G x : ℂ) := by
  intro x he
  have him := congrArg Complex.im he
  simp only [Complex.neg_im] at him
  rcases lt_trichotomy (s x) 0 with h | h | h
  · obtain ⟨ha,hb⟩ := hdown x h
    linarith
  · rw [hzero x h] at he
    have hre := congrArg Complex.re he
    simp only [Complex.neg_re] at hre
    have hz : (G x : ℂ)=0 := by
      apply Complex.ext
      · change (G x : ℂ).re=0
        linarith
      · change (G x : ℂ).im=0
        have h' := congrArg Complex.im he
        simp only [Complex.neg_im] at h'
        linarith
    exact Circle.coe_ne_zero _ hz
  · obtain ⟨ha,hb⟩ := hup x h
    linarith
end Comparison

theorem blackCut_continuous : Continuous blackCut :=
  ((continuous_linkMap panelC).comp continuous_sigmaMk).subtype_mk _

theorem blackLoop_continuous : Continuous blackLoop := by
  unfold blackLoop
  exact (PolygonCycle.domainHomeo _).symm.continuous.comp
    (Circle.exp.continuous.comp (by fun_prop))

theorem blackLoop_closed : blackLoop 1 = blackLoop 0 := by
  simp [blackLoop,Circle.exp_two_pi]

/-- Any genuine meridional map with the correct upper/lower half-plane
    and central-plane values has the verified global degree on the
    actual source black component. The real phase correction is
    continuous on the whole complement, not just on the black loop. -/
theorem source_degree_comparison (E : GraphComplement gridC → Circle) (hE : Continuous E)
    (hup : ∀ p, 0<gridC.diffR p.val → 0<(E p : ℂ).im)
    (hdown : ∀ p, gridC.diffR p.val<0 → (E p : ℂ).im<0)
    (hzero : ∀ p, gridC.diffR p.val=0 → E p=graphPhase gridC p) :
    ∃ l : AngleLift (fun t => E (blackCut (blackLoop t))), increment l = -1 := by
  have hn := same_side_not_opposite E (graphPhase gridC) (fun p => gridC.diffR p.val)
    (fun p h => ⟨hup p h,graph_im_up gridC p h.le⟩)
    (fun p h => ⟨hdown p h,graph_im_down gridC p h.le⟩) hzero
  obtain ⟨a,ha,he⟩ := continuous_phase_correction E (graphPhase gridC) hE
    (graphPhase_continuous gridC) hn
  let l : AngleLift (fun t => E (blackCut (blackLoop t))) :=
    { angle := fun t => blackAngleLift.angle t + a (blackCut (blackLoop t))
      continuous_angle := blackAngleLift.continuous_angle.add
        ((ha.comp (blackCut_continuous.comp blackLoop_continuous)).continuousOn)
      covers := by
        intro t ht
        rw [Circle.exp_add,blackAngleLift.covers t ht]
        exact (he (blackCut (blackLoop t))).symm }
  refine ⟨l,?_⟩
  have hh : a (blackCut (blackLoop 1))=a (blackCut (blackLoop 0)) := by rw [blackLoop_closed]
  have hi : increment l=increment blackAngleLift := by
    unfold increment
    change (blackAngleLift.angle 1+a (blackCut (blackLoop 1))-
        (blackAngleLift.angle 0+a (blackCut (blackLoop 0))))/(2*Real.pi) = _
    rw [hh]
    congr 1
    ring
  exact hi.trans red_character_degree

#print axioms graph_arg_up
#print axioms graph_arg_down
#print axioms graph_im_up
#print axioms graph_im_down
#print axioms graph_zero
#print axioms continuous_phase_correction
#print axioms same_side_not_opposite
#print axioms source_degree_comparison
end KnotGeometry.GraphPhaseComparison
