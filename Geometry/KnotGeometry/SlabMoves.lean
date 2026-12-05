import KnotGeometry.FramedFilling
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic

/-!
Explicit ambient extensions of two local geometric operations.

Vertical moves of a graph inside an isolated slab are realized by
fiberwise increasing piecewise-linear homeomorphisms, with explicit
inverses and fixed exterior. Smooth planar motions extend to genuine
smooth diffeomorphisms of three-space by a height cutoff. These are
geometric lemmas with local geometric hypotheses; we do not yet infer
those hypotheses from the Gauss-word detour checker.
-/

noncomputable section

open scoped ContDiff Manifold

namespace KnotGeometry.SlabMoves

abbrev Plane := ℝ × ℝ
abbrev Space := Plane × ℝ

/-- Tent with height one at a, zero outside [0,1]. -/
def tent (a z : ℝ) : ℝ := max 0 (min (z/a) ((1-z)/(1-a)))

def warp (a b z : ℝ) : ℝ := z+(b-a)*tent a z

theorem tent_below {a z : ℝ} (ha : 0 < a) (hz : z ≤ 0) : tent a z = 0 := by
  unfold tent
  exact max_eq_left ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg hz ha.le))

theorem tent_above {a z : ℝ} (ha : a < 1) (hz : 1 ≤ z) : tent a z = 0 := by
  unfold tent
  exact max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

theorem tent_lower {a z : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hz : 0 ≤ z) (hz' : z ≤ a) : tent a z = z/a := by
  have hc : z/a ≤ (1-z)/(1-a) := by
    apply (div_le_div_iff₀ ha (sub_pos.mpr ha')).2
    nlinarith
  simp [tent,min_eq_left hc,max_eq_right (div_nonneg hz ha.le)]

theorem tent_upper {a z : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hz : a ≤ z) (hz' : z ≤ 1) : tent a z = (1-z)/(1-a) := by
  have hc : (1-z)/(1-a) ≤ z/a := by
    apply (div_le_div_iff₀ (sub_pos.mpr ha') ha).2
    nlinarith
  have hn : 0 ≤ (1-z)/(1-a) := div_nonneg (sub_nonneg.mpr hz') (sub_nonneg.mpr ha'.le)
  simp [tent,min_eq_right hc,max_eq_right hn]

theorem warp_below {a b z : ℝ} (ha : 0 < a) (hz : z ≤ 0) :
    warp a b z = z := by simp [warp,tent_below ha hz]

theorem warp_above {a b z : ℝ} (ha : a < 1) (hz : 1 ≤ z) :
    warp a b z = z := by simp [warp,tent_above ha hz]

theorem warp_lower {a b z : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hz : 0 ≤ z) (hz' : z ≤ a) :
    warp a b z = b/a*z := by
  rw [warp,tent_lower ha ha' hz hz']
  field_simp [ha.ne']
  <;> ring

theorem warp_upper {a b z : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hz : a ≤ z) (hz' : z ≤ 1) :
    warp a b z = b+(1-b)*(z-a)/(1-a) := by
  rw [warp,tent_upper ha ha' hz hz']
  field_simp [(sub_pos.mpr ha').ne']
  <;> ring

theorem warp_at {a b : ℝ} (ha : 0 < a) (ha' : a < 1) : warp a b a = b := by
  rw [warp_lower ha ha' ha.le le_rfl]
  field_simp [ha.ne']

/-- The inverse of the explicitly constructed slab warp exchanges a,b. -/
theorem warp_inverse {a b : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) (z : ℝ) : warp b a (warp a b z) = z := by
  by_cases h₀ : z ≤ 0
  · rw [warp_below ha h₀,warp_below hb h₀]
  by_cases h₁ : 1 ≤ z
  · rw [warp_above ha' h₁,warp_above hb' h₁]
  have hz₀ : 0 ≤ z := le_of_lt (lt_of_not_ge h₀)
  have hz₁ : z ≤ 1 := le_of_lt (lt_of_not_ge h₁)
  by_cases hza : z ≤ a
  · rw [warp_lower ha ha' hz₀ hza]
    have hy₀ : 0 ≤ b/a*z := mul_nonneg (div_nonneg hb.le ha.le) hz₀
    have hy₁ : b/a*z ≤ b := by
      calc
        b/a*z ≤ b/a*a := mul_le_mul_of_nonneg_left hza (div_nonneg hb.le ha.le)
        _ = b := by field_simp [ha.ne']
    rw [warp_lower hb hb' hy₀ hy₁]
    field_simp [ha.ne',hb.ne'] <;> ring
  · have haz : a ≤ z := le_of_lt (lt_of_not_ge hza)
    have hda : 0 < 1-a := sub_pos.mpr ha'
    have hdb : 0 < 1-b := sub_pos.mpr hb'
    let y := b+(1-b)*(z-a)/(1-a)
    have hy₀ : b ≤ y := by
      dsimp [y]
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hdb.le (sub_nonneg.mpr haz)) hda.le)
    have hy₁ : y ≤ 1 := by
      have hh : (1-b)*(z-a)/(1-a) ≤ 1-b := by
        apply (div_le_iff₀ hda).2
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right hz₁ a) hdb.le
      dsimp [y]
      linarith
    rw [warp_upper ha ha' haz hz₁]
    change warp b a y = z
    rw [warp_upper hb hb' hy₀ hy₁]
    dsimp [y]
    field_simp [hda.ne',hdb.ne']
    <;> ring

/-- Variable source and target heights, lying strictly inside the slab.
    The entire map of actual three-space is continuous, invertible,
    and fixes every point outside the slab. -/
def vertical (a b : Plane → ℝ)
    (ha : Continuous a) (hb : Continuous b)
    (hₐ : ∀ p, 0 < a p ∧ a p < 1)
    (hᵦ : ∀ p, 0 < b p ∧ b p < 1) : Space ≃ₜ Space := by
  let f : Space → Space := fun x => (x.1,warp (a x.1) (b x.1) x.2)
  let g : Space → Space := fun x => (x.1,warp (b x.1) (a x.1) x.2)
  have hcont (u v : Plane → ℝ) (hu : Continuous u) (hv : Continuous v)
      (hp : ∀ p, 0 < u p ∧ u p < 1) :
      Continuous (fun x : Space => (x.1,warp (u x.1) (v x.1) x.2)) := by
    have hc := hu.comp (continuous_fst : Continuous (Prod.fst : Space → Plane))
    have hd := hv.comp (continuous_fst : Continuous (Prod.fst : Space → Plane))
    have h1 : Continuous (fun x : Space => x.2/u x.1) :=
      continuous_snd.div hc (fun x => (hp x.1).1.ne')
    have h2 : Continuous (fun x : Space => (1-x.2)/(1-u x.1)) :=
      (continuous_const.sub continuous_snd).div (continuous_const.sub hc)
        (fun x => (sub_pos.mpr (hp x.1).2).ne')
    exact continuous_fst.prodMk
      (continuous_snd.add ((hd.sub hc).mul (continuous_const.max (h1.min h2))))
  refine ⟨⟨f,g,?_,?_⟩,hcont a b ha hb hₐ,hcont b a hb ha hᵦ⟩
  · rintro ⟨p,z⟩
    exact Prod.ext rfl (warp_inverse (hₐ p).1 (hₐ p).2 (hᵦ p).1 (hᵦ p).2 z)
  · rintro ⟨p,z⟩
    exact Prod.ext rfl (warp_inverse (hᵦ p).1 (hᵦ p).2 (hₐ p).1 (hₐ p).2 z)

theorem vertical_graph (a b : Plane → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hₐ : ∀ p, 0 < a p ∧ a p < 1) (hᵦ : ∀ p, 0 < b p ∧ b p < 1) (p : Plane) :
    vertical a b ha hb hₐ hᵦ (p,a p) = (p,b p) :=
  Prod.ext rfl (warp_at (hₐ p).1 (hₐ p).2)

theorem vertical_fixed (a b : Plane → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hₐ : ∀ p, 0 < a p ∧ a p < 1) (hᵦ : ∀ p, 0 < b p ∧ b p < 1)
    (p : Plane) (z : ℝ) (hz : z ≤ 0 ∨ 1 ≤ z) :
    vertical a b ha hb hₐ hᵦ (p,z) = (p,z) := by
  change (p,warp (a p) (b p) z) = (p,z)
  refine Prod.ext rfl ?_
  rcases hz with h | h
  · exact warp_below (hₐ p).1 h
  · exact warp_above (hₐ p).2 h

/-! A planar motion with a jointly smooth inverse extends into an
    isolated three-dimensional slab. No ambient extension theorem is
    assumed. -/

structure PlanarMotion where
  forward : ℝ × Plane → Plane
  backward : ℝ × Plane → Plane
  inverse_left : ∀ t p, backward (t,forward (t,p)) = p
  inverse_right : ∀ t p, forward (t,backward (t,p)) = p
  smooth_forward : ContDiff ℝ ∞ forward
  smooth_backward : ContDiff ℝ ∞ backward
  start : ∀ p, forward (0,p) = p

def horizontal (M : PlanarMotion) (s : ℝ → ℝ) (hs : ContDiff ℝ ∞ s)
    (t : ℝ) : Space ≃ₘ[ℝ] Space where
  toEquiv := ⟨fun x => (M.forward (t*s x.2,x.1),x.2),
    fun x => (M.backward (t*s x.2,x.1),x.2),
    fun x => Prod.ext (M.inverse_left _ _) rfl,
    fun x => Prod.ext (M.inverse_right _ _) rfl⟩
  contMDiff_toFun :=
    ((M.smooth_forward.comp
      ((contDiff_const.mul (hs.comp contDiff_snd)).prodMk contDiff_fst)).prodMk
      contDiff_snd).contMDiff
  contMDiff_invFun :=
    ((M.smooth_backward.comp
      ((contDiff_const.mul (hs.comp contDiff_snd)).prodMk contDiff_fst)).prodMk
      contDiff_snd).contMDiff

theorem horizontal_start (M : PlanarMotion) (s : ℝ → ℝ) (hs : ContDiff ℝ ∞ s)
    (x : Space) : horizontal M s hs 0 x = x := by
  change (M.forward (0*s x.2,x.1),x.2) = x
  simp [M.start]

theorem horizontal_fixed (M : PlanarMotion) (s : ℝ → ℝ) (hs : ContDiff ℝ ∞ s)
    (t : ℝ) (x : Space) (h : s x.2 = 0) : horizontal M s hs t x = x := by
  change (M.forward (t*s x.2,x.1),x.2) = x
  simp [h,M.start]

theorem horizontal_slice (M : PlanarMotion) (s : ℝ → ℝ) (hs : ContDiff ℝ ∞ s)
    (t z : ℝ) (p : Plane) (h : s z = 1) :
    horizontal M s hs t (p,z) = (M.forward (t,p),z) := by
  change (M.forward (t*s z,p),z) = _
  simp [h]

theorem horizontal_joint (M : PlanarMotion) (s : ℝ → ℝ) (hs : ContDiff ℝ ∞ s) :
    Continuous (fun tx : ℝ × Space => horizontal M s hs tx.1 tx.2) := by
  change Continuous (fun tx : ℝ × Space =>
    (M.forward (tx.1*s tx.2.2,tx.2.1),tx.2.2))
  exact (M.smooth_forward.continuous.comp
    ((continuous_fst.mul (hs.continuous.comp (continuous_snd.comp continuous_snd))).prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)

/-- A concrete class of planar motions: graph shears by a smooth height
    difference. The inverse is the opposite shear. -/
def planarShear (d : ℝ → ℝ) (hd : ContDiff ℝ ∞ d) : PlanarMotion where
  forward := fun tp => (tp.2.1,tp.2.2+tp.1*d tp.2.1)
  backward := fun tp => (tp.2.1,tp.2.2-tp.1*d tp.2.1)
  inverse_left := by intro t p; simp
  inverse_right := by intro t p; simp
  smooth_forward := (contDiff_fst.comp contDiff_snd).prodMk
    ((contDiff_snd.comp contDiff_snd).add
      (contDiff_fst.mul (hd.comp (contDiff_fst.comp contDiff_snd))))
  smooth_backward := (contDiff_fst.comp contDiff_snd).prodMk
    ((contDiff_snd.comp contDiff_snd).sub
      (contDiff_fst.mul (hd.comp (contDiff_fst.comp contDiff_snd))))
  start := by intro p; simp

def slabCutoff (z : ℝ) : ℝ :=
  Real.smoothTransition (2*z)*Real.smoothTransition (2*(1-z))

theorem slabCutoff_smooth : ContDiff ℝ ∞ slabCutoff :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem slabCutoff_middle : slabCutoff (1/2) = 1 := by norm_num [slabCutoff]

theorem slabCutoff_outside {z : ℝ} (hz : z ≤ 0 ∨ 1 ≤ z) : slabCutoff z = 0 := by
  unfold slabCutoff
  rcases hz with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2*z ≤ 0)]
    simp
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2*(1-z) ≤ 0)]
    simp

/-- Move a graph vertically to the middle of the slab, perform a
    specified planar motion there, then restore the target graph height.
    This is an actual ambient homeomorphism of three-space. -/
def graphMotion (M : PlanarMotion) (a b : Plane → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hₐ : ∀ p, 0 < a p ∧ a p < 1) (hᵦ : ∀ p, 0 < b p ∧ b p < 1) :
    Space ≃ₜ Space :=
  let hc : ∀ _ : Plane, 0 < (1/2 : ℝ) ∧ (1/2 : ℝ) < 1 := by intro; norm_num
  (vertical a (fun _ => 1/2) ha continuous_const hₐ hc).trans
    ((horizontal M slabCutoff slabCutoff_smooth 1).toHomeomorph.trans
      (vertical (fun _ => 1/2) b continuous_const hb hc hᵦ))

theorem graphMotion_graph (M : PlanarMotion) (a b : Plane → ℝ) (ha : Continuous a)
    (hb : Continuous b) (hₐ : ∀ p, 0 < a p ∧ a p < 1) (hᵦ : ∀ p, 0 < b p ∧ b p < 1)
    (p : Plane) :
    graphMotion M a b ha hb hₐ hᵦ (p,a p) =
      (M.forward (1,p),b (M.forward (1,p))) := by
  simp only [graphMotion,Homeomorph.trans_apply]
  rw [vertical_graph]
  change vertical _ _ _ _ _ _ (horizontal M slabCutoff slabCutoff_smooth 1 (p,1/2)) = _
  rw [horizontal_slice M slabCutoff slabCutoff_smooth 1 (1/2) p slabCutoff_middle]
  exact vertical_graph _ _ _ _ _ _ _

theorem graphMotion_fixed (M : PlanarMotion) (a b : Plane → ℝ) (ha : Continuous a)
    (hb : Continuous b) (hₐ : ∀ p, 0 < a p ∧ a p < 1) (hᵦ : ∀ p, 0 < b p ∧ b p < 1)
    (p : Plane) (z : ℝ) (hz : z ≤ 0 ∨ 1 ≤ z) :
    graphMotion M a b ha hb hₐ hᵦ (p,z) = (p,z) := by
  simp only [graphMotion,Homeomorph.trans_apply]
  rw [vertical_fixed _ _ _ _ _ _ p z hz]
  change vertical _ _ _ _ _ _ (horizontal M slabCutoff slabCutoff_smooth 1 (p,z)) = _
  rw [horizontal_fixed M slabCutoff slabCutoff_smooth 1 (p,z) (slabCutoff_outside hz)]
  exact vertical_fixed _ _ _ _ _ _ p z hz

/-- The actual quotient surgery filling is preserved when the
    parametrized tubes are transported by this explicit graph motion.
    No numerical framing computation is asserted here. -/
def graphMotion_filling {ι : Type*} (L : FramedTubes Space ι)
    (M : PlanarMotion) (a b : Plane → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hₐ : ∀ p, 0 < a p ∧ a p < 1) (hᵦ : ∀ p, 0 < b p ∧ b p < 1) :
    FramedTubes.Filled L ≃ₜ FramedTubes.Filled (L.push (graphMotion M a b ha hb hₐ hᵦ)) :=
  L.filledPush (graphMotion M a b ha hb hₐ hᵦ)

#print axioms warp_inverse
#print axioms vertical
#print axioms vertical_graph
#print axioms vertical_fixed
#print axioms horizontal
#print axioms horizontal_joint
#print axioms horizontal_fixed
#print axioms graphMotion_graph
#print axioms graphMotion_fixed
#print axioms graphMotion_filling

end KnotGeometry.SlabMoves
