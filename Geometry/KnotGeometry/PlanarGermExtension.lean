import KnotGeometry.BoxGermExtension
import KnotGeometry.PlateauPointTransport

/-! Relative extensions of planar coordinate germs. All motions below
are actual plane homeomorphisms fixed outside the open unit disk. -/
noncomputable section
namespace KnotGeometry.PlanarGermExtension
open Set DiskPointTransport
open FibreGermExtension BoxGermExtension
open scoped Topology
set_option maxHeartbeats 1500000

abbrev Square (b : ℝ) := Interval b × Interval b

def place {b : ℝ} (p : Square b) : ℂ := ⟨p.1.val,p.2.val⟩
def interior {b : ℝ} (p : Square b) : Prop := |p.1.val|<b ∧ |p.2.val|<b

theorem place_continuous (b : ℝ) : Continuous (place : Square b → ℂ) := by
  exact Complex.equivRealProdCLM.symm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))

theorem place_injective (b : ℝ) : Function.Injective (place : Square b → ℂ) := by
  intro p q h
  exact Prod.ext (Subtype.ext (congrArg Complex.re h)) (Subtype.ext (congrArg Complex.im h))

theorem place_open (b : ℝ) : IsOpen ((place : Square b → ℂ) '' {p | interior p}) := by
  have he : (place : Square b → ℂ) '' {p | interior p}={z : ℂ | |z.re|<b ∧ |z.im|<b} := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩; exact hp
    · intro hz
      exact ⟨(⟨z.re,abs_le.mp hz.1.le⟩,⟨z.im,abs_le.mp hz.2.le⟩),hz,Complex.ext rfl rfl⟩
  rw [he]
  exact (isOpen_lt Complex.continuous_re.abs continuous_const).inter (isOpen_lt Complex.continuous_im.abs continuous_const)

def chart (b : ℝ) : RelativeChartMotion.Chart (X := ℂ) (K := Square b) :=
  ⟨place,place_continuous b,place_injective b,{p | interior p},place_open b⟩

/-- A supported plane homeomorphism with an exact germ at zero. -/
def Realized (f : ℂ → ℂ) : Prop :=
  ∃ (H : ℂ ≃ₜ ℂ), Supported unitOpen H ∧ ∃ d : ℝ,0<d ∧ ∀ z,‖z‖<d → H z=f z

theorem realized_comp {f g : ℂ → ℂ} (hf : Realized f) (hg : Realized g)
    (hc : ContinuousAt f 0) (h0 : f 0=0) : Realized (g ∘ f) := by
  obtain ⟨F,hF,a,ha,hf'⟩ := hf
  obtain ⟨G,hG,b,hb,hg'⟩ := hg
  obtain ⟨d,hd,h⟩ := Metric.continuousAt_iff.mp hc b hb
  refine ⟨F.trans G,supported_trans hF hG,min a d,lt_min ha hd,?_⟩
  intro z hz
  change G (F z)=g (f z)
  rw [hf' z (hz.trans_le (min_le_left _ _))]
  apply hg'
  have he := h (show dist z 0<d by rw [dist_zero_right]; exact hz.trans_le (min_le_right _ _))
  rwa [h0,dist_zero_right] at he

/-- The extension is exact on a sufficiently small square and is the
identity outside the open unit disk. The active coordinate is the
imaginary coordinate; the real coordinate is a continuous parameter. -/
theorem fibre_im (f : ℝ × ℝ → ℝ) (hf : Continuous f) (h0 : f (0,0)=0)
    (η : ℝ) (hη : 0<η)
    (hm : ∀ x : ℝ, |x|≤η → StrictMonoOn (fun y => f (x,y)) (Icc (-η) η)) :
    Realized (fun z => (⟨z.re,f (z.re,z.im)⟩ : ℂ)) := by
  let b : ℝ := 1/4
  have hb : 0<b := by norm_num [b]
  let U : Set (ℝ × ℝ) := f ⁻¹' Ioo (-b) b
  have hU : IsOpen U := isOpen_Ioo.preimage hf
  have hzero : (0,0)∈U := by change f (0,0)∈Ioo (-b) b; rw [h0]; exact ⟨by linarith,hb⟩
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hU (0,0) hzero
  let a := min (min (d/2) (b/2)) (η/2)
  have ha : 0<a := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hab : a<b := ((min_le_left _ _).trans (min_le_right _ _) : a≤b/2).trans_lt (by linarith)
  have haη : a<η := (min_le_right _ _).trans_lt (by linarith)
  have had : a<d := ((min_le_left _ _).trans (min_le_left _ _) : a≤d/2).trans_lt (by linarith)
  let F : Interval b × ℝ → ℝ := fun p => f (clip a p.1.val,p.2)
  have hF : Continuous F := by unfold F clip; exact hf.comp (by fun_prop)
  have clipabs (x : ℝ) : |clip a x|≤a := abs_le.mpr (clip_bounds a ha x)
  have hmon (p : Interval b) : StrictMonoOn (fun y => F (p,y)) (Icc (-a) a) :=
    (hm (clip a p.val) ((clipabs _).trans haη.le)).mono (Icc_subset_Icc (by linarith) haη.le)
  have fit (p : Interval b) (y : ℝ) (hy : |y|≤a) : F (p,y)∈Ioo (-b) b := by
    apply hball
    change dist (clip a p.val,y) (0,0)<d
    rw [Prod.dist_eq,max_lt_iff]
    simp only [Real.dist_eq,sub_zero]
    exact ⟨(clipabs _).trans_lt had,hy.trans_lt had⟩
  have hlo (p : Interval b) : -b<F (p,-a) := (fit p (-a) (by simp [abs_of_pos ha])).1
  have hhi (p : Interval b) : F (p,a)<b := (fit p a (by simp [abs_of_pos ha])).2
  let weight : Interval b → ℝ := fun p => ramp a b p.val
  have hw : Continuous weight := by unfold weight ramp; fun_prop
  have hwb (p : Interval b) : 0≤weight p ∧ weight p≤1 := ramp_bounds a b p.val
  let H := FibreGermExtension.homeo a b F ha hab hF hmon hlo hhi weight hw hwb
  have hfixed (p : Square b) (hp : p∉(chart b).inside) : H p=p := by
    change ¬(|p.1.val|<b ∧ |p.2.val|<b) at hp
    apply FibreGermExtension.homeo_fixed
    by_cases h : b≤|p.1.val|
    · exact Or.inl (ramp_off _ _ _ hab h)
    · have h' : b≤|p.2.val| := le_of_not_gt (fun h' => hp ⟨lt_of_not_ge h,h'⟩)
      have he : |p.2.val|=b := le_antisymm (abs_le.mpr p.2.property) h'
      rcases le_or_gt 0 p.2.val with hh|hh
      · rw [abs_of_nonneg hh] at he; exact Or.inr (Or.inr he)
      · rw [abs_of_neg hh] at he; exact Or.inr (Or.inl (by linarith))
  let G := RelativeChartMotion.ambient (chart b) H hfixed
  have hG : Supported unitOpen G := by
    intro z hz
    apply RelativeChartMotion.ambient_fixed
    rintro ⟨p,hp,rfl⟩
    apply hz
    change dist (place p) 0<1
    rw [dist_zero_right]
    have he := Complex.norm_le_abs_re_add_abs_im (place p)
    change ‖place p‖≤|p.1.val|+|p.2.val| at he
    have h₁ : |p.1.val|≤b := abs_le.mpr p.1.property
    have h₂ : |p.2.val|≤b := abs_le.mpr p.2.property
    exact he.trans_lt (by dsimp [b] at h₁ h₂; linarith)
  refine ⟨G,hG,a,ha,?_⟩
  intro z hz
  have hx := (Complex.abs_re_le_norm z).trans_lt hz
  have hy := (Complex.abs_im_le_norm z).trans_lt hz
  let p : Square b := (⟨z.re,abs_le.mp (hx.le.trans hab.le)⟩,⟨z.im,abs_le.mp (hy.le.trans hab.le)⟩)
  have hp : place p=z := Complex.ext rfl rfl
  rw [← hp,show G (place p)=place (H p) from RelativeChartMotion.ambient_on _ _ _ p]
  apply Complex.ext
  · rfl
  · change (H p).2.val=f (p.1.val,p.2.val)
    have he := FibreGermExtension.homeo_middle a b F ha hab hF hmon hlo hhi weight hw hwb p.1 p.2 (abs_le.mp hy.le) (ramp_inner _ _ _ hab hx.le)
    rw [show (H p).2.val=F (p.1,p.2.val) from he]
    change f (clip a z.re,z.im)=f (z.re,z.im)
    rw [clip_eq _ _ (abs_le.mp hx.le)]

/-- Swapping the real and imaginary axes before and after the
preceding construction gives the real-coordinate extension. -/
def swap : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.im,z.re⟩
  invFun z := ⟨z.im,z.re⟩
  left_inv z := Complex.ext rfl rfl
  right_inv z := Complex.ext rfl rfl
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_im.prodMk Complex.continuous_re)
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_im.prodMk Complex.continuous_re)

theorem swap_norm (z : ℂ) : ‖swap z‖=‖z‖ := by
  rw [Complex.norm_def,Complex.norm_def,Complex.normSq_apply,Complex.normSq_apply]
  congr 1
  change z.im*z.im+z.re*z.re=z.re*z.re+z.im*z.im
  ring

theorem fibre_re (f : ℝ × ℝ → ℝ) (hf : Continuous f) (h0 : f (0,0)=0)
    (η : ℝ) (hη : 0<η)
    (hm : ∀ y : ℝ, |y|≤η → StrictMonoOn (fun x => f (y,x)) (Icc (-η) η)) :
    Realized (fun z => (⟨f (z.im,z.re),z.im⟩ : ℂ)) := by
  obtain ⟨H,hH,d,hd,he⟩ := fibre_im f hf h0 η hη hm
  refine ⟨swap.trans (H.trans swap),?_,d,hd,?_⟩
  · intro z hz
    change swap (H (swap z))=z
    rw [hH]
    · exact Complex.ext rfl rfl
    · intro h
      apply hz
      change dist z 0<1
      change dist (swap z) 0<1 at h
      rw [dist_zero_right,swap_norm] at h
      rwa [dist_zero_right]
  · intro z hz
    change swap (H (swap z))=_
    rw [he _ (by rwa [swap_norm])]
    rfl

#print axioms realized_comp
#print axioms fibre_im
#print axioms fibre_re
end KnotGeometry.PlanarGermExtension
