import KnotGeometry.FibreGermExtension
import KnotGeometry.RelativeFibreBlend
import KnotGeometry.BlueGlobalSmoothBoxes

/-! A compact planar strip chart with the exact quadratic germ of the
 independently chosen three-lane chart. Normalize the transverse range
 affinely and reuse the audited two-tail extension. Both end faces and
 both side faces of the larger strip are available as marked sets. -/
noncomputable section
namespace KnotGeometry.SmoothStripChart
open Set PolygonRealization SmoothThreeLane FibreGermExtension
open scoped Topology
set_option linter.unusedSectionVars false

abbrev s₀ : ℝ := -1/40
abbrev s₁ : ℝ := 41/40
abbrev center : ℝ := 21/20
abbrev a : ℝ := 13/12
abbrev b : ℝ := 6/5
abbrev Base := ↥(Icc s₀ s₁)
abbrev Rect := Base × Interval b

def coords (p : Rect) : R2 := (p.1.val,p.2.val)
def interior : Set Rect := {p | p.1.val∈Ioo s₀ s₁ ∧ p.2.val∈Ioo (-b) b}
def model : Set R2 := Icc s₀ s₁ ×ˢ Icc (-b) b
def openModel : Set R2 := Ioo s₀ s₁ ×ˢ Ioo (-b) b

theorem coords_cont : Continuous coords := (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
theorem coords_inj : Function.Injective coords := by rintro ⟨s,t⟩ ⟨u,v⟩ he; exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
theorem coords_range : range coords=model := by
  ext p; constructor
  · rintro ⟨q,rfl⟩; exact ⟨q.1.property,q.2.property⟩
  · intro hp; exact ⟨(⟨p.1,hp.1⟩,⟨p.2,hp.2⟩),rfl⟩
theorem coords_open : coords '' interior=openModel := by
  ext p; constructor
  · rintro ⟨q,hq,rfl⟩; exact hq
  · intro hp; exact ⟨(⟨p.1,⟨hp.1.1.le,hp.1.2.le⟩⟩,⟨p.2,⟨hp.2.1.le,hp.2.2.le⟩⟩),hp,rfl⟩

variable (k : ℝ → ℝ) (L U : ℝ)
variable (hLU : L<U) (hk : Continuous k)

def normY (Y : ℝ) : ℝ := 2*b*(Y-L)/(U-L)-b
def unnormY (x : ℝ) : ℝ := L+(U-L)*(x+b)/(2*b)

include hLU in
theorem unnorm_norm (Y : ℝ) : unnormY L U (normY L U Y)=Y := by
  unfold normY unnormY
  have hn : U-L≠0 := ne_of_gt (sub_pos.mpr hLU)
  field_simp [hn] <;> ring

include hLU in
theorem norm_strict : StrictMono (normY L U) := by
  intro x y he
  unfold normY
  exact sub_lt_sub_right (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_right he L) (by norm_num)) (sub_pos.mpr hLU)) _

theorem norm_lo : normY L U L= -b := by simp [normY]
include hLU in
theorem norm_hi : normY L U U=b := by unfold normY; field_simp [ne_of_gt (sub_pos.mpr hLU)] <;> ring

def f (p : Base × ℝ) : ℝ := normY L U (y k p.1.val (p.2+center))
include hk in
theorem f_cont : Continuous (f k L U) := by unfold f normY y; fun_prop

variable (hm : ∀ s∈Icc s₀ s₁,StrictMonoOn (y k s) (Icc (center-a) (center+a)))
variable (hlo : ∀ s∈Icc s₀ s₁,L<y k s (center-a))
variable (hhi : ∀ s∈Icc s₀ s₁,y k s (center+a)<U)

include hLU hm in
theorem f_mono (s : Base) : StrictMonoOn (fun x => f k L U (s,x)) (Icc (-a) a) := by
  intro x hx z hz hxz
  apply norm_strict L U hLU
  apply hm s.val s.property
  · exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  · linarith

include hLU hlo in
theorem f_low (s : Base) : -b<f k L U (s,-a) := by
  rw [← norm_lo L U]
  apply norm_strict L U hLU
  change L<y k s.val (-a+center)
  rw [show -a+center=center-a by ring]
  exact hlo _ s.property

include hLU hhi in
theorem f_high (s : Base) : f k L U (s,a)<b := by
  rw [← norm_hi L U hLU]
  apply norm_strict L U hLU
  change y k s.val (a+center)<U
  rw [add_comm]
  exact hhi _ s.property

def H : Rect ≃ₜ Rect := FibreGermExtension.homeo a b (f k L U) (by norm_num) (by norm_num)
  (f_cont k L U hk) (f_mono k L U hLU hm) (f_low k L U hLU hlo) (f_high k L U hLU hhi)
  (fun _ => 1) continuous_const (fun _ => by norm_num)

theorem H_base (p : Rect) : (H k L U hLU hk hm hlo hhi p).1=p.1 := rfl

theorem H_side (p : Rect) (hp : p.2.val= -b ∨ p.2.val=b) : H k L U hLU hk hm hlo hhi p=p :=
  FibreGermExtension.homeo_fixed _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Or.inr hp)

theorem H_inv_side (p : Rect) (hp : p.2.val= -b ∨ p.2.val=b) : (H k L U hLU hk hm hlo hhi).symm p=p := by
  apply (H k L U hLU hk hm hlo hhi).injective
  rw [Homeomorph.apply_symm_apply,H_side _ _ _ _ _ _ _ _ _ hp]

theorem H_inside_iff (p : Rect) : H k L U hLU hk hm hlo hhi p∈interior ↔ p∈interior := by
  let E := H k L U hLU hk hm hlo hhi
  have he : (E p).1=p.1 := rfl
  have side (q : Rect) : ¬q.2.val∈Ioo (-b) b ↔ q.2.val= -b ∨ q.2.val=b := by
    change ¬(-b<q.2.val ∧ q.2.val<b) ↔ _
    constructor
    · intro hn; push_neg at hn
      by_cases hl : -b<q.2.val
      · exact Or.inr (le_antisymm q.2.property.2 (hn hl))
      · exact Or.inl (le_antisymm (le_of_not_gt hl) q.2.property.1)
    · rintro (hl|hr)
      · simp [hl]
      · simp [hr]
  have he' : (E p).2.val∈Ioo (-b) b ↔ p.2.val∈Ioo (-b) b := by
    apply not_iff_not.mp
    rw [side,side]
    constructor
    · intro hp
      have hh := H_inv_side k L U hLU hk hm hlo hhi (E p) hp
      rw [E.symm_apply_apply] at hh
      rwa [hh]
    · intro hp
      change (E p).2.val= -b ∨ (E p).2.val=b
      rw [H_side k L U hLU hk hm hlo hhi p hp]
      exact hp
  change (E p).1.val∈Ioo s₀ s₁ ∧ (E p).2.val∈Ioo (-b) b ↔ _
  rw [he,he']; rfl

theorem H_interior : H k L U hLU hk hm hlo hhi '' interior=interior := by
  ext p; constructor
  · rintro ⟨q,hq,rfl⟩; exact (H_inside_iff k L U hLU hk hm hlo hhi q).2 hq
  · intro hp
    let E := H k L U hLU hk hm hlo hhi
    refine ⟨E.symm p,?_,E.apply_symm_apply p⟩
    apply (H_inside_iff k L U hLU hk hm hlo hhi _).1
    change E (E.symm p)∈interior
    rwa [E.apply_symm_apply]

variable (C : R2 ≃ₜ R2)

/-- The oblique affine coordinates C include the normalization of the
 outer physical transverse interval. -/
def chart : RelativeChartMotion.Chart (X := R2) (K := Rect) where
  map := C ∘ coords ∘ H k L U hLU hk hm hlo hhi
  continuous_map := C.continuous.comp (coords_cont.comp (H k L U hLU hk hm hlo hhi).continuous)
  injective_map := C.injective.comp (coords_inj.comp (H k L U hLU hk hm hlo hhi).injective)
  inside := interior
  open_image := by
    rw [show (C ∘ coords ∘ H k L U hLU hk hm hlo hhi) '' interior=C '' (coords '' (H k L U hLU hk hm hlo hhi '' interior)) from by simp [image_image,Function.comp_def]]
    rw [H_interior,coords_open]
    exact C.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)

theorem chart_range : range (chart k L U hLU hk hm hlo hhi C).map=C '' model := by
  change range (C ∘ coords ∘ H k L U hLU hk hm hlo hhi)=_
  rw [range_comp,range_comp,(H k L U hLU hk hm hlo hhi).surjective.range_eq,image_univ,coords_range]

theorem chart_inside : (chart k L U hLU hk hm hlo hhi C).map '' interior=C '' openModel := by
  change (C ∘ coords ∘ H k L U hLU hk hm hlo hhi) '' interior=_
  rw [show (C ∘ coords ∘ H k L U hLU hk hm hlo hhi) '' interior=C '' (coords '' (H k L U hLU hk hm hlo hhi '' interior)) from by simp [image_image,Function.comp_def],H_interior,coords_open]

theorem chart_germ (p : Rect) (hp : p.2.val∈Icc (-a) a) :
    (chart k L U hLU hk hm hlo hhi C).map p=C (p.1.val,normY L U (y k p.1.val (p.2.val+center))) := by
  change C (coords (H k L U hLU hk hm hlo hhi p))=_
  apply congrArg C
  refine Prod.ext rfl ?_
  exact FibreGermExtension.homeo_middle a b (f k L U) (by norm_num) (by norm_num) (f_cont k L U hk) (f_mono k L U hLU hm) (f_low k L U hLU hlo) (f_high k L U hLU hhi) (fun _ => 1) continuous_const (fun _ => by norm_num) p.1 p.2 hp rfl

#print axioms H_inside_iff
#print axioms chart
#print axioms chart_range
#print axioms chart_inside
#print axioms chart_germ
end KnotGeometry.SmoothStripChart
