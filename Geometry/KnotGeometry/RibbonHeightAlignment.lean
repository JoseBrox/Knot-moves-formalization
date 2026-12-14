import KnotGeometry.MiterRibbonHeight
import KnotGeometry.FibreGermExtension

/-! Local vertical normalization of an actual planar miter ribbon.
The center-height discrepancy is removed on a whole smaller spatial
neighborhood. The map is supported in a specified closed ribbon slab
and fixes all common center points, independently of any angular
transition. -/
noncomputable section
namespace KnotGeometry.RibbonHeightAlignment
open Set PolygonCycle PolygonRealization MiterTube PlanarMiterRibbon MiterRibbonHeight
open scoped Topology
set_option maxHeartbeats 1500000

abbrev I (b : ℝ) := ↥(Icc (-b) b)
abbrev Box (b : ℝ) := Model × I b
abbrev Space := R2 × ℝ
variable (C : RelativeChartMotion.Chart (X := R2) (K := Model))
variable (h : R2 → ℝ) (hh : Continuous h) (b : ℝ) (hb : 0<b)

def slabMap (q : Box b) : Space := (C.map q.1,h (C.map q.1)+q.2.val)
def slabInside : Set (Box b) := {q | q.1∈C.inside ∧ q.2.val∈Ioo (-b) b}

include hh in
theorem slabMap_continuous : Continuous (slabMap C h b) :=
  (C.continuous_map.comp continuous_fst).prodMk ((hh.comp (C.continuous_map.comp continuous_fst)).add (continuous_subtype_val.comp continuous_snd))

theorem slabMap_injective : Function.Injective (slabMap C h b) := by
  rintro ⟨p,z⟩ ⟨q,w⟩ he
  have hp : p=q := C.injective_map (show C.map p=C.map q from congrArg (fun x : Space => x.1) he)
  subst q
  refine Prod.ext rfl (Subtype.ext ?_)
  have hz := congrArg Prod.snd he
  change h (C.map p)+z.val=h (C.map p)+w.val at hz
  linarith

theorem slab_image : slabMap C h b '' slabInside C b =
    VerticalHeightShear.shear h hh '' ((C.map '' C.inside) ×ˢ Ioo (-b) b) := by
  ext p; constructor
  · rintro ⟨⟨q,z⟩,⟨hq,hz⟩,rfl⟩
    exact ⟨(C.map q,z.val),⟨⟨q,hq,rfl⟩,hz⟩,by change (C.map q,z.val+h (C.map q))=_; unfold slabMap; congr 1; ring⟩
  · rintro ⟨⟨q,z⟩,⟨⟨p,hp,rfl⟩,hz⟩,rfl⟩
    refine ⟨(p,⟨z,hz.1.le,hz.2.le⟩),⟨hp,hz⟩,?_⟩
    change (C.map p,h (C.map p)+z)=(C.map p,z+h (C.map p))
    congr 1; ring

def chart : RelativeChartMotion.Chart (X := Space) (K := Box b) where
  map := slabMap C h b
  continuous_map := slabMap_continuous C h hh b
  injective_map := slabMap_injective C h b
  inside := slabInside C b
  open_image := by rw [slab_image C h hh b]; exact (VerticalHeightShear.shear h hh).isOpenMap _ (C.open_image.prod isOpen_Ioo)

def weight (q : Model) : ℝ := max 0 (min 1 (2*(1-|q.1.val|)))
theorem weight_cont : Continuous weight := by unfold weight; fun_prop
theorem weight_bounds (q : Model) : 0≤weight q ∧ weight q≤1 := ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
theorem weight_plateau (q : Model) (hq : |q.1.val|≤1/2) : weight q=1 := by
  have he : 1≤2*(1-|q.1.val|) := by linarith
  simp [weight,min_eq_left he]
theorem weight_boundary (q : Model) (hq : q∉PlanarMiterRibbon.inside) : weight q=0 := by
  have he : 1≤|q.1.val| := le_of_not_gt hq
  unfold weight
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

variable (δ : R2 → ℝ) (hδ : Continuous δ) (hsmall : ∀ q : Model,|δ (C.map q)|<b/2)

def germ (q : Model × ℝ) : ℝ := q.2-δ (C.map q.1)
include hδ in
theorem germ_continuous : Continuous (germ C δ) := continuous_snd.sub (hδ.comp (C.continuous_map.comp continuous_fst))
theorem germ_strict (q : Model) : StrictMonoOn (fun z => germ C δ (q,z)) (Icc (-(b/2)) (b/2)) := fun _ _ _ _ hlt => sub_lt_sub_right hlt _
include hsmall in
theorem germ_lower (q : Model) : -b<germ C δ (q,-(b/2)) := by unfold germ; linarith [(abs_lt.mp (hsmall q)).2]
include hsmall in
theorem germ_upper (q : Model) : germ C δ (q,b/2)<b := by unfold germ; linarith [(abs_lt.mp (hsmall q)).1]

def localMap : Box b ≃ₜ Box b := FibreGermExtension.homeo (b/2) b (germ C δ) (by linarith) (by linarith)
  (germ_continuous C δ hδ) (germ_strict C b δ) (germ_lower C b δ hsmall) (germ_upper C b δ hsmall)
  weight weight_cont weight_bounds

variable (hinside : C.inside=PlanarMiterRibbon.inside)
include hinside in
theorem local_fixed (q : Box b) (hq : q∉slabInside C b) : localMap C b hb δ hδ hsmall q=q := by
  apply FibreGermExtension.homeo_fixed
  by_cases hp : q.1∈C.inside
  · have hv : q.2.val∉Ioo (-b) b := fun he => hq ⟨hp,he⟩
    have he := q.2.property
    change ¬(-b<q.2.val ∧ q.2.val<b) at hv
    push_neg at hv
    by_cases hlt : -b<q.2.val
    · exact Or.inr (Or.inr (le_antisymm he.2 (hv hlt)))
    · exact Or.inr (Or.inl (le_antisymm (le_of_not_gt hlt) he.1))
  · rw [hinside] at hp
    exact Or.inl (weight_boundary q.1 hp)

def ambient : Space ≃ₜ Space := RelativeChartMotion.ambient (chart C h hh b) (localMap C b hb δ hδ hsmall) (local_fixed C b hb δ hδ hsmall hinside)

theorem ambient_off (x : Space) (hx : x∉slabMap C h b '' slabInside C b) :
    ambient C h hh b hb δ hδ hsmall hinside x=x := RelativeChartMotion.ambient_fixed _ _ _ x hx

/-- The entire central slab, not merely the core, is translated exactly. -/
theorem ambient_translate (q : Box b) (hq : |q.1.1.val|≤1/2) (hz : |q.2.val|≤b/2) :
    ambient C h hh b hb δ hδ hsmall hinside (slabMap C h b q)=
      (C.map q.1,h (C.map q.1)+q.2.val-δ (C.map q.1)) := by
  unfold ambient
  change RelativeChartMotion.ambient (chart C h hh b) _ _ ((chart C h hh b).map q)=_
  rw [RelativeChartMotion.ambient_on]
  change slabMap C h b (localMap C b hb δ hδ hsmall q)=_
  have he : (localMap C b hb δ hδ hsmall q).2.val=germ C δ (q.1,q.2.val) :=
    FibreGermExtension.homeo_middle _ _ _ _ _ _ _ _ _ _ _ _ _ _ (abs_le.mp hz) (weight_plateau q.1 hq)
  unfold slabMap
  change (C.map q.1,h (C.map q.1)+(localMap C b hb δ hδ hsmall q).2.val)=_
  rw [he]; unfold germ; congr 1; ring

theorem ambient_fixed_centre (q : Box b) (hzero : δ (C.map q.1)=0) :
    ambient C h hh b hb δ hδ hsmall hinside (slabMap C h b q)=slabMap C h b q := by
  unfold ambient
  change RelativeChartMotion.ambient (chart C h hh b) _ _ ((chart C h hh b).map q)=_
  rw [RelativeChartMotion.ambient_on]
  have he : localMap C b hb δ hδ hsmall q=q := by
    apply FibreGermExtension.homeo_identity_fibre
    intro t ht; simp [germ,hzero]
  rw [he]
  rfl

#print axioms slab_image
#print axioms chart
#print axioms local_fixed
#print axioms ambient_off
#print axioms ambient_translate
#print axioms ambient_fixed_centre
end KnotGeometry.RibbonHeightAlignment
