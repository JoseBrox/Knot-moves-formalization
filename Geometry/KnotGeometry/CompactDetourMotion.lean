import KnotGeometry.AmbientDetour
import KnotGeometry.MiterTube

/-! Localize the supported ambient detour in *any* open neighborhood
of its central rectangle, without assuming that neighborhood contains
a fixed-size box. Coordinate compression fixes the entire central
rectangle and preserves the two outward corner rays. The resulting
compact chart motion extends by identity in the actual ambient space.
This is used for the exterior band and the attached meridian collar
as two successive ambient moves, avoiding a need to assert an
unproved single global thickening across the surgery seam. -/
noncomputable section
namespace KnotGeometry.CompactDetourMotion
open Set PolygonCycle
open SlabMoves (Space)
open scoped Topology
set_option maxHeartbeats 6000000

def clamp (x : ℝ) : ℝ := max 0 (min 1 x)
def compressReal (e x : ℝ) : ℝ := clamp x+e*(x-clamp x)

theorem clamp_bounds (x : ℝ) : 0≤clamp x ∧ clamp x≤1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
theorem clamp_low (x : ℝ) (h : x≤0) : clamp x=0 := by
  unfold clamp
  rw [min_eq_right (h.trans zero_le_one),max_eq_left h]
theorem clamp_mid (x : ℝ) (h : 0≤x ∧ x≤1) : clamp x=x := by
  unfold clamp
  rw [min_eq_right h.2,max_eq_right h.1]
theorem clamp_high (x : ℝ) (h : 1≤x) : clamp x=1 := by
  unfold clamp
  rw [min_eq_left h,max_eq_right zero_le_one]

theorem low (e x : ℝ) (h : x≤0) : compressReal e x=e*x := by
  unfold compressReal
  rw [clamp_low x h]
  ring
theorem mid (e x : ℝ) (h : 0≤x ∧ x≤1) : compressReal e x=x := by
  unfold compressReal
  rw [clamp_mid x h]
  ring
theorem high (e x : ℝ) (h : 1≤x) : compressReal e x=1+e*(x-1) := by
  unfold compressReal
  rw [clamp_high x h]

theorem compress_real_inverse (e : ℝ) (he : 0<e) (x : ℝ) :
    compressReal e⁻¹ (compressReal e x)=x := by
  by_cases h : x≤0
  · rw [low e x h,low _ _ (mul_nonpos_of_nonneg_of_nonpos he.le h)]
    rw [← mul_assoc,inv_mul_cancel₀ he.ne',one_mul]
  by_cases h' : 1≤x
  · rw [high e x h',high _ _ (by nlinarith [mul_nonneg he.le (sub_nonneg.mpr h')])]
    have hh : e⁻¹*e=1 := inv_mul_cancel₀ he.ne'
    calc
      1+e⁻¹*(1+e*(x-1)-1)=1+(e⁻¹*e)*(x-1) := by ring
      _=x := by rw [hh]; ring
  have hm : 0≤x ∧ x≤1 := ⟨le_of_lt (lt_of_not_ge h),le_of_lt (lt_of_not_ge h')⟩
  rw [mid e x hm,mid _ x hm]

theorem real_joint : Continuous (fun p : ℝ × ℝ => compressReal p.1 p.2) := by
  unfold compressReal clamp
  fun_prop

def compress (e : ℝ) (p : Space) : Space :=
  ((compressReal e p.1.1,compressReal e p.1.2),e*p.2)

theorem compress_joint : Continuous (fun p : ℝ × Space => compress p.1 p.2) := by
  unfold compress
  exact ((real_joint.comp (continuous_fst.prodMk continuous_snd.fst.fst)).prodMk
    (real_joint.comp (continuous_fst.prodMk continuous_snd.fst.snd))).prodMk
    (continuous_fst.mul continuous_snd.snd)

theorem compress_inverse (e : ℝ) (he : 0<e) (p : Space) :
    compress e⁻¹ (compress e p)=p := by
  apply Prod.ext
  · apply Prod.ext <;> exact compress_real_inverse e he _
  · change e⁻¹*(e*p.2)=p.2
    rw [← mul_assoc,inv_mul_cancel₀ he.ne',one_mul]

def compression (e : ℝ) (he : 0<e) : Space ≃ₜ Space where
  toFun := compress e
  invFun := compress e⁻¹
  left_inv := compress_inverse e he
  right_inv := by
    intro p
    have hh := compress_inverse e⁻¹ (inv_pos.mpr he) p
    simpa only [inv_inv] using hh
  continuous_toFun := compress_joint.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := compress_joint.comp (continuous_const.prodMk continuous_id)

def rect : Set Space := {p | 0≤p.1.1 ∧ p.1.1≤1 ∧ 0≤p.1.2 ∧ p.1.2≤1 ∧ p.2=0}

theorem compress_rect (e : ℝ) (p : Space) (hp : p∈rect) : compress e p=p := by
  obtain ⟨hx,hx',hy,hy',hz⟩ := hp
  unfold compress
  rw [mid _ _ ⟨hx,hx'⟩,mid _ _ ⟨hy,hy'⟩,hz,mul_zero]
  exact Prod.ext (Prod.ext rfl rfl) hz.symm

theorem compress_zero (p : Space) : compress 0 p∈rect := by
  obtain ⟨hx,hx'⟩ := clamp_bounds p.1.1
  obtain ⟨hy,hy'⟩ := clamp_bounds p.1.2
  exact ⟨by simpa [compress,compressReal] using hx,
    by simpa [compress,compressReal] using hx',
    by simpa [compress,compressReal] using hy,
    by simpa [compress,compressReal] using hy',by simp [compress]⟩

def closedBox : Set Space :=
  (Icc (-1:ℝ) (3/2) ×ˢ Icc (-1:ℝ) 2) ×ˢ Icc (-1:ℝ) 1
def openBox : Set Space :=
  (Ioo (-1:ℝ) (3/2) ×ˢ Ioo (-1:ℝ) 2) ×ˢ Ioo (-1:ℝ) 1

theorem box_compact : IsCompact closedBox := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
theorem box_open : IsOpen openBox := (isOpen_Ioo.prod isOpen_Ioo).prod isOpen_Ioo
theorem inside_subset : openBox⊆closedBox := by
  rintro p ⟨⟨hx,hy⟩,hz⟩
  exact ⟨⟨⟨hx.1.le,hx.2.le⟩,⟨hy.1.le,hy.2.le⟩⟩,⟨hz.1.le,hz.2.le⟩⟩
theorem rect_inside : rect⊆openBox := by
  rintro p ⟨hx,hx',hy,hy',hz⟩
  exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,
    ⟨by linarith,by linarith⟩⟩

theorem fixed_outside (t : Time) (p : Space) (hp : p∉openBox) :
    AmbientDetour.motion t p=p := by
  apply AmbientDetour.motion_fixed
  by_contra h
  push_neg at h
  apply hp
  exact ⟨⟨⟨h.1,h.2.1⟩,⟨h.2.2.1,h.2.2.2.1⟩⟩,abs_lt.mp h.2.2.2.2⟩

theorem inverse_fixed_outside (t : Time) (p : Space) (hp : p∉openBox) :
    (AmbientDetour.motion t).symm p=p := by
  apply (AmbientDetour.motion t).injective
  rw [Homeomorph.apply_symm_apply,fixed_outside t p hp]

abbrev K := ↥closedBox
local instance : CompactSpace K := isCompact_iff_compactSpace.mp box_compact

def inside : Set K := Subtype.val ⁻¹' openBox

theorem maps_box (t : Time) (p : K) : AmbientDetour.motion t p.val∈closedBox := by
  by_contra h
  have hn : AmbientDetour.motion t p.val∉openBox := fun hh => h (inside_subset hh)
  have he := inverse_fixed_outside t (AmbientDetour.motion t p.val) hn
  rw [Homeomorph.symm_apply_apply] at he
  exact h (he ▸ p.property)

theorem inverse_maps_box (t : Time) (p : K) : (AmbientDetour.motion t).symm p.val∈closedBox := by
  by_contra h
  have hn : (AmbientDetour.motion t).symm p.val∉openBox := fun hh => h (inside_subset hh)
  have he := fixed_outside t ((AmbientDetour.motion t).symm p.val) hn
  rw [Homeomorph.apply_symm_apply] at he
  exact h (he ▸ p.property)

def boxMotion (t : Time) : K ≃ₜ K where
  toFun := fun p => ⟨AmbientDetour.motion t p.val,maps_box t p⟩
  invFun := fun p => ⟨(AmbientDetour.motion t).symm p.val,inverse_maps_box t p⟩
  left_inv := fun p => Subtype.ext ((AmbientDetour.motion t).symm_apply_apply _)
  right_inv := fun p => Subtype.ext ((AmbientDetour.motion t).apply_symm_apply _)
  continuous_toFun := ((AmbientDetour.motion t).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((AmbientDetour.motion t).symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem boxMotion_joint : Continuous (fun p : Time × K => boxMotion p.1 p.2) :=
  (AmbientDetour.motion_joint.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem boxMotion_fixed (t : Time) (p : K) (hp : p∉inside) :
    boxMotion t p=p := Subtype.ext (fixed_outside t p.val hp)

theorem boxMotion_start (p : K) : boxMotion zeroTime p=p :=
  Subtype.ext (AmbientDetour.motion_start _)

/-- The chart can be restricted to a compact box of arbitrarily small
thickness about the central rectangle. -/
theorem small_box {U : Set Space} (hU : IsOpen U) (hR : rect⊆U) :
    ∃ e : ℝ,0<e ∧ ∀ p : K,compress e p.val∈U := by
  let B : Set (ℝ × K) := {p | compress p.1 p.2.val∉U}
  have hc : Continuous (fun p : ℝ × K => compress p.1 p.2.val) :=
    compress_joint.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hB : IsClosed B := hU.isClosed_compl.preimage hc
  obtain ⟨d,hd,h⟩ := MiterTube.small_parameter B hB
    (fun p hn => hn (hR (compress_zero p.val)))
  refine ⟨d/2,by positivity,?_⟩
  intro p
  have hh : |d/2|<d := by
    rw [abs_of_pos (by positivity : 0<d/2)]
    linarith
  by_contra hn
  exact h (d/2) hh p hn

section Actual
variable {X : Type*} [TopologicalSpace X] [T2Space X]
variable {U : Set Space} (hU : IsOpen U)
variable (F : ↥U → X) (hF : Topology.IsOpenEmbedding F)
variable (e : ℝ) (he : 0<e) (hfit : ∀ p : K,compress e p.val∈U)

def liftBox (p : K) : ↥U := ⟨compress e p.val,hfit p⟩

include he in
theorem liftBox_continuous : Continuous (liftBox e hfit) :=
  ((compression e he).continuous.comp continuous_subtype_val).subtype_mk _
include he in
theorem liftBox_injective : Function.Injective (liftBox e hfit) := by
  intro p q hp
  exact Subtype.ext ((compression e he).injective (congrArg (fun x : ↥U => x.val) hp))

theorem inside_image :
    liftBox e hfit '' inside = Subtype.val ⁻¹' (compression e he '' openBox) := by
  ext p
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨k.val,hk,rfl⟩
  · rintro ⟨q,hq,heq⟩
    refine ⟨⟨q,inside_subset hq⟩,hq,?_⟩
    exact Subtype.ext heq

def actualChart : RelativeChartMotion.Chart (X := X) (K := K) where
  map := F ∘ liftBox e hfit
  continuous_map := hF.continuous.comp (liftBox_continuous e he hfit)
  injective_map := hF.injective.comp (liftBox_injective e he hfit)
  inside := inside
  open_image := by
    rw [Set.image_comp,inside_image e he hfit]
    exact hF.isOpenMap _ (((compression e he).isOpenMap _ box_open).preimage continuous_subtype_val)

def actualMotion (t : Time) : X ≃ₜ X :=
  RelativeChartMotion.ambient (actualChart F hF e he hfit) (boxMotion t) (boxMotion_fixed t)

theorem actualMotion_joint : Continuous (fun p : Time × X => actualMotion F hF e he hfit p.1 p.2) :=
  RelativeChartMotion.ambient_joint (actualChart F hF e he hfit)
    boxMotion boxMotion_fixed boxMotion_joint

theorem actualMotion_start (x : X) : actualMotion F hF e he hfit zeroTime x=x :=
  RelativeChartMotion.ambient_start (actualChart F hF e he hfit)
    boxMotion boxMotion_fixed zeroTime boxMotion_start x

theorem actualMotion_on (t : Time) (p : K) :
    actualMotion F hF e he hfit t (F (liftBox e hfit p))=
      F (liftBox e hfit (boxMotion t p)) :=
  RelativeChartMotion.ambient_on (actualChart F hF e he hfit)
    (boxMotion t) (boxMotion_fixed t) p

theorem actualMotion_fixed (t : Time) (x : X)
    (hx : x∉F '' (liftBox e hfit '' inside)) :
    actualMotion F hF e he hfit t x=x := by
  apply RelativeChartMotion.ambient_fixed
  change x∉(F ∘ liftBox e hfit) '' inside
  rw [Set.image_comp]
  exact hx

def rectLift (p : ↥rect) : ↥U :=
  ⟨p.val,by
    let k : K := ⟨p.val,inside_subset (rect_inside p.property)⟩
    have hh := hfit k
    change compress e p.val∈U at hh
    rwa [compress_rect e p.val p.property] at hh⟩

def rightPoint (v : Time) : ↥rect :=
  ⟨AmbientDetour.rightEdge v,⟨by norm_num [AmbientDetour.rightEdge],
    by norm_num [AmbientDetour.rightEdge],v.property.1,v.property.2,rfl⟩⟩

theorem other_rect (p : Space) (hp : p∈AmbientDetour.otherEdges) : p∈rect :=
  ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1⟩

/-- At the final time the image of the marked attaching side is
exactly the other three sides in the actual ambient chart. -/
theorem actual_endpoint :
    range (fun v : Time => actualMotion F hF e he hfit oneTime
      (F (rectLift e hfit (rightPoint v)))) =
    range (fun p : ↥AmbientDetour.otherEdges =>
      F (rectLift e hfit ⟨p.val,other_rect p.val p.property⟩)) := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    let p : ↥rect := rightPoint v
    let k : K := ⟨p.val,inside_subset (rect_inside p.property)⟩
    have h₀ : liftBox e hfit k=rectLift e hfit p :=
      Subtype.ext (compress_rect e p.val p.property)
    have h₁ : AmbientDetour.motion oneTime p.val∈AmbientDetour.otherEdges :=
      AmbientDetour.endpoint_image_subset ⟨v,rfl⟩
    refine ⟨⟨AmbientDetour.motion oneTime p.val,h₁⟩,?_⟩
    change F (rectLift e hfit ⟨AmbientDetour.motion oneTime p.val,other_rect _ h₁⟩)=
      actualMotion F hF e he hfit oneTime (F (rectLift e hfit p))
    rw [← h₀,actualMotion_on]
    apply congrArg F
    apply Subtype.ext
    change AmbientDetour.motion oneTime p.val=compress e (AmbientDetour.motion oneTime p.val)
    exact (compress_rect e _ (other_rect _ h₁)).symm
  · rintro ⟨p,rfl⟩
    have hm : p.val∈range (fun v : Time => AmbientDetour.motion oneTime (AmbientDetour.rightEdge v)) := by
      rw [AmbientDetour.endpoint_image]
      exact p.property
    obtain ⟨v,hv⟩ := hm
    let k : K := ⟨(rightPoint v).val,inside_subset (rect_inside (rightPoint v).property)⟩
    have h₀ : liftBox e hfit k=rectLift e hfit (rightPoint v) :=
      Subtype.ext (compress_rect e _ (rightPoint v).property)
    refine ⟨v,?_⟩
    change actualMotion F hF e he hfit oneTime (F (rectLift e hfit (rightPoint v)))=
      F (rectLift e hfit ⟨p.val,other_rect _ p.property⟩)
    rw [← h₀,actualMotion_on]
    apply congrArg F
    apply Subtype.ext
    change compress e (AmbientDetour.motion oneTime (AmbientDetour.rightEdge v))=p.val
    change AmbientDetour.motion oneTime (AmbientDetour.rightEdge v)=p.val at hv
    rw [hv,compress_rect e _ (other_rect _ p.property)]

end Actual

#print axioms compression
#print axioms compress_rect
#print axioms boxMotion
#print axioms boxMotion_joint
#print axioms small_box
#print axioms actualChart
#print axioms actualMotion_joint
#print axioms actualMotion_start
#print axioms actualMotion_on
#print axioms actualMotion_fixed
#print axioms actual_endpoint
end KnotGeometry.CompactDetourMotion
