import KnotGeometry.QuaternionFarField
import KnotGeometry.StereographicExterior

/-! Compactified polygon characters for arbitrary polygons and arbitrary
specified ambient charts to the stereographic coordinates. This is the
general form of the construction previously checked only on the black
component of panel C. The meridional exponent is a separate calculation. -/
noncomputable section
namespace KnotGeometry.PolygonSphereCharacter
open Set PolygonCycle PolygonRealization QuaternionCharacter QuaternionFarField
open StereographicExterior
open scoped Quaternion Topology

variable (H : R3 ≃ₜ Space)

def north : Sphere3 := ⟨(0,1),by simp [sumSq]⟩

def embed (p : R3) : Sphere3 := sphereEmbed (H p)

theorem embed_continuous : Continuous (embed H) :=
  sphereEmbed_continuous.comp H.continuous

theorem embed_injective : Function.Injective (embed H) :=
  sphereEmbed_injective.comp H.injective

theorem embed_openMap : IsOpenMap (embed H) := by
  have ho : IsOpen {p : Sphere3 | p.val ≠ ((0,1) : ℂ × ℂ)} :=
    (isClosed_eq continuous_subtype_val continuous_const).isOpen_compl
  have hs : IsOpenMap (Subtype.val : Punctured → Sphere3) := ho.isOpenMap_subtype_val
  exact hs.comp (stereo.isOpenMap.comp H.isOpenMap)

theorem finite_not_north (p : R3) : embed H p≠north := by
  intro he
  exact (stereo (H p)).property (congrArg Subtype.val he)

variable (P : Polygon)

def core (q : Domain P.n) : Sphere3 := embed H (polygonMap P q)

abbrev SComp := {p : Sphere3 // p∉range (core H P)}

def northComp : SComp H P := ⟨north,by
  rintro ⟨q,hq⟩
  exact finite_not_north H (polygonMap P q) hq⟩

def sourceComp (p : Complement P) : SComp H P :=
  ⟨embed H p.val,by
    rintro ⟨q,hq⟩
    exact p.property ⟨q,embed_injective H hq⟩⟩

theorem sourceComp_continuous : Continuous (sourceComp H P) :=
  ((embed_continuous H).comp continuous_subtype_val).subtype_mk _

def finitePoint (p : Sphere3) (hp : p≠north) : R3 :=
  H.symm (stereo.symm ⟨p,fun h => hp (Subtype.ext h)⟩)

theorem finitePoint_inverse (p : Sphere3) (hp : p≠north) :
    embed H (finitePoint H p hp)=p := by
  unfold embed finitePoint sphereEmbed
  rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]

theorem finitePoint_source (p : R3) :
    finitePoint H (embed H p) (finite_not_north H p)=p := by
  unfold finitePoint
  change H.symm (stereo.symm (stereo (H p)))=p
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]

def finiteComp (p : SComp H P) (hp : p.val≠north) : Complement P :=
  ⟨finitePoint H p.val hp,by
    rintro ⟨q,hq⟩
    apply p.property
    refine ⟨q,?_⟩
    unfold core
    rw [hq,finitePoint_inverse]⟩

theorem source_finite (p : SComp H P) (hp : p.val≠north) :
    sourceComp H P (finiteComp H P p hp)=p := Subtype.ext (finitePoint_inverse H p.val hp)

def finiteSet : Set (SComp H P) := {p | p.val≠north}

theorem finiteSet_open : IsOpen (finiteSet H P) :=
  (isClosed_eq continuous_subtype_val continuous_const).isOpen_compl

def finiteMap (p : ↥(finiteSet H P)) : Complement P := finiteComp H P p.val p.property

theorem finiteMap_continuous : Continuous (finiteMap H P) := by
  let h (p : ↥(finiteSet H P)) : Punctured := ⟨p.val.val,fun he => p.property (Subtype.ext he)⟩
  have hh : Continuous h := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact ((H.symm.continuous.comp stereo.symm.continuous).comp hh).subtype_mk _

def extended (p : SComp H P) : Circle :=
  if hp : p.val=north then 1 else polygonCharacter P (finiteComp H P p hp)

theorem extended_north : extended H P (northComp H P)=1 := by simp [extended,northComp]

theorem extended_finite (p : SComp H P) (hp : p.val≠north) :
    extended H P p=polygonCharacter P (finiteComp H P p hp) := by simp [extended,hp]

theorem extended_source (p : Complement P) :
    extended H P (sourceComp H P p)=polygonCharacter P p := by
  rw [extended_finite _ _ _ (finite_not_north H p.val)]
  apply congrArg (polygonCharacter P)
  apply Subtype.ext
  exact finitePoint_source H p.val

theorem extended_continuousOn : ContinuousOn (extended H P) (finiteSet H P) := by
  rw [continuousOn_iff_continuous_restrict]
  have he : (finiteSet H P).restrict (extended H P) = polygonCharacter P ∘ finiteMap H P := by
    funext p
    exact extended_finite H P p.val p.property
  rw [he]
  exact (polygonCharacter_continuous P).comp (finiteMap_continuous H P)

theorem pure_norm_bounds (p : R3) : ‖p‖≤‖QuaternionCharacter.pure p‖ := by
  obtain ⟨_,h1,h2,h3⟩ := abs_components (QuaternionCharacter.pure p)
  change |p.1|≤‖QuaternionCharacter.pure p‖ at h1
  change |p.2.1|≤‖QuaternionCharacter.pure p‖ at h2
  change |p.2.2|≤‖QuaternionCharacter.pure p‖ at h3
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le h1 (max_le h2 h3)

def boundedImage (R : ℝ) : Set Sphere3 :=
  embed H '' Metric.closedBall (0:R3) R

theorem boundedImage_closed (R : ℝ) : IsClosed (boundedImage H R) :=
  ((isCompact_closedBall (0:R3) R).image (embed_continuous H)).isClosed

theorem north_not_boundedImage (R : ℝ) : north∉boundedImage H R := by
  rintro ⟨p,hp,he⟩
  exact finite_not_north H p he

theorem finite_outside_bound (R : ℝ) (p : SComp H P) (hp : p.val≠north)
    (h : p.val∉boundedImage H R) : R<‖QuaternionCharacter.pure (finiteComp H P p hp).val‖ := by
  by_contra hn
  push_neg at hn
  apply h
  refine ⟨(finiteComp H P p hp).val,?_,finitePoint_inverse H p.val hp⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (pure_norm_bounds _).trans hn

theorem extended_continuousAt_north : ContinuousAt (extended H P) (northComp H P) := by
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨R,hR⟩ := far_field_epsilon P ε hε
  let U : Set (SComp H P) := Subtype.val ⁻¹' (boundedImage H R)ᶜ
  have hU : IsOpen U := (boundedImage_closed H R).isOpen_compl.preimage continuous_subtype_val
  have hn : northComp H P∈U := north_not_boundedImage H R
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp hU (northComp H P) hn
  refine ⟨δ,hδ,?_⟩
  intro p hp
  have hu : p∈U := hd hp
  by_cases he : p.val=north
  · have hh : p=northComp H P := Subtype.ext he
    rw [hh,dist_self]
    exact hε
  · rw [extended_north,extended_finite H P p he]
    change ‖(polygonCharacter P (finiteComp H P p he):ℂ)-1‖<ε
    exact hR _ (finite_outside_bound H P R p he hu)

theorem extended_continuous : Continuous (extended H P) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.val=north
  · have he : p=northComp H P := Subtype.ext hp
    rw [he]
    exact extended_continuousAt_north H P
  · exact (extended_continuousOn H P).continuousAt ((finiteSet_open H P).mem_nhds hp)

#print axioms embed_openMap
#print axioms northComp
#print axioms sourceComp
#print axioms finitePoint_inverse
#print axioms finiteMap_continuous
#print axioms extended_source
#print axioms pure_norm_bounds
#print axioms boundedImage_closed
#print axioms extended_continuousAt_north
#print axioms extended_continuous
end KnotGeometry.PolygonSphereCharacter
