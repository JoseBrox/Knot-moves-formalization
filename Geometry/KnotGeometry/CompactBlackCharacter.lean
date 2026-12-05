import KnotGeometry.QuaternionFarField
import KnotGeometry.BlackSourceTube

/-! Extend the polygon character continuously to the actual compactified
black-knot complement in S³, using the proved far-field estimate and
the independently constructed stereographic/source homeomorphism.
No one-point compactification equivalence is assumed. The value at the
point at infinity is 1. -/
noncomputable section
namespace KnotGeometry.CompactBlackCharacter
open Set PolygonCycle PolygonRealization QuaternionCharacter QuaternionFarField
open RedExteriorIdentification StereographicExterior RedRoundCoordinates
open GraphMeridian (blackIndex BlackDomain)
open Figure2Realizations
open scoped Quaternion Topology

abbrev P : Polygon := panelC.get blackIndex
def north : Sphere3 := ⟨(0,1),by simp [sumSq]⟩

theorem finite_not_north (p : R3) : sourceSphere p≠north := by
  intro he
  exact (stereo (redChart p)).property (congrArg Subtype.val he)

theorem blackSphere_value (q : BlackDomain) :
    blackSphere q=sourceSphere (polygonMap P q) := rfl

abbrev SComp := {p : Sphere3 // p∉range blackSphere}

def northComp : SComp := ⟨north,by
  rintro ⟨q,hq⟩
  exact finite_not_north (polygonMap P q) (by rwa [blackSphere_value] at hq)⟩

def sourceComp (p : Complement P) : SComp :=
  ⟨sourceSphere p.val,by
    rintro ⟨q,hq⟩
    rw [blackSphere_value] at hq
    exact p.property ⟨q,sourceSphere_injective hq⟩⟩

theorem sourceComp_continuous : Continuous sourceComp :=
  (sourceSphere_continuous.comp continuous_subtype_val).subtype_mk _

def finitePoint (p : Sphere3) (hp : p≠north) : R3 :=
  redChart.symm (stereo.symm ⟨p,fun h => hp (Subtype.ext h)⟩)

theorem finitePoint_inverse (p : Sphere3) (hp : p≠north) :
    sourceSphere (finitePoint p hp)=p := by
  unfold sourceSphere finitePoint sphereEmbed
  rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]

theorem finitePoint_source (p : R3) :
    finitePoint (sourceSphere p) (finite_not_north p)=p := by
  unfold finitePoint
  change redChart.symm (stereo.symm (stereo (redChart p)))=p
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]

def finiteComp (p : SComp) (hp : p.val≠north) : Complement P :=
  ⟨finitePoint p.val hp,by
    rintro ⟨q,hq⟩
    apply p.property
    refine ⟨q,?_⟩
    rw [blackSphere_value,hq,finitePoint_inverse]⟩

theorem source_finite (p : SComp) (hp : p.val≠north) :
    sourceComp (finiteComp p hp)=p := Subtype.ext (finitePoint_inverse p.val hp)

def finiteSet : Set SComp := {p | p.val≠north}

theorem finiteSet_open : IsOpen finiteSet :=
  (isClosed_eq continuous_subtype_val continuous_const).isOpen_compl

def finiteMap (p : ↥finiteSet) : Complement P := finiteComp p.val p.property

theorem finiteMap_continuous : Continuous finiteMap := by
  let h (p : ↥finiteSet) : Punctured := ⟨p.val.val,fun he => p.property (Subtype.ext he)⟩
  have hh : Continuous h := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact ((redChart.symm.continuous.comp stereo.symm.continuous).comp hh).subtype_mk _

def extended (p : SComp) : Circle :=
  if hp : p.val=north then 1 else polygonCharacter P (finiteComp p hp)

theorem extended_north : extended northComp=1 := by simp [extended,northComp]

theorem extended_finite (p : SComp) (hp : p.val≠north) :
    extended p=polygonCharacter P (finiteComp p hp) := by simp [extended,hp]

theorem extended_source (p : Complement P) :
    extended (sourceComp p)=polygonCharacter P p := by
  rw [extended_finite _ (finite_not_north p.val)]
  apply congrArg (polygonCharacter P)
  apply Subtype.ext
  exact finitePoint_source p.val

theorem extended_continuousOn : ContinuousOn extended finiteSet := by
  rw [continuousOn_iff_continuous_restrict]
  have he : finiteSet.restrict extended = polygonCharacter P ∘ finiteMap := by
    funext p
    exact extended_finite p.val p.property
  rw [he]
  exact (polygonCharacter_continuous P).comp finiteMap_continuous

theorem pure_norm_bounds (p : R3) : ‖p‖≤‖QuaternionCharacter.pure p‖ := by
  obtain ⟨_,h1,h2,h3⟩ := abs_components (QuaternionCharacter.pure p)
  change |p.1|≤‖QuaternionCharacter.pure p‖ at h1
  change |p.2.1|≤‖QuaternionCharacter.pure p‖ at h2
  change |p.2.2|≤‖QuaternionCharacter.pure p‖ at h3
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le h1 (max_le h2 h3)

def boundedImage (R : ℝ) : Set Sphere3 :=
  sourceSphere '' Metric.closedBall (0:R3) R

theorem boundedImage_closed (R : ℝ) : IsClosed (boundedImage R) :=
  ((isCompact_closedBall (0:R3) R).image sourceSphere_continuous).isClosed

theorem north_not_boundedImage (R : ℝ) : north∉boundedImage R := by
  rintro ⟨p,hp,he⟩
  exact finite_not_north p he

theorem finite_outside_bound (R : ℝ) (p : SComp) (hp : p.val≠north)
    (h : p.val∉boundedImage R) : R<‖QuaternionCharacter.pure (finiteComp p hp).val‖ := by
  by_contra hn
  push_neg at hn
  apply h
  refine ⟨(finiteComp p hp).val,?_,finitePoint_inverse p.val hp⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (pure_norm_bounds _).trans hn

/-- Continuity at the missing point uses compact closed images of
bounded sets in the original coordinates and the uniform decay bound. -/
theorem extended_continuousAt_north : ContinuousAt extended northComp := by
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨R,hR⟩ := far_field_epsilon P ε hε
  let U : Set SComp := Subtype.val ⁻¹' (boundedImage R)ᶜ
  have hU : IsOpen U := (boundedImage_closed R).isOpen_compl.preimage continuous_subtype_val
  have hn : northComp∈U := north_not_boundedImage R
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp hU northComp hn
  refine ⟨δ,hδ,?_⟩
  intro p hp
  have hu : p∈U := hd hp
  by_cases he : p.val=north
  · have hh : p=northComp := Subtype.ext he
    rw [hh,dist_self]
    exact hε
  · rw [extended_north,extended_finite p he]
    change ‖(polygonCharacter P (finiteComp p he):ℂ)-1‖<ε
    exact hR _ (finite_outside_bound R p he hu)

theorem extended_continuous : Continuous extended := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.val=north
  · have he : p=northComp := Subtype.ext hp
    rw [he]
    exact extended_continuousAt_north
  · exact extended_continuousOn.continuousAt (finiteSet_open.mem_nhds hp)

theorem normalizedCharacter_continuous : Continuous (fun p : SComp => (extended p)⁻¹) :=
  extended_continuous.inv

#print axioms northComp
#print axioms sourceComp
#print axioms finitePoint_inverse
#print axioms finiteMap_continuous
#print axioms extended_source
#print axioms pure_norm_bounds
#print axioms boundedImage_closed
#print axioms extended_continuousAt_north
#print axioms extended_continuous
#print axioms normalizedCharacter_continuous
end KnotGeometry.CompactBlackCharacter
