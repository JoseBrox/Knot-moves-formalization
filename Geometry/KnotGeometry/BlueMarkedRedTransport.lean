import KnotGeometry.BlueRedCoreMarks
import KnotGeometry.PositiveCoreLongitude

/-! Retain the actual red longitude while composing the full physical
box comparison with the genuine framed cancellation. The longitudinal
entry of the independent red peripheral transition is now +1, not just
an unspecified unit. The meridional entry still needs orientation. -/
noncomputable section
namespace KnotGeometry.BlueMarkedRedTransport
open Set PolygonCycle PolygonRealization Figure2Realizations FramedTubes FramingCoordinates
open BlueActualDetour BlueRadialAdmissible BluePreferredSystem BlueNestedAssembly
open BlueStandardCancellation BlueSeparatedCore BlueRoundCoordinates SphereAmbientExtension
open BlueSpliceCancellation BlueBandSphereComparison BlueReferenceSystem IntrinsicFraming
open BlueRedCoreMarks BlueBoxRefinedParameters BlueBoxSpatialComparison
open BlueIndependentStripCharts SmoothStripChart CoreExteriorFraming NestedPeripheralComparison GlobalFraming

variable (P : R2 ≃ₜ R2)
variable (hP : ∀ x : K,P (MarkedProjectionMatching.projected BlueSpliceData.splice A x)=MarkedProjectionMatching.projected panelB B x)
variable (hchart : ∀ q : SmoothStripChart.Rect,q.1.val∈Icc (-1/80:ℝ) (81/80) → P (chartA.map q)=chartB.map q)

include hP hchart in
/-- Actual A filling, transported to the independently marked B cores;
the red parametrization is retained, not merely its set. -/
theorem transported : ∃ (E : Admissible) (L : FramedTubes Sphere3 J),
    Nonempty (Filled (actual E.D) ≃ₜ Filled L) ∧
    BlueSpliceCancellation.coreSet L (.inl ())=blueSphere '' BlueSourceExhaustion.component panelB ⟨0,by decide +kernel⟩ ∧
    BlueSpliceCancellation.coreSet L (.inr ())=blueSphere '' BlueSourceExhaustion.component panelB tgt ∧
    HasCoefficient (single L (.inl ())) 0 ∧ HasCoefficient (single L (.inr ())) 1 ∧
    ∀ q : Domain 37,L.tube (.inr ()) (zeroDisk,srcCircle q)=blueSphere (LinkReferenceTubes.core Figure2IndependentTubes.idxB (.inr ()) (tgtCircle q)) := by
  obtain ⟨E,R,C,_,hred,hlow⟩ := BlueMutualZero.actual_framed_cancellation_exists
  obtain ⟨G,hb,hr,_,hmark⟩ := BlueBoxPhysicalComparison.comparison_marked P hP hchart
  let H := separateSphere.trans (extend blueChart blueChart G)
  let L := (standardized C).push H
  obtain ⟨F⟩ := standard_filling C
  refine ⟨E,L,⟨F.trans (filledPush (standardized C) H)⟩,?_,?_,
    push_coefficient _ _ _ _ (standard_lower_coefficient C hlow),push_coefficient _ _ _ _ (standard_red_coefficient C hred),?_⟩
  · change BlueSpliceCancellation.coreSet ((standardized C).push H) (.inl ())=_
    rw [push_core,show BlueSpliceCancellation.coreSet (standardized C) (.inl ())=flatSphere '' BlueStandardSurvivor.standardBlack from lower_core C]
    change (fun x => extend blueChart blueChart G (separateSphere x)) '' _=_
    rw [← image_image,separate_black,blueSphere_image,hb]
  · change BlueSpliceCancellation.coreSet ((standardized C).push H) (.inr ())=_
    rw [push_core,show BlueSpliceCancellation.coreSet (standardized C) (.inr ())=flatSphere '' BlueStandardBandCore.trace 2 from red_core C]
    change (fun x => extend blueChart blueChart G (separateSphere x)) '' _=_
    rw [← image_image,separate_red,blueSphere_image,hr]
  · intro q
    change extend blueChart blueChart G (separateSphere ((standardized C).tube (.inr ()) (zeroDisk,srcCircle q)))=_
    rw [red_core_value,actual_core,separate_retained _ (original_retained 2 ⟨srcCircle q,rfl⟩)]
    change extend blueChart blueChart G (PolygonSphereCharacter.embed blueChart (LinkReferenceTubes.core idx 2 (srcCircle q)))=_
    rw [extend_finite,src_value,tgt_value]
    congr 1
    exact hmark q

include hP hchart in
/-- The actual independent red peripheral longitude has degree +1 in
every sufficiently nested independent B tube. The meridian exponent a
and the meridional shear a-1 remain explicitly visible. -/
theorem red_degrees : ∃ (E : Admissible) (L M : FramedTubes Sphere3 J),
    Nonempty (Filled (actual E.D) ≃ₜ Filled L) ∧
    (∀ i,CoreExteriorFraming.coreSet (single L i)=CoreExteriorFraming.coreSet (single M i)) ∧
    (∀ i,HasCoefficient (single L i) (Figure2IndependentTubes.coeffB i)) ∧
    (∀ i,HasCoefficient (single M i) (Figure2IndependentTubes.coeffB i)) ∧
    ∃ (hc : CoreExteriorFraming.coreSet (single L (.inr ()))=CoreExteriorFraming.coreSet (single M (.inr ()))),
      ∃ (r : ℝ) (hr : 0<r) (hr' : r<1)
      (hfit : ∀ x : Torus,(single M (.inr ())).tube () (CoreTubeFilling.coreMap r hr hr' x)∈(single L (.inr ())).removed),
      ∃ a : ℤ,(a=1 ∨ a= -1) ∧
        Nonempty (BoundaryCharacter (fun b => (transition (single L (.inr ())) (single M (.inr ())) hc r hr hr' hfit b).1) a (a-1)) ∧
        Nonempty (BoundaryCharacter (fun b => (transition (single L (.inr ())) (single M (.inr ())) hc r hr hr' hfit b).2) 0 1) := by
  obtain ⟨E,L,hF,hb,hr,h0,h1,hmark⟩ := transported P hP hchart
  obtain ⟨ρ,Q,M,hρ,hq,hm,hmc,hmf⟩ := Figure2IndependentTubes.independentB blueChart
  have hL (i : J) : CoreExteriorFraming.coreSet (single L i)=blueSphere '' BlueSourceExhaustion.component panelB (Figure2IndependentTubes.idxB i) := by
    rcases i with i|i <;> cases i
    · exact hb
    · exact hr
  have hM (i : J) : CoreExteriorFraming.coreSet (single M i)=blueSphere '' BlueSourceExhaustion.component panelB (Figure2IndependentTubes.idxB i) := by
    unfold CoreExteriorFraming.coreSet
    have he : (fun w : Circle => (single M i).tube () (zeroDisk,w))=blueSphere ∘ LinkReferenceTubes.core Figure2IndependentTubes.idxB i := funext (hmc i)
    rw [he,range_comp]
    apply congrArg (fun s : Set R3 => blueSphere '' s)
    ext p
    constructor
    · rintro ⟨w,rfl⟩; exact ⟨(domainHomeo (panelB.get (Figure2IndependentTubes.idxB i)).n).symm w,rfl⟩
    · rintro ⟨w,rfl⟩
      refine ⟨domainHomeo (panelB.get (Figure2IndependentTubes.idxB i)).n w,?_⟩
      unfold LinkReferenceTubes.core
      rw [Homeomorph.symm_apply_apply]
  have hcores (i : J) := (hL i).trans (hM i).symm
  have hcoeff (i : J) : HasCoefficient (single L i) (Figure2IndependentTubes.coeffB i) := by
    rcases i with i|i <;> cases i
    · exact h0
    · exact h1
  let U := single L (.inr ())
  let V := single M (.inr ())
  let hc : CoreExteriorFraming.coreSet U=CoreExteriorFraming.coreSet V := hcores _
  obtain ⟨r,hr,hr',hfit⟩ := fit U V hc
  obtain ⟨c,hc_cont,hc_formula⟩ := changeCircle_degree
  have hchange (w : Circle) : U.tube () (zeroDisk,w*unitExp (c w))=V.tube () (zeroDisk,w) := by
    let q := targetRed.curve.symm ((domainHomeo (panelB.get tgt).n).symm w)
    have he : tgtCircle q=w := by unfold tgtCircle q; rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
    rw [← hc_formula w,← he,changeCircle_value]
    exact (hmark q).trans (hmc _ (tgtCircle q)).symm
  obtain ⟨v⟩ := PositiveCoreLongitude.positive U V hc r hr hr' hfit c hc_cont hchange
  obtain ⟨a,e,ha,he,⟨u⟩,⟨v'⟩⟩ := PeripheralSlopeComparison.degrees U V hc r hr hr' hfit 1 1 h1 (hmf (.inr ()))
  have heq : e=1 := (BoundaryDegree.character_unique v' v).2
  refine ⟨E,L,M,hF,hcores,hcoeff,hmf,hc,r,hr,hr',hfit,a,ha,?_,⟨v⟩⟩
  simpa only [heq,mul_one] using (show Nonempty _ from ⟨u⟩)

#print axioms transported
#print axioms red_degrees
end KnotGeometry.BlueMarkedRedTransport
