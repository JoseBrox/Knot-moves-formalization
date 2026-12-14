import KnotGeometry.BlueMarkedRedTransport
import KnotGeometry.BlueRedSliceTransition

/-! The complete transported red tube and the actual positive midpoint
slice determine both peripheral orientations and remove the red shear.
The ambient hypotheses are precisely those supplied by the augmented
mesh with its independent-box correction. -/
noncomputable section
namespace KnotGeometry.BlueRedPositiveTransport
open Set PolygonCycle PolygonRealization Figure2Realizations FramedTubes FramingCoordinates
open BlueActualDetour BlueRadialAdmissible BluePreferredSystem BlueNestedAssembly
open BlueStandardCancellation BlueSeparatedCore BlueRoundCoordinates SphereAmbientExtension
open BlueSpliceCancellation BlueBandSphereComparison BlueReferenceSystem IntrinsicFraming
open BlueRedCoreMarks BlueBoxRefinedParameters BlueBoxSpatialComparison
open BlueIndependentStripCharts SmoothStripChart CoreExteriorFraming NestedPeripheralComparison GlobalFraming
open BlueRedTubeGerm BlueRedNormalGeometry BlueRedMeshSlice BlueMeridianCharacter CoreTubeFilling
open BlueExteriorEdges

private theorem rescale (ρ b : ℝ) (hb : 0<b) (hb' : b<1) (n : ℤ) (t : Torus) :
    MiterTube.tube (frames 2) ρ (adjust n (coreMap b hb hb' t))=MiterTube.tube (frames 2) (ρ*b) (adjust n t) := by
  have h₀ := adjust_coords n (coreMap b hb hb' t)
  have h₁ := adjust_coords n t
  have hw : (adjust n (coreMap b hb hb' t)).2=(adjust n t).2 := h₀.2.trans h₁.2.symm
  have hz : (adjust n (coreMap b hb hb' t)).1.val=b • (adjust n t).1.val := by
    rw [h₀.1,h₁.1]
    change (adjustment n t.2).val*(b • t.1.val)=b • ((adjustment n t.2).val*t.1.val)
    simp [Complex.real_smul]; ring
  unfold MiterTube.tube MiterTube.spatial
  rw [hw,hz]
  simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]; ring_nf <;> simp

variable (P : R2 ≃ₜ R2)
variable (hP : ∀ x : K,P (MarkedProjectionMatching.projected BlueSpliceData.splice A x)=MarkedProjectionMatching.projected panelB B x)
variable (hchart : ∀ q : SmoothStripChart.Rect,q.1.val∈Icc (-1/80:ℝ) (81/80) → P (chartA.map q)=chartB.map q)

include hP hchart in
/-- Actual A filling, transported to the independently marked B cores;
the red parametrization is retained, not merely its set. -/
theorem transported_exact : ∃ (E : Admissible) (L : FramedTubes Sphere3 J),
    Nonempty (Filled (actual E.D) ≃ₜ Filled L) ∧
    BlueSpliceCancellation.coreSet L (.inl ())=blueSphere '' BlueSourceExhaustion.component panelB ⟨0,by decide +kernel⟩ ∧
    BlueSpliceCancellation.coreSet L (.inr ())=blueSphere '' BlueSourceExhaustion.component panelB tgt ∧
    HasCoefficient (single L (.inl ())) 0 ∧ HasCoefficient (single L (.inr ())) 1 ∧
    (∀ q : Domain 37,L.tube (.inr ()) (zeroDisk,srcCircle q)=blueSphere (LinkReferenceTubes.core Figure2IndependentTubes.idxB (.inr ()) (tgtCircle q))) ∧
    ∃ (ρ : ℝ) (G : R3 ≃ₜ R3) (D : R2 → ℝ),0<ρ ∧ Continuous D ∧ D (125,130)=0 ∧
      (∀ p : R3,40<p.1 → G p=((P (projection p)).1,(P (projection p)).2,p.2.2+D (projection p))) ∧
      ∀ t : Torus,L.tube (.inr ()) t=blueSphere (G (MiterTube.tube (frames 2) ρ (adjust (E.D.n (.inr 2)) t))) := by
  obtain ⟨E,R,C,b,hb0,hb1,⟨F⟩,hlow,hred,hredtube⟩ := exact_cancellation
  obtain ⟨G,hb,hr,_,hmark,D,hD,hG⟩ := BlueBoxPhysicalComparison.comparison_shear P hP hchart
  let H := separateSphere.trans (extend blueChart blueChart G)
  let L := (standardized C).push H
  refine ⟨E,L,⟨F.trans (filledPush (standardized C) H)⟩,?_,?_,
    push_coefficient _ _ _ _ hlow,push_coefficient _ _ _ _ hred,?_,E.D.ρ*b,G,D,mul_pos E.D.positive hb0,hD,?_,hG,?_⟩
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
  · have hm := hmark markedMid
    change G (half (linkMap BlueSpliceData.splice (A ⟨spl,markedMid⟩)))=linkMap panelB (B ⟨tgt,markedMid⟩) at hm
    rw [core_midpoints.1,core_midpoints.2,hG _ (by norm_num)] at hm
    have he := congrArg (fun p : R3 => p.2.2) hm
    change 1+D (125,130)=1 at he
    linarith
  · intro t
    change extend blueChart blueChart G (separateSphere ((standardized C).tube (.inr ()) t))=_
    rw [hredtube]
    change extend blueChart blueChart G (PolygonSphereCharacter.embed blueChart (MiterTube.tube (frames 2) E.D.ρ (adjust (E.D.n (.inr 2)) (coreMap b hb0 hb1 t))))=_
    rw [extend_finite,rescale]
    rfl

variable (hline : ∀ u : ℝ,|u|≤1 → P (125,130-bend u)=(100-u,105))

include hP hchart hline in
/-- The angular degree matrix of the actual independent nested red
reference tube is the identity. Both orientations and the vanishing
shear are proved, not imposed as an extra collar hypothesis. -/
theorem red_degrees_positive : ∃ (E : Admissible) (L M : FramedTubes Sphere3 J),
    Nonempty (Filled (actual E.D) ≃ₜ Filled L) ∧
    (∀ i,CoreExteriorFraming.coreSet (single L i)=CoreExteriorFraming.coreSet (single M i)) ∧
    (∀ i,HasCoefficient (single L i) (Figure2IndependentTubes.coeffB i)) ∧
    (∀ i,HasCoefficient (single M i) (Figure2IndependentTubes.coeffB i)) ∧
    ∃ (hc : CoreExteriorFraming.coreSet (single L (.inr ()))=CoreExteriorFraming.coreSet (single M (.inr ()))),
      ∃ (r : ℝ) (hr : 0<r) (hr' : r<1)
      (hfit : ∀ x : Torus,(single M (.inr ())).tube () (CoreTubeFilling.coreMap r hr hr' x)∈(single L (.inr ())).removed),
      Nonempty (BoundaryCharacter (fun b => (transition (single L (.inr ())) (single M (.inr ())) hc r hr hr' hfit b).1) 1 0) ∧
        Nonempty (BoundaryCharacter (fun b => (transition (single L (.inr ())) (single M (.inr ())) hc r hr hr' hfit b).2) 0 1) := by
  obtain ⟨E,L,hF,hb,hr,h0,h1,hmark,ρ,G,D,hρ,hD,hD0,hG,hredtube⟩ := transported_exact P hP hchart
  obtain ⟨σ,Q,M,hσ,hq,hm,hmc,hmf,j,hj⟩ := Figure2IndependentTubes.independentB_exact blueChart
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
  have hQ (t : Torus) : V.tube () t=blueSphere (MiterTube.tube targetFrames σ (adjust (j (.inr ())) t)) := hj (.inr ()) t
  obtain ⟨r,hr,hr',hfit,hpositive⟩ := BlueRedSliceTransition.positive ρ σ hρ hσ D hD hD0 U V G P (E.D.n (.inr 2)) (j (.inr ())) hredtube hQ hG hline hc
  obtain ⟨c,hc_cont,hc_formula⟩ := changeCircle_degree
  have hchange (w : Circle) : U.tube () (zeroDisk,w*unitExp (c w))=V.tube () (zeroDisk,w) := by
    let q := targetRed.curve.symm ((domainHomeo (panelB.get tgt).n).symm w)
    have he : tgtCircle q=w := by unfold tgtCircle q; rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
    rw [← hc_formula w,← he,changeCircle_value]
    exact (hmark q).trans (hmc _ (tgtCircle q)).symm
  obtain ⟨v⟩ := PositiveCoreLongitude.positive U V hc r hr hr' hfit c hc_cont hchange
  obtain ⟨a,e,ha,he,⟨u⟩,⟨v'⟩⟩ := PeripheralSlopeComparison.degrees U V hc r hr hr' hfit 1 1 h1 (hmf (.inr ()))
  have heq : e=1 := (BoundaryDegree.character_unique v' v).2
  have hae : a=1 := hpositive a (a*1-e*1) u
  refine ⟨E,L,M,hF,hcores,hcoeff,hmf,hc,r,hr,hr',hfit,?_,⟨v⟩⟩
  simpa only [hae,heq,mul_one,sub_self] using (show Nonempty _ from ⟨u⟩)

#print axioms transported_exact
#print axioms red_degrees_positive
end KnotGeometry.BlueRedPositiveTransport
