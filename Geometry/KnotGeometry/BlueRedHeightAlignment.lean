import KnotGeometry.BlueRedPositiveTransport
import KnotGeometry.BlueRedRibbons
import KnotGeometry.PairedRibbonCenters

/-! Apply the common-height normalization to the actual transported red
source and independently constructed B reference tubes. The support
misses both full black tubes, not merely their cores. -/
noncomputable section
namespace KnotGeometry.BlueRedHeightAlignment
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates Figure2Realizations
open BlueActualDetour BlueRadialAdmissible BluePreferredSystem BlueNestedAssembly
open BlueRoundCoordinates BlueReferenceSystem BlueRedCoreMarks BlueBoxRefinedParameters
open BlueBoxSpatialComparison BlueIndependentStripCharts SmoothStripChart BlueRedRibbons
open BlueSpliceHeightComparison BlueRedPositiveTransport BlueRedTubeGerm BlueMeridianCharacter
open PlanarMiterRibbon MiterRibbonHeight RibbonAlignmentExistence PairedRibbonCenters
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

private theorem adjust_zero (n : ℤ) (w : Circle) : adjust n (zeroDisk,w)=(zeroDisk,w) := by
  apply Prod.ext
  · apply Subtype.ext
    rw [(adjust_coords n _).1]
    change (adjustment n w).val*0=0
    ring
  · exact (adjust_coords n _).2

variable (P : R2 ≃ₜ R2)
variable (hP : ∀ x : K,P (MarkedProjectionMatching.projected BlueSpliceData.splice A x)=MarkedProjectionMatching.projected panelB B x)
variable (hchart : ∀ q : SmoothStripChart.Rect,q.1.val∈Icc (-1/80:ℝ) (81/80) → P (chartA.map q)=chartB.map q)

include hP hchart in
/-- The actual two framed systems admit a common red center height after
a relative ambient correction in finite space. The formulas hold at
all sufficiently small raw radii, with the original framing phases
retained in the full tube parametrizations. -/
theorem actual_alignment : ∃ (E : Admissible) (L M : FramedTubes Sphere3 J)
    (ρ σ : ℝ) (G : R3 ≃ₜ R3) (D : R2 → ℝ) (j : J → ℤ)
    (H : MiterRibbonHeight.Space ≃ₜ MiterRibbonHeight.Space) (h : R2 → ℝ) (e : ℝ),
    Nonempty (Filled (actual E.D) ≃ₜ Filled L) ∧
    0<ρ ∧ 0<σ ∧ 0<e ∧ e<ρ ∧ e<σ ∧ Continuous D ∧ Continuous h ∧
    (∀ t : Torus,L.tube (.inr ()) t=blueSphere (G (MiterTube.tube (frames 2) ρ (adjust (E.D.n (.inr 2)) t)))) ∧
    (∀ t : Torus,M.tube (.inr ()) t=blueSphere (MiterTube.tube BlueRedRibbons.targetFrames σ (adjust (j (.inr ())) t))) ∧
    (∀ p : MiterRibbonHeight.Space,blueSphere (productCoordinates.symm p)∈range (L.tube (.inl ()))∪range (M.tube (.inl ())) → H p=p) ∧
    (∀ w,H (planarCore BlueRedRibbons.targetFrames w,center (P := panelB.get BlueRedRibbons.tgt) w)=
      (planarCore BlueRedRibbons.targetFrames w,center (P := panelB.get BlueRedRibbons.tgt) w)) ∧
    ∀ r : ℝ,0<r → r≤e → ∀ (z : Disk) (w : Circle),
      productCoordinates (G (MiterTube.tube (frames 2) r (z,w)))=moved (frames 2) P D r (z,w) ∧
      H (moved (frames 2) P D r (z,w))=(P (ribbon (frames 2) r (realPart z,w)),h (P (ribbon (frames 2) r (realPart z,w)))+r*z.val.im) ∧
      MiterTube.tube BlueRedRibbons.targetFrames r (z,w)=(let p := ribbon BlueRedRibbons.targetFrames r (realPart z,w); (p.1,p.2,h p+r*z.val.im)) := by
  obtain ⟨E,L,hF,_,_,_,_,hmark,ρ,G,D,hρ,hD,_,hG,hredtube⟩ := transported_exact P hP hchart
  obtain ⟨σ,Q,M,hσ,_,_,hmcore,_,j,hj⟩ := Figure2IndependentTubes.independentB_exact blueChart
  have mark (w : Circle) : L.tube (.inr ()) (zeroDisk,changeCircle w)=M.tube (.inr ()) (zeroDisk,w) := by
    let q := targetRed.curve.symm ((domainHomeo (panelB.get BlueRedCoreMarks.tgt).n).symm w)
    have he : tgtCircle q=w := by unfold tgtCircle q; rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
    rw [← he,changeCircle_value,hmark,hmcore]
    rfl
  have hmatch (w : Circle) : moved (frames 2) P D 0 (zeroDisk,changeCircle w)=
    (planarCore BlueRedRibbons.targetFrames w,center (P := panelB.get BlueRedRibbons.tgt) w) := by
    have he := mark w
    rw [hredtube,adjust_zero,MiterTube.tube_core,hmcore] at he
    have he' := blueSphere_injective he
    have hx : 40<(polygonMap (BlueReferenceSystem.P 2) ((domainHomeo (BlueReferenceSystem.P 2).n).symm (changeCircle w))).1 := by
      have ht := raw_red_halfspace 1 (by norm_num) le_rfl (zeroDisk,changeCircle w)
      rwa [MiterTube.tube_core] at ht
    rw [hG _ hx] at he'
    unfold moved
    rw [MiterTube.tube_core]
    exact congrArg productCoordinates he'
  let obstacle : Set Sphere3 := range (L.tube (.inl ()))∪range (M.tube (.inl ()))
  let O : Set MiterRibbonHeight.Space := (blueSphere ∘ productCoordinates.symm) ⁻¹' obstacleᶜ
  have ho : IsOpen O := ((isCompact_range (L.continuous_tube (.inl ()))).isClosed.union (isCompact_range (M.continuous_tube (.inl ()))).isClosed).isOpen_compl.preimage (blueSphere_continuous.comp productCoordinates.symm.continuous)
  have hO (w : Circle) : (planarCore BlueRedRibbons.targetFrames w,center (P := panelB.get BlueRedRibbons.tgt) w)∈O := by
    change blueSphere (LinkReferenceTubes.core Figure2IndependentTubes.idxB (.inr ()) w)∉obstacle
    intro h
    change PolygonSphereCharacter.embed blueChart (LinkReferenceTubes.core Figure2IndependentTubes.idxB (.inr ()) w)∈obstacle at h
    rw [← hmcore] at h
    rcases h with ⟨t,ht⟩|⟨t,ht⟩
    · exact (by decide : (.inl () : J)≠.inr ()) (L.component_of_eq (ht.trans (mark w).symm))
    · exact (by decide : (.inl () : J)≠.inr ()) (M.component_of_eq ht)
  obtain ⟨H,h,e,hh,he,hfix,hcore,hsmall⟩ := align (frames 2) BlueRedRibbons.targetFrames P changeCircle D hD hmatch O ho hO source_simple target_simple
  let a := min e (min (ρ/2) (min (σ/2) 1))
  have ha : 0<a := lt_min he (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have haρ : a<ρ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have haσ : a<σ := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith)))
  refine ⟨E,L,M,ρ,σ,G,D,j,H,h,a,hF,hρ,hσ,ha,haρ,haσ,hD,hh,hredtube,?_,?_,hcore,?_⟩
  · intro t; exact hj (.inr ()) t
  · intro p hp; exact hfix p (fun hn => hn hp)
  · intro r hr hra z w
    have hr1 : r≤1 := hra.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    refine ⟨?_,hsmall r hr (hra.trans (min_le_left _ _)) z w⟩
    rw [hG _ (raw_red_halfspace r hr hr1 (z,w))]
    rfl

#print axioms actual_alignment
end KnotGeometry.BlueRedHeightAlignment
