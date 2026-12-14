import KnotGeometry.BlueBoxSpatialComparison

/-! Compose the full independent-box height lift with the actual
separated survivor comparison. The previous physical local move fixes
the entire cylinder over the new wide strip. One global map therefore
compares the two whole links and all independent braid replacements. -/
noncomputable section
namespace KnotGeometry.BlueBoxPhysicalComparison
open Set PolygonCycle PolygonRealization BlueSpliceData Figure2Realizations
open BlueBoxSpatialComparison BlueBoxRefinedHeight BlueBoxRefinedParameters
open BlueIndependentStripCharts SmoothStripChart IndependentWideStrips SmoothThreeLane
open BlueSourceExhaustion BlueSeparatedCore BlueExteriorEdges BlueTwistBox
open BlueSpliceHeightComparison (productCoordinates)
open GeometricBraid GeometricBraidBox
set_option maxHeartbeats 1500000

private theorem component_param (L : Link) (c : Component L) (n : Component L → ℕ)
    (D : ∀ i : Component L,RationalPolygonRefinement.Data (L.get i) (n i)) :
    range (fun q : Domain (n c) => linkMap L (RationalPolygonRefinement.param L n D ⟨c,q⟩))=component L c := by
  ext p; constructor
  · rintro ⟨q,rfl⟩; exact ⟨(D c).curve q,rfl⟩
  · rintro ⟨q,rfl⟩
    refine ⟨(D c).curve.symm q,?_⟩
    change linkMap L ⟨c,(D c).curve ((D c).curve.symm q)⟩=linkMap L ⟨c,q⟩
    rw [Homeomorph.apply_symm_apply]

private theorem strip_off (p : R2) (hp : p∈stripA) : p∉BlueLocalMeshAmbient.boxInterior := by
  have h₁ : (-1/40:ℝ)≤uA p := hp.1.1
  have h₂ : (39:ℝ)≤p.2 := hp.2.1
  unfold uA at h₁
  intro h
  have h₃ : p.1<40 := h.1.2
  linarith

variable (P : R2 ≃ₜ R2)
variable (hP : ∀ x : K,P (MarkedProjectionMatching.projected splice A x)=MarkedProjectionMatching.projected panelB B x)
variable (hchart : ∀ q : Rect,q.1.val∈Icc (-1/80:ℝ) (81/80) → P (chartA.map q)=chartB.map q)

include hP hchart in
theorem comparison_marked : ∃ G : R3 ≃ₜ R3,
    G '' physicalBlack=component panelB ⟨0,by decide +kernel⟩ ∧
    G '' original 2=component panelB ⟨1,by decide +kernel⟩ ∧
    (∀ q : Rect,∀ w : ℝ,q∈central → G (BlueSmoothBoxes.A (model q w))=BlueSmoothBoxes.B (model q w)) ∧
    ∀ q : Domain (count (1:Fin 2)),G (half (linkMap splice (A ⟨1,q⟩)))=linkMap panelB (B ⟨1,q⟩) := by
  obtain ⟨H,hH,hC⟩ := spatial_lift P hP hchart
  let E := productCoordinates.trans (H.trans productCoordinates.symm)
  have he (x : K) : E (half (linkMap splice (A x)))=linkMap panelB (B x) := by
    apply productCoordinates.injective
    change productCoordinates (productCoordinates.symm (H (MarkedProjectionMatching.projected splice A x,oldHeight x)))=_
    rw [Homeomorph.apply_symm_apply,hH]; rfl
  have hc (c : Fin 2) : E '' (half '' component splice c)=component panelB c := by
    rw [← component_param splice c count source,← component_param panelB c count target,← range_comp,← range_comp]
    exact congrArg range (funext (fun q => he ⟨c,q⟩))
  obtain ⟨F,hF,hb,hr⟩ := BlueActualSpliceComparison.relative_comparison
  refine ⟨F.trans E,?_,?_,?_,?_⟩
  · change (fun x => E (F x)) '' physicalBlack=_; rw [← image_image,hb,hc]
  · change (fun x => E (F x)) '' original 2=_; rw [← image_image,hr,hc]
  · intro q w hq
    have ha : chartA.map q=projection (BlueSmoothBoxes.A (model q w)) := germA q hq.2 w
    have hb : chartB.map q=projection (BlueSmoothBoxes.B (model q w)) := germB q hq.2 w
    have hstrip : projection (BlueSmoothBoxes.A (model q w))∈stripA := by rw [← ha,← rangeA]; exact ⟨q,rfl⟩
    change E (F (BlueSmoothBoxes.A (model q w)))=BlueSmoothBoxes.B (model q w)
    rw [hF _ (strip_off _ hstrip)]
    apply productCoordinates.injective
    change productCoordinates (productCoordinates.symm (H (productCoordinates (BlueSmoothBoxes.A (model q w)))))=
      productCoordinates (BlueSmoothBoxes.B (model q w))
    rw [Homeomorph.apply_symm_apply]
    change H (projection (BlueSmoothBoxes.A (model q w)),w+z BlueSmoothBoxes.hA q.1.val (q.2.val+SmoothStripChart.center))=
      (projection (BlueSmoothBoxes.B (model q w)),w+z BlueSmoothBoxes.hB q.1.val (q.2.val+SmoothStripChart.center))
    rw [← ha,← hb,hC _ _ hq]
    congr 1
    unfold dz; ring

  · intro q
    have hm : half (linkMap splice (A ⟨1,q⟩))∈half '' component splice ⟨1,by decide +kernel⟩ :=
      ⟨_,⟨(source ⟨1,by decide +kernel⟩).curve q,rfl⟩,rfl⟩
    rw [BlueTargetExhaustion.target_red] at hm
    change E (F (half (linkMap splice (A ⟨1,q⟩))))=_
    rw [hF _ (red_off _ hm)]
    exact he ⟨1,q⟩

include hP hchart in
theorem comparison : ∃ G : R3 ≃ₜ R3,
    G '' physicalBlack=component panelB ⟨0,by decide +kernel⟩ ∧
    G '' original 2=component panelB ⟨1,by decide +kernel⟩ ∧
    ∀ q : Rect,∀ w : ℝ,q∈central → G (BlueSmoothBoxes.A (model q w))=BlueSmoothBoxes.B (model q w) := by
  obtain ⟨G,hb,hr,h,_⟩ := comparison_marked P hP hchart
  exact ⟨G,hb,hr,h⟩

/-- The full original model box has an open collar inside the matched
germ. In particular every all-integer braid is compared pointwise. -/
theorem box_model (p : R3) (hp : p∈box) : ∃ q : Rect,q∈central ∧ model q p.2.2=p := by
  have hs : p.1∈Icc (0:ℝ) 1 := hp.1
  have ht : p.2.1∈Icc (-1/40:ℝ) (17/8) := hp.2.1
  have h := BlueIndependentStripCharts.original_inside p.1 p.2.1 hs ht
  let q : Rect := (⟨p.1,⟨h.1.1.le,h.1.2.le⟩⟩,⟨p.2.1-SmoothStripChart.center,⟨by change -(6/5:ℝ)≤p.2.1-21/20; linarith [ht.1],by change p.2.1-21/20≤(6/5:ℝ); linarith [ht.2]⟩⟩)
  refine ⟨q,⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,⟨h.2.1.le,h.2.2.le⟩⟩,?_⟩
  change (p.1,p.2.1-SmoothStripChart.center+SmoothStripChart.center,p.2.2)=p
  rw [sub_add_cancel]

include hP hchart in
theorem independent_insertions : ∃ G : R3 ≃ₜ R3,
    G '' physicalBlack=component panelB ⟨0,by decide +kernel⟩ ∧
    G '' original 2=component panelB ⟨1,by decide +kernel⟩ ∧
    (∀ p∈box,G (BlueSmoothBoxes.A p)=BlueSmoothBoxes.B p) ∧
    ∀ m : ℤ,G '' ((allSource \ (BlueSmoothBoxes.A '' box))∪BlueSmoothBoxes.A '' BlueTwistInsertion.braided m)=
      (IndependentBStrip.allB \ (BlueSmoothBoxes.B '' box))∪BlueSmoothBoxes.B '' BlueTwistInsertion.braided m := by
  obtain ⟨G,hb,hr,h⟩ := comparison P hP hchart
  have hg (p : R3) (hp : p∈box) : G (BlueSmoothBoxes.A p)=BlueSmoothBoxes.B p := by
    obtain ⟨q,hq,he⟩ := box_model p hp
    rw [← he]; exact h q p.2.2 hq
  refine ⟨G,hb,hr,hg,?_⟩
  intro m
  have hs : G '' allSource=IndependentBStrip.allB := by unfold allSource IndependentBStrip.allB; rw [image_union,hb,hr]
  have he {S : Set R3} (hS : S⊆box) : G '' (BlueSmoothBoxes.A '' S)=BlueSmoothBoxes.B '' S := by
    rw [image_image]; exact image_congr (fun p hp => hg p (hS hp))
  have hbr : BlueTwistInsertion.braided m⊆box := by rintro _ ⟨q,rfl⟩; exact braid_inside m q.1 q.2
  rw [image_union,image_diff G.injective,hs,he Subset.rfl,he hbr]

include hP hchart in
theorem comparison_shear : ∃ G : R3 ≃ₜ R3,
    G '' physicalBlack=component panelB ⟨0,by decide +kernel⟩ ∧
    G '' original 2=component panelB ⟨1,by decide +kernel⟩ ∧
    (∀ q : Rect,∀ w : ℝ,q∈central → G (BlueSmoothBoxes.A (model q w))=BlueSmoothBoxes.B (model q w)) ∧
    (∀ q : Domain (count (1:Fin 2)),G (half (linkMap splice (A ⟨1,q⟩)))=linkMap panelB (B ⟨1,q⟩)) ∧
    ∃ D : R2 → ℝ,Continuous D ∧ ∀ p : R3,40<p.1 → G p=((P (projection p)).1,(P (projection p)).2,p.2.2+D (projection p)) := by
  obtain ⟨H,D,hD,hH,hC,hS⟩ := spatial_lift_shear P hP hchart
  let E := productCoordinates.trans (H.trans productCoordinates.symm)
  have he (x : K) : E (half (linkMap splice (A x)))=linkMap panelB (B x) := by
    apply productCoordinates.injective
    change productCoordinates (productCoordinates.symm (H (MarkedProjectionMatching.projected splice A x,oldHeight x)))=_
    rw [Homeomorph.apply_symm_apply,hH]; rfl
  have hc (c : Fin 2) : E '' (half '' component splice c)=component panelB c := by
    rw [← component_param splice c count source,← component_param panelB c count target,← range_comp,← range_comp]
    exact congrArg range (funext (fun q => he ⟨c,q⟩))
  obtain ⟨F,hF,hb,hr⟩ := BlueActualSpliceComparison.relative_comparison
  refine ⟨F.trans E,?_,?_,?_,?_,D,hD,?_⟩
  · change (fun x => E (F x)) '' physicalBlack=_; rw [← image_image,hb,hc]
  · change (fun x => E (F x)) '' original 2=_; rw [← image_image,hr,hc]
  · intro q w hq
    have ha : chartA.map q=projection (BlueSmoothBoxes.A (model q w)) := germA q hq.2 w
    have hb : chartB.map q=projection (BlueSmoothBoxes.B (model q w)) := germB q hq.2 w
    have hstrip : projection (BlueSmoothBoxes.A (model q w))∈stripA := by rw [← ha,← rangeA]; exact ⟨q,rfl⟩
    change E (F (BlueSmoothBoxes.A (model q w)))=BlueSmoothBoxes.B (model q w)
    rw [hF _ (strip_off _ hstrip)]
    apply productCoordinates.injective
    change productCoordinates (productCoordinates.symm (H (productCoordinates (BlueSmoothBoxes.A (model q w)))))=
      productCoordinates (BlueSmoothBoxes.B (model q w))
    rw [Homeomorph.apply_symm_apply]
    change H (projection (BlueSmoothBoxes.A (model q w)),w+z BlueSmoothBoxes.hA q.1.val (q.2.val+SmoothStripChart.center))=
      (projection (BlueSmoothBoxes.B (model q w)),w+z BlueSmoothBoxes.hB q.1.val (q.2.val+SmoothStripChart.center))
    rw [← ha,← hb,hC _ _ hq]
    congr 1
    unfold dz; ring

  · intro q
    have hm : half (linkMap splice (A ⟨1,q⟩))∈half '' component splice ⟨1,by decide +kernel⟩ :=
      ⟨_,⟨(source ⟨1,by decide +kernel⟩).curve q,rfl⟩,rfl⟩
    rw [BlueTargetExhaustion.target_red] at hm
    change E (F (half (linkMap splice (A ⟨1,q⟩))))=_
    rw [hF _ (red_off _ hm)]
    exact he ⟨1,q⟩
  · intro p hp
    change E (F p)=_
    rw [hF _ (by intro h; exact (not_lt_of_ge hp.le) h.1.2)]
    change productCoordinates.symm (H (productCoordinates p))=_
    change productCoordinates.symm (H (projection p,p.2.2))=_
    rw [hS]
    rfl

#print axioms comparison_shear

#print axioms comparison_marked
#print axioms comparison
#print axioms box_model
#print axioms independent_insertions
end KnotGeometry.BlueBoxPhysicalComparison
