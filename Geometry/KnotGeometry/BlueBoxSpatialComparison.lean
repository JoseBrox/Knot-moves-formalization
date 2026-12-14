import KnotGeometry.BlueBoxRefinedHeight
import KnotGeometry.BlueBoxMeshPlanar
import KnotGeometry.BlueActualSpliceComparison

/-! Lift the refined planar comparison to the full spatial box. The
prescribed height difference agrees with every actual link fibre in
the entire closed germ region, so no additional local choice is made. -/
noncomputable section
namespace KnotGeometry.BlueBoxSpatialComparison
open Set PolygonCycle PolygonRealization BlueSpliceData Figure2Realizations
open BlueIndependentStripCharts SmoothStripChart IndependentWideStrips SmoothThreeLane
open BlueGlobalSmoothBoxes BlueBoxRefinedHeight BlueBoxRefinedParameters
open BlueTwistSlotMarks GeometricBraid GeometricBraidBox
open BlueSpliceHeightComparison (productCoordinates)
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

def central : Set Rect := {p | p.1.val∈Icc (-1/80:ℝ) (81/80) ∧ p.2.val∈Icc (-a) a}
def region : Set R2 := chartA.map '' central

theorem central_closed : IsClosed central :=
  (isClosed_Icc.preimage (continuous_subtype_val.comp continuous_fst)).inter
    (isClosed_Icc.preimage (continuous_subtype_val.comp continuous_snd))
theorem region_closed : IsClosed region := ((isCompact_univ.of_isClosed_subset central_closed (subset_univ _)).image chartA.continuous_map).isClosed

def model (p : Rect) (w : ℝ) : R3 := (p.1.val,p.2.val+SmoothStripChart.center,w)

theorem central_germ (p : Rect) (hp : p∈central) (w : ℝ) : model p w∈germ := by
  have ha := kA_wide p.1.val p.1.property
  have hb := kB_wide p.1.val p.1.property
  have ht : -(13/12:ℝ)≤p.2.val ∧ p.2.val≤13/12 := hp.2
  change (BlueSmoothBoxes.kA p.1.val∈Ioo (1/4:ℝ) (11/4) ∧ p.2.val+(21/20:ℝ)∈Ioo (-1/16:ℝ) (9/4)) ∧
    (BlueSmoothBoxes.kB p.1.val∈Ioo (1/4:ℝ) (11/4) ∧ p.2.val+(21/20:ℝ)∈Ioo (-1/16:ℝ) (9/4))
  exact ⟨⟨⟨by linarith [ha.1],by linarith [ha.2]⟩,⟨by linarith [ht.1],by linarith [ht.2]⟩⟩,
    ⟨⟨by linarith [hb.1],by linarith [hb.2]⟩,⟨by linarith [ht.1],by linarith [ht.2]⟩⟩⟩

def flat (p : R2) : R3 := (p.1,p.2,0)
def normalize (p : R2) : R3 := globalA.symm (flat p)
def dz (s v : ℝ) : ℝ := z BlueSmoothBoxes.hB s v-z BlueSmoothBoxes.hA s v
def difference (p : R2) : ℝ := dz (normalize p).1 (normalize p).2.1

theorem difference_cont : Continuous difference := by
  have hc : Continuous normalize := globalA.symm.continuous.comp (by unfold flat; fun_prop)
  unfold difference dz z BlueSmoothBoxes.hA BlueSmoothBoxes.hB
  fun_prop

theorem difference_value (p : Rect) (hp : p∈central) : difference (chartA.map p)=dz p.1.val (p.2.val+SmoothStripChart.center) := by
  let w := -z BlueSmoothBoxes.hA p.1.val (p.2.val+SmoothStripChart.center)
  have he : globalA (model p w)=flat (chartA.map p) := by
    rw [globalA_value (central_germ p hp w),germA p hp.2 w]
    change BlueSmoothBoxes.A (model p w)=flat (projection (BlueSmoothBoxes.A (model p w)))
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · change w+z BlueSmoothBoxes.hA p.1.val (p.2.val+SmoothStripChart.center)=0
        exact neg_add_cancel _
  have hn : normalize (chartA.map p)=model p w := by
    unfold normalize; rw [← he,Homeomorph.symm_apply_apply]
  rw [difference,hn]; rfl

theorem lane_heightA (i : Slot) (s : Base) :
    (linkMap splice (sampleLink splice (slotSplice i) (IndependentWideStrips.timeA i s))).2.2/2=
      z BlueSmoothBoxes.hA s.val ((lanePoint i s).2.val+SmoothStripChart.center) := by
  rw [splice_formula]
  fin_cases i <;> norm_num [IndependentWideStrips.timeA,lanePoint,BlueTwistBox.laneOf,lane,z,BlueSmoothBoxes.hA,List.getD,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> ring

theorem lane_heightB (i : Slot) (s : Base) :
    (linkMap panelB (sampleLink panelB (slotB i) (IndependentWideStrips.timeB i s))).2.2=
      z BlueSmoothBoxes.hB s.val ((lanePoint i s).2.val+SmoothStripChart.center) := by
  rw [IndependentBStrip.slot_formula]
  fin_cases i <;> norm_num [IndependentWideStrips.timeB,lanePoint,BlueTwistBox.laneOf,lane,z,BlueSmoothBoxes.hB,List.getD,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> ring

variable (P : R2 ≃ₜ R2)
variable (hP : ∀ x : K,P (MarkedProjectionMatching.projected splice A x)=MarkedProjectionMatching.projected panelB B x)
variable (hchart : ∀ q : Rect,q.1.val∈Icc (-1/80:ℝ) (81/80) → P (chartA.map q)=chartB.map q)

include hP hchart in
theorem prescribed_agreement (x : K) (hx : MarkedProjectionMatching.projected splice A x∈region) :
    newHeight x-oldHeight x=difference (MarkedProjectionMatching.projected splice A x) := by
  obtain ⟨q,hq,hqv⟩ := hx
  have ha : MarkedProjectionMatching.projected splice A x∈stripA := by rw [← hqv,← rangeA]; exact ⟨q,rfl⟩
  obtain ⟨e,t,_,he⟩ := halfOpenLink splice (A x)
  have ha' : projection (linkMap splice (sampleLink splice e t))∈stripA := by rw [← he]; exact ha
  obtain ⟨i,rfl⟩ := A_slot e t ha'
  obtain ⟨s,rfl⟩ := A_parameter i t ha'
  have hqa : chartA.map (lanePoint i s)=chartA.map q := by
    rw [chartA_lane,hqv,← he]; rfl
  have hqi := chartA.injective_map hqa
  have hb : MarkedProjectionMatching.projected panelB B x=chartB.map q := by
    rw [← hP x,← hqv,hchart q hq.1]
  obtain ⟨f,u,_,hf⟩ := halfOpenLink panelB (B x)
  have hb' : projection (linkMap panelB (sampleLink panelB f u))∈stripB := by
    rw [← hf,← rangeB]; exact ⟨q,hb.symm⟩
  obtain ⟨j,rfl⟩ := B_slot f u hb'
  obtain ⟨r,rfl⟩ := B_parameter j u hb'
  have hqb : chartB.map (lanePoint j r)=chartB.map q := by rw [chartB_lane,← hf]; exact hb
  have hqj := chartB.injective_map hqb
  have h₀ : oldHeight x=z BlueSmoothBoxes.hA q.1.val (q.2.val+SmoothStripChart.center) := by
    unfold oldHeight
    rw [he,lane_heightA]
    change z BlueSmoothBoxes.hA (lanePoint i s).1.val ((lanePoint i s).2.val+SmoothStripChart.center)=_
    rw [hqi]
  have h₁ : newHeight x=z BlueSmoothBoxes.hB q.1.val (q.2.val+SmoothStripChart.center) := by
    unfold newHeight
    rw [hf,lane_heightB]
    change z BlueSmoothBoxes.hB (lanePoint j r).1.val ((lanePoint j r).2.val+SmoothStripChart.center)=_
    rw [hqj]
  rw [h₀,h₁,← hqv,difference_value q hq]
  rfl

include hP hchart in
theorem spatial_lift : ∃ H : (R2×ℝ) ≃ₜ (R2×ℝ),
    (∀ x : K,H (MarkedProjectionMatching.projected splice A x,oldHeight x)=(MarkedProjectionMatching.projected panelB B x,newHeight x)) ∧
    ∀ q : Rect,∀ w : ℝ,q∈central → H (chartA.map q,w)=(chartB.map q,w+dz q.1.val (q.2.val+SmoothStripChart.center)) := by
  obtain ⟨H,hH,hC⟩ := PrescribedHeightShear.ambient_prescribed (MarkedProjectionMatching.projected splice A)
    (MarkedProjectionMatching.projected_continuous splice A) oldHeight newHeight oldHeight_continuous newHeight_continuous
    (fun x y h => difference_fibres x y (by rw [← hP x,← hP y,h])) P region region_closed difference difference_cont
    (prescribed_agreement P hP hchart)
  refine ⟨H,?_,?_⟩
  · intro x; rw [hH,hP]
  · intro q w hq
    rw [hC _ _ ⟨q,hq,rfl⟩,hchart _ hq.1,difference_value q hq]

include hP hchart in
theorem spatial_lift_shear : ∃ (H : (R2×ℝ) ≃ₜ (R2×ℝ)) (D : R2 → ℝ),
    Continuous D ∧
    (∀ x : K,H (MarkedProjectionMatching.projected splice A x,oldHeight x)=(MarkedProjectionMatching.projected panelB B x,newHeight x)) ∧
    (∀ q : Rect,∀ w : ℝ,q∈central → H (chartA.map q,w)=(chartB.map q,w+dz q.1.val (q.2.val+SmoothStripChart.center))) ∧
    ∀ p : R2,∀ w : ℝ,H (p,w)=(P p,w+D p) := by
  obtain ⟨D,hD,hDK,hDC⟩ := PrescribedHeightShear.extend_prescribed (MarkedProjectionMatching.projected splice A)
    (MarkedProjectionMatching.projected_continuous splice A) (fun x => newHeight x-oldHeight x)
    (newHeight_continuous.sub oldHeight_continuous)
    (fun x y h => difference_fibres x y (by rw [← hP x,← hP y,h])) region region_closed difference difference_cont
    (prescribed_agreement P hP hchart)
  let H := (VerticalHeightShear.shear D hD).trans (P.prodCongr (Homeomorph.refl ℝ))
  refine ⟨H,D,hD,?_,?_,fun p w => rfl⟩
  · intro x
    change (P (MarkedProjectionMatching.projected splice A x),oldHeight x+D (MarkedProjectionMatching.projected splice A x))=_
    rw [hP,hDK]; congr 1; ring
  · intro q w hq
    change (P (chartA.map q),w+D (chartA.map q))=_
    rw [hchart _ hq.1,hDC _ ⟨q,hq,rfl⟩,difference_value q hq]

#print axioms spatial_lift_shear

#print axioms region_closed
#print axioms difference_value
#print axioms lane_heightA
#print axioms lane_heightB
#print axioms prescribed_agreement
#print axioms spatial_lift
end KnotGeometry.BlueBoxSpatialComparison
