import KnotGeometry.BlueTwistBox

/-! Straighten the isolated oblique strip by an explicit fibre chart.
The two-slope transverse change has a closed-form inverse. This is a
 topological product chart; no smoothness at the slope seam is claimed. -/
noncomputable section
namespace KnotGeometry.BlueTwistProduct
open Set PolygonCycle PolygonRealization Figure2Realizations
open BlueTwistBox BlueTwistSlotMarks BlueSourceExhaustion BlueSeparatedCore
open GeometricBraid GeometricBraidBox
set_option maxHeartbeats 1500000

/-- Separation of the second and third lanes, extended positively. -/
def d (s : ℝ) : ℝ := max 4 (min 6 ((16-2*s)/3))
theorem d_bounds (s : ℝ) : 4≤d s ∧ d s≤6 := ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
theorem d_on (s : Time) : d s.val=(16-2*s.val)/3 := by
  unfold d
  rw [min_eq_right (by linarith [s.property.1]),max_eq_right (by linarith [s.property.2])]

def transverse (s y : ℝ) : ℝ := 1+min (y-50) 0/10+max (y-50) 0/d s
def invTransverse (s v : ℝ) : ℝ := 50+10*min (v-1) 0+d s*max (v-1) 0

theorem transverse_low (s y : ℝ) (hy : y≤50) : transverse s y=(y-40)/10 := by
  unfold transverse
  rw [min_eq_left (by linarith : y-50≤0),max_eq_right (by linarith : y-50≤0),zero_div]
  ring

theorem transverse_high (s y : ℝ) (hy : 50≤y) : transverse s y=1+(y-50)/d s := by
  unfold transverse
  rw [min_eq_right (by linarith : 0≤y-50),max_eq_left (by linarith : 0≤y-50),zero_div,add_zero]

theorem inv_low (s v : ℝ) (hv : v≤1) : invTransverse s v=40+10*v := by
  unfold invTransverse
  rw [min_eq_left (by linarith : v-1≤0),max_eq_right (by linarith : v-1≤0)]
  ring

theorem inv_high (s v : ℝ) (hv : 1≤v) : invTransverse s v=50+d s*(v-1) := by
  unfold invTransverse
  rw [min_eq_right (by linarith : 0≤v-1),max_eq_left (by linarith : 0≤v-1)]
  ring

theorem inv_left (s y : ℝ) : invTransverse s (transverse s y)=y := by
  have hd : 0<d s := by linarith [(d_bounds s).1]
  rcases le_total y 50 with h|h
  · rw [transverse_low s y h,inv_low s _ (by linarith)]
    ring
  · rw [transverse_high s y h,inv_high s _ (by linarith [div_nonneg (sub_nonneg.mpr h) hd.le])]
    field_simp [hd.ne']

theorem inv_right (s v : ℝ) : transverse s (invTransverse s v)=v := by
  have hd : 0<d s := by linarith [(d_bounds s).1]
  rcases le_total v 1 with h|h
  · rw [inv_low s v h,transverse_low s _ (by linarith)]
    ring
  · rw [inv_high s v h,transverse_high s _ (by linarith [mul_nonneg hd.le (sub_nonneg.mpr h)])]
    field_simp [hd.ne']

/-- Smooth polynomial height interpolation through the three lanes. -/
def height (s v : ℝ) : ℝ := 1+v*(v-1)/2*((1-2*s)/15-1)

def chart : R3 ≃ₜ R3 where
  toFun p := (u p,transverse (u p) p.2.1,p.2.2-height (u p) (transverse (u p) p.2.1))
  invFun q := let y := invTransverse q.1 q.2.1
    ((734+2*q.1+3*y)/5,y,q.2.2+height q.1 q.2.1)
  left_inv := by
    rintro ⟨x,y,z⟩
    dsimp only
    rw [inv_left]
    apply Prod.ext
    · unfold u; dsimp; ring
    · exact Prod.ext rfl (by dsimp; ring)
  right_inv := by
    rintro ⟨s,v,z⟩
    dsimp only
    have he : u ((734+2*s+3*invTransverse s v)/5,invTransverse s v,z+height s v)=s := by unfold u; dsimp; ring
    rw [he,inv_right]
    simp
  continuous_toFun := by
    have hd : Continuous d := by unfold d; fun_prop
    have hu : Continuous u := by unfold u; fun_prop
    have ht : Continuous (fun p : R3 => transverse (u p) p.2.1) := by
      unfold transverse
      fun_prop (disch := intro p; exact ne_of_gt (show 0<d (u p) by linarith [(d_bounds (u p)).1]))
    unfold height
    fun_prop
  continuous_invFun := by unfold invTransverse d height; fun_prop

/-- The box includes the entire fixed integer braid model. -/
def modelBox : Set R3 := Icc (0:ℝ) 1 ×ˢ (Icc (-1/10:ℝ) (9/4) ×ˢ Icc (-1:ℝ) 1)

theorem chart_strip (p : R3) (hp : chart p∈modelBox) : p∈strip := by
  have h := chart.symm_apply_apply p
  let q := chart p
  have hs : q.1∈Icc (0:ℝ) 1 := hp.1
  have hv : q.2.1∈Icc (-1/10:ℝ) (9/4) := hp.2.1
  have hu : u p=q.1 := rfl
  refine ⟨hu.symm ▸ hs,?_⟩
  have hy : p.2.1=invTransverse q.1 q.2.1 := (congrArg (fun x : R3 => x.2.1) h).symm
  rw [hy]
  rcases le_total q.2.1 1 with h|h
  · rw [inv_low _ _ h]
    exact ⟨by linarith [hv.1],by linarith⟩
  · rw [inv_high _ _ h]
    have hd : d q.1≤16/3 := by
      rw [show d q.1=(16-2*q.1)/3 from d_on ⟨q.1,hs⟩]
      linarith [hs.1]
    have hb := mul_le_mul hd (show q.2.1-1≤5/4 by linarith [hv.2]) (sub_nonneg.mpr h) (by norm_num : 0≤(16/3:ℝ))
    exact ⟨by linarith [mul_nonneg (show 0≤d q.1 by linarith [(d_bounds q.1).1]) (sub_nonneg.mpr h)],by linarith⟩

theorem physical_chart (i : Slot) (s : Time) : chart (physical i s)=(s.val,lane (laneOf i),0) := by
  change (u (physical i s),transverse (u (physical i s)) (physical i s).2.1,_)=_
  rw [physical_u,physical_formula]
  fin_cases i <;> norm_num [List.getD,lane,laneOf]
  · have hy : (50:ℝ)≤(166-2*s.val)/3 := by linarith [s.property.2]
    have ht : transverse s.val ((166-2*s.val)/3)=2 := by
      rw [transverse_high _ _ hy,d_on]
      have hn : (16-2*s.val)/3≠0 := by linarith [s.property.2]
      rw [show (166-2*s.val)/3-50=(16-2*s.val)/3 by ring,div_self hn]
      norm_num
    rw [ht]
    norm_num [height]
  · rw [transverse_low _ _ (by norm_num)]
    norm_num [height]
  · rw [transverse_low _ _ (by norm_num)]
    norm_num [height]

def straight : Set R3 := range (fun q : Lane×Time => (q.2.val,lane q.1,0))

theorem straight_inside : straight⊆modelBox := by
  rintro _ ⟨⟨i,t⟩,rfl⟩
  have h := lane_bounds i
  exact ⟨t.property,⟨by linarith [h.1],by linarith [h.2]⟩,by norm_num⟩

/-- A genuine product box meeting the complete source survivor in
exactly the three straight model lanes. No unmarked strand enters. -/
theorem source_box : chart '' allSource ∩ modelBox=straight := by
  ext p
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,hb⟩
    have hh : q∈allSource∩strip := ⟨hq,chart_strip q hb⟩
    rw [strip_exhaustion] at hh
    obtain ⟨⟨i,t⟩,rfl⟩ := hh
    exact ⟨(laneOf i,t),(physical_chart i t).symm⟩
  · rintro ⟨⟨i,t⟩,rfl⟩
    obtain ⟨j,rfl⟩ := lane_surjective i
    refine ⟨⟨physical j t,Or.inl (physical_black j t),physical_chart j t⟩,straight_inside ⟨(laneOf j,t),rfl⟩⟩

/-- The compatible B product chart is obtained by transporting the
actual source chart, and matches the independent B core intervals.
No claim is made that this transported chart is smooth. -/
theorem compatible_boxes (H : R3 ≃ₜ R3)
    (hH : ∀ x : BlueSpliceGraphMatching.K,H (linkMap BlueSpliceData.splice (BlueSpliceGraphMatching.A x))=
      linkMap panelB (BlueSpliceGraphMatching.B x)) :
    ∃ G : R3 ≃ₜ R3,∃ B : R3 ≃ₜ R3,
      G '' physicalBlack=component panelB ⟨0,by decide +kernel⟩ ∧
      G '' original 2=component panelB ⟨1,by decide +kernel⟩ ∧
      (∀ p,B (G p)=chart p) ∧
      B '' (component panelB ⟨0,by decide +kernel⟩ ∪ component panelB ⟨1,by decide +kernel⟩) ∩ modelBox=straight ∧
      ∀ i : Slot,∀ t : Time,B (linkMap panelB (sampleLink panelB (slotB i) (time i t)))=(t.val,lane (laneOf i),0) := by
  obtain ⟨G,hb,hr,hm⟩ := BlueTwistSlotMarks.from_marked H hH
  let B := G.symm.trans chart
  have he (p : R3) : B (G p)=chart p := by change chart (G.symm (G p))=_; rw [Homeomorph.symm_apply_apply]
  refine ⟨G,B,hb,hr,he,?_,?_⟩
  · rw [← hb,← hr,← Set.image_union,Set.image_image]
    change (B ∘ G) '' allSource ∩ modelBox=straight
    rw [show B ∘ G=chart from funext he,source_box]
  · intro i t
    rw [← hm i (time i t),he]
    exact physical_chart i t

/-- All integer braid strands stay in the model box and agree on both
fixed end collars; the same chart can be used for every integer. -/
theorem braid_in_box (m : ℤ) (i : Lane) (t : Time) :
    boxStrand m i t.val∈modelBox ∧
    (t.val≤1/4 ∨ 3/4≤t.val → boxStrand m i t.val=(t.val,lane i,0)) := by
  obtain ⟨h0,h1,h2⟩ := box_bounds m i t.val
  refine ⟨?_,?_⟩
  · change t.val∈Icc (0:ℝ) 1 ∧ (boxTrace m i t.val).1∈Icc (-1/10:ℝ) (9/4) ∧ (boxTrace m i t.val).2∈Icc (-1:ℝ) 1
    exact ⟨t.property,⟨by linarith,by linarith⟩,⟨by linarith [(abs_le.mp h2).1],by linarith [(abs_le.mp h2).2]⟩⟩
  · rintro (h|h)
    · exact box_left m i _ h
    · exact box_right m i _ h

#print axioms chart
#print axioms physical_chart
#print axioms source_box
#print axioms compatible_boxes
#print axioms braid_in_box
end KnotGeometry.BlueTwistProduct
