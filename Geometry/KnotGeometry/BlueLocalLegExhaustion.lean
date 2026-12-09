import KnotGeometry.BlueExteriorEdges

/-! Exact real-parameter exhaustion of both separated physical legs by
marked mesh arcs. The only subdivisions are at the ramp breakpoints
and the additional marked mesh vertex at y=150. -/
noncomputable section
namespace KnotGeometry.BlueLocalLegExhaustion
open Set PolygonCycle PolygonRealization
open BlueLocalArcPaths BlueSeparatedLegs BlueSeparatedChart
open GraphDisks PanelDisks
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

def arcRange (i : J) : Set R3 := range (sourceArc i)

theorem top_formula (s y : ℝ) (hs : |s|≤1/20) (hy : 190≤y) (hy' : y≤200) :
    flatLeg s y=(30+5*s-(200-y)/10,y,s) := by
  have hr : lowerY s+2≤y := by unfold lowerY; linarith [(abs_le.mp hs).2]
  unfold flatLeg bias
  rw [ramp_one _ _ hr,min_eq_right (by linarith),max_eq_right (by linarith)]
  congr 1; ring

theorem middle_formula (s y : ℝ) (hy : lowerY s+2≤y) (hy' : y≤190) :
    flatLeg s y=(29+5*s,y,s) := by
  unfold flatLeg bias
  rw [ramp_one _ _ hy,min_eq_left (by linarith),max_eq_right zero_le_one]
  congr 1; ring

theorem bottom_formula (s y : ℝ) (hs : |s|≤1/20) (hy : lowerY s≤y) (hy' : y≤lowerY s+2) :
    flatLeg s y=(30+(5*s-1)*((y-lowerY s)/2),y,s) := by
  have h : y≤190 := by unfold lowerY at hy'; linarith [(abs_le.mp hs).2]
  unfold flatLeg bias ramp
  rw [min_eq_left (by linarith),max_eq_right zero_le_one,min_eq_right (by linarith),max_eq_right (by linarith)]

theorem piece_eq (i : J) (s lo hi : ℝ) (hlo : lo≤hi)
    (h : ∀ t : Time,lift sourcePoint sourceZ i t=flatLeg s (lerp hi lo t.val)) :
    physicalLeg s '' Icc lo hi=arcRange i := by
  ext p
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨t,ht⟩ := PanelDisks.mix_exists hi lo y (by simpa [min_eq_right hlo] using hy.1)
      (by simpa [max_eq_left hlo] using hy.2)
    exact ⟨t,by unfold sourceArc physicalLeg; rw [h]; change lerp hi lo t.val=y at ht; rw [ht]⟩
  · rintro ⟨t,rfl⟩
    have ht := lerp_bounds hi lo t
    rw [min_eq_right hlo,max_eq_left hlo] at ht
    exact ⟨_,ht,by unfold sourceArc physicalLeg; rw [h]⟩

-- The following seven formula checks use the exact finite endpoints,
-- not numerical samples at interior parameters.
theorem left_top : physicalLeg (-1/20) '' Icc 190 200=arcRange 1 := by
  apply piece_eq 1 (-1/20) 190 200 (by norm_num)
  intro t
  have h := lerp_bounds (200:ℝ) 190 t
  rw [min_eq_right (by norm_num : (190:ℝ)≤200),max_eq_left (by norm_num : (190:ℝ)≤200)] at h
  rw [top_formula _ _ (abs_le.mpr ⟨by norm_num,by norm_num⟩) h.1 h.2]
  unfold lift xy z
  rw [source_point,source_point]
  change (lerp (119/4:ℝ) (115/4:ℝ) t.val,lerp (200:ℝ) (190:ℝ) t.val,lerp (-1/20:ℝ) (-1/20:ℝ) t.val) = _
  simp only [lerp,lowerY]
  apply Prod.ext <;> try ring

theorem left_middle : physicalLeg (-1/20) '' Icc (2234/23) 190=arcRange 2 := by
  apply piece_eq 2 (-1/20) (2234/23) 190 (by norm_num)
  intro t
  have h := lerp_bounds (190:ℝ) (2234/23) t
  rw [min_eq_right (by norm_num : (2234/23:ℝ)≤190),max_eq_left (by norm_num : (2234/23:ℝ)≤190)] at h
  rw [middle_formula _ _ (by unfold lowerY; linarith [h.1]) h.2]
  unfold lift xy z
  rw [source_point,source_point]
  change (lerp (115/4:ℝ) (115/4:ℝ) t.val,lerp (190:ℝ) (2234/23:ℝ) t.val,lerp (-1/20:ℝ) (-1/20:ℝ) t.val) = _
  simp only [lerp,lowerY]
  apply Prod.ext <;> try ring

theorem left_bottom : physicalLeg (-1/20) '' Icc (2188/23) (2234/23)=arcRange 3 := by
  apply piece_eq 3 (-1/20) (2188/23) (2234/23) (by norm_num)
  intro t
  have h := lerp_bounds (2234/23:ℝ) (2188/23) t
  rw [min_eq_right (by norm_num : (2188/23:ℝ)≤2234/23),max_eq_left (by norm_num : (2188/23:ℝ)≤2234/23)] at h
  rw [bottom_formula _ _ (abs_le.mpr ⟨by norm_num,by norm_num⟩) (by unfold lowerY; linarith [h.1]) (by unfold lowerY; linarith [h.2])]
  unfold lift xy z
  rw [source_point,source_point]
  change (lerp (115/4:ℝ) (30:ℝ) t.val,lerp (2234/23:ℝ) (2188/23:ℝ) t.val,lerp (-1/20:ℝ) (-1/20:ℝ) t.val) = _
  simp only [lerp,lowerY]
  apply Prod.ext <;> try ring

theorem right_top : physicalLeg (1/20) '' Icc 190 200=arcRange 6 := by
  apply piece_eq 6 (1/20) 190 200 (by norm_num)
  intro t
  have h := lerp_bounds (200:ℝ) 190 t
  rw [min_eq_right (by norm_num : (190:ℝ)≤200),max_eq_left (by norm_num : (190:ℝ)≤200)] at h
  rw [top_formula _ _ (abs_le.mpr ⟨by norm_num,by norm_num⟩) h.1 h.2]
  unfold lift xy z
  rw [source_point,source_point]
  change (lerp (121/4:ℝ) (117/4:ℝ) t.val,lerp (200:ℝ) (190:ℝ) t.val,lerp (1/20:ℝ) (1/20:ℝ) t.val) = _
  simp only [lerp,lowerY]
  apply Prod.ext <;> try ring

theorem right_middle1 : physicalLeg (1/20) '' Icc 150 190=arcRange 7 := by
  apply piece_eq 7 (1/20) 150 190 (by norm_num)
  intro t
  have h := lerp_bounds (190:ℝ) 150 t
  rw [min_eq_right (by norm_num : (150:ℝ)≤190),max_eq_left (by norm_num : (150:ℝ)≤190)] at h
  rw [middle_formula _ _ (by unfold lowerY; linarith [h.1]) (by linarith [h.2])]
  unfold lift xy z
  rw [source_point,source_point]
  change (lerp (117/4:ℝ) (117/4:ℝ) t.val,lerp (190:ℝ) (150:ℝ) t.val,lerp (1/20:ℝ) (1/20:ℝ) t.val) = _
  simp only [lerp,lowerY]
  apply Prod.ext <;> try ring

theorem right_middle2 : physicalLeg (1/20) '' Icc (2258/23) 150=arcRange 8 := by
  apply piece_eq 8 (1/20) (2258/23) 150 (by norm_num)
  intro t
  have h := lerp_bounds (150:ℝ) (2258/23) t
  rw [min_eq_right (by norm_num : (2258/23:ℝ)≤150),max_eq_left (by norm_num : (2258/23:ℝ)≤150)] at h
  rw [middle_formula _ _ (by unfold lowerY; linarith [h.1]) (by linarith [h.2])]
  unfold lift xy z
  rw [source_point,source_point]
  change (lerp (117/4:ℝ) (117/4:ℝ) t.val,lerp (150:ℝ) (2258/23:ℝ) t.val,lerp (1/20:ℝ) (1/20:ℝ) t.val) = _
  simp only [lerp,lowerY]
  apply Prod.ext <;> try ring

theorem right_bottom : physicalLeg (1/20) '' Icc (2212/23) (2258/23)=arcRange 9 := by
  apply piece_eq 9 (1/20) (2212/23) (2258/23) (by norm_num)
  intro t
  have h := lerp_bounds (2258/23:ℝ) (2212/23) t
  rw [min_eq_right (by norm_num : (2212/23:ℝ)≤2258/23),max_eq_left (by norm_num : (2212/23:ℝ)≤2258/23)] at h
  rw [bottom_formula _ _ (abs_le.mpr ⟨by norm_num,by norm_num⟩) (by unfold lowerY; linarith [h.1]) (by unfold lowerY; linarith [h.2])]
  unfold lift xy z
  rw [source_point,source_point]
  change (lerp (117/4:ℝ) (30:ℝ) t.val,lerp (2258/23:ℝ) (2212/23:ℝ) t.val,lerp (1/20:ℝ) (1/20:ℝ) t.val) = _
  simp only [lerp,lowerY]
  apply Prod.ext <;> try ring

theorem split_interval (a b c : ℝ) (h : a≤b) (h' : b≤c) : Icc a c=Icc a b∪Icc b c := by
  ext x
  simp only [mem_Icc,mem_union]
  constructor
  · intro hx
    by_cases hh : x≤b
    · exact Or.inl ⟨hx.1,hh⟩
    · exact Or.inr ⟨(lt_of_not_ge hh).le,hx.2⟩
  · rintro (hx|hx)
    · exact ⟨hx.1,hx.2.trans h'⟩
    · exact ⟨h.trans hx.1,hx.2⟩

theorem left_leg : leg zeroTime=arcRange 1∪arcRange 2∪arcRange 3 := by
  have hs : BlueSourceBand.height zeroTime= -1/20 := by norm_num [BlueSourceBand.height,zeroTime]
  unfold leg
  rw [hs,show lowerY (-1/20)=2188/23 by norm_num [lowerY],split_interval _ (2234/23) _ (by norm_num) (by norm_num),
    split_interval (2234/23) 190 200 (by norm_num) (by norm_num),Set.image_union,Set.image_union,left_bottom,left_middle,left_top]
  ac_rfl

theorem right_leg : leg oneTime=arcRange 6∪arcRange 7∪arcRange 8∪arcRange 9 := by
  have hs : BlueSourceBand.height oneTime=1/20 := by norm_num [BlueSourceBand.height,oneTime]
  unfold leg
  rw [hs,show lowerY (1/20)=2212/23 by norm_num [lowerY],split_interval _ (2258/23) _ (by norm_num) (by norm_num),
    split_interval (2258/23) 150 200 (by norm_num) (by norm_num),split_interval 150 190 200 (by norm_num) (by norm_num),
    Set.image_union,Set.image_union,Set.image_union,right_bottom,right_middle2,right_middle1,right_top]
  ac_rfl

#print axioms top_formula
#print axioms middle_formula
#print axioms bottom_formula
#print axioms piece_eq
#print axioms left_leg
#print axioms right_leg
end KnotGeometry.BlueLocalLegExhaustion
