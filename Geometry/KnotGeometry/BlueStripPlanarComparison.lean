import KnotGeometry.IndependentWideStrips

/-! Read the marked-strip properties of a planar mesh map and replace
 its entire central transverse profile by the independent quadratic
 comparison. The amendment is relative to the complete projected link
 and to the exterior of the larger target strip. -/
noncomputable section
namespace KnotGeometry.BlueStripPlanarComparison
open Set PolygonRealization PolygonCycle SmoothStripChart
open BlueIndependentStripCharts IndependentWideStrips
open BlueTwistSlotMarks Figure2Realizations BlueSpliceData


variable (G : R2 ≃ₜ R2)

structure MarkedStripMap : Prop where
  link : G '' projected splice=projected panelB
  strip : G '' stripA=stripB
  base : ∀ p∈stripA,uB (G p)=uA p
  sides : ∀ p : Rect,p.2.val= -b ∨ p.2.val=b → G (affineA (coords p))=affineB (coords p)
  marks : ∀ i : Slot,∀ s : Base,G (chartA.map (lanePoint i s))=chartB.map (lanePoint i s)

variable (hG : MarkedStripMap G)

def image_eq : G '' RelativeChartMotion.image chartA=RelativeChartMotion.image chartB := by
  change G '' range chartA.map=range chartB.map
  rw [rangeA,rangeB]; exact hG.strip

def normalized : Rect ≃ₜ Rect := (RelativeChartMotion.chartHomeo chartA).trans
  ((G.image (RelativeChartMotion.image chartA)).trans ((Homeomorph.setCongr (image_eq G hG)).trans (RelativeChartMotion.chartHomeo chartB).symm))

theorem normalized_value (p : Rect) : chartB.map (normalized G hG p)=G (chartA.map p) := by
  let E := RelativeChartMotion.chartHomeo chartB
  have h := congrArg Subtype.val (E.apply_symm_apply ((Homeomorph.setCongr (image_eq G hG)) ((G.image (RelativeChartMotion.image chartA)) ((RelativeChartMotion.chartHomeo chartA) p))))
  exact h

theorem normalized_base (p : Rect) : (normalized G hG p).1=p.1 := by
  apply Subtype.ext
  rw [← baseB,normalized_value,hG.base _ (rangeA ▸ mem_range_self p),baseA]

theorem normalized_side (p : Rect) (hp : p.2.val= -b ∨ p.2.val=b) : normalized G hG p=p := by
  apply chartB.injective_map
  rw [normalized_value,sideA _ hp,sideB _ hp,hG.sides _ hp]

theorem normalized_mark (i : Slot) (s : Base) : normalized G hG (lanePoint i s)=lanePoint i s := by
  apply chartB.injective_map
  rw [normalized_value,hG.marks]

def weight (s : Base) : ℝ := max 0 (min 1 (min (80*(s.val-s₀)) (80*(s₁-s.val))))
theorem weight_cont : Continuous weight := by unfold weight; fun_prop
theorem weight_bounds (s : Base) : 0≤weight s ∧ weight s≤1 := ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
theorem weight_plateau (s : Base) (hs : s.val∈Icc (-1/80:ℝ) (81/80)) : weight s=1 := by
  have h₀ : 1≤80*(s.val-s₀) := by change (1:ℝ)≤80*(s.val-(-1/40)); linarith [hs.1]
  have h₁ : 1≤80*(s₁-s.val) := by change (1:ℝ)≤80*(41/40-s.val); linarith [hs.2]
  simp [weight,min_eq_left (le_min h₀ h₁)]
theorem weight_ends (s : Base) (hs : s.val=s₀ ∨ s.val=s₁) : weight s=0 := by
  rcases hs with hs|hs
  · unfold weight; rw [hs]; norm_num
  · unfold weight; rw [hs]; norm_num

private theorem outside_rect (p : Rect) (hp : p∉interior) : p.1.val=s₀ ∨ p.1.val=s₁ ∨ p.2.val= -b ∨ p.2.val=b := by
  have hs := p.1.property
  have ht := p.2.property
  change ¬(p.1.val∈Ioo s₀ s₁ ∧ p.2.val∈Ioo (-b) b) at hp
  by_contra hn
  push_neg at hn
  exact hp ⟨⟨lt_of_le_of_ne hs.1 hn.1.symm,lt_of_le_of_ne hs.2 hn.2.1⟩,
    ⟨lt_of_le_of_ne ht.1 hn.2.2.1.symm,lt_of_le_of_ne ht.2 hn.2.2.2⟩⟩

private theorem boundary_fix (p : Rect) (hp : p∉chartB.inside) :
    weight p.1=0 ∨ normalized G hG p=p := by
  rcases outside_rect p hp with h|h|h|h
  · exact Or.inl (weight_ends _ (Or.inl h))
  · exact Or.inl (weight_ends _ (Or.inr h))
  · exact Or.inr (normalized_side G hG p (Or.inl h))
  · exact Or.inr (normalized_side G hG p (Or.inr h))

private theorem inverse_boundary (p : Rect) (hp : p∉chartB.inside) : (normalized G hG).symm p∉chartB.inside := by
  let F := normalized G hG
  have hbase : (F.symm p).1=p.1 := by
    rw [← normalized_base G hG (F.symm p)]
    change (F (F.symm p)).1=p.1
    rw [F.apply_symm_apply]
  have hside (h : p.2.val= -b ∨ p.2.val=b) : F.symm p=p := by
    apply F.injective
    rw [F.apply_symm_apply,normalized_side G hG p h]
  intro hi
  change (F.symm p).1.val∈Ioo s₀ s₁ ∧ (F.symm p).2.val∈Ioo (-b) b at hi
  rcases outside_rect p hp with h|h|h|h
  · rw [hbase,h] at hi; exact (lt_irrefl _ hi.1.1)
  · rw [hbase,h] at hi; exact (lt_irrefl _ hi.1.2)
  · rw [hside (Or.inl h),h] at hi; exact (lt_irrefl _ hi.2.1)
  · rw [hside (Or.inr h),h] at hi; exact (lt_irrefl _ hi.2.2)

private theorem fixes_link_marks (p : Rect) (hp : chartB.map p∈projected panelB) : normalized G hG p=p := by
  have h : chartB.map p∈projected panelB∩stripB := ⟨hp,rangeB ▸ mem_range_self p⟩
  rw [B_exhaustion] at h
  obtain ⟨q,⟨⟨i,s⟩,rfl⟩,hq⟩ := h
  obtain rfl := chartB.injective_map hq
  exact normalized_mark G hG i s

include hG in
/-- A whole-plane homeomorphism with the exact quadratic comparison
 throughout the smaller strip, including its original closed box
 and an open neighborhood. All old projected-link values are retained. -/
theorem planar_comparison : ∃ P : R2 ≃ₜ R2,
    P '' projected splice=projected panelB ∧
    (∀ p∈projected splice,P p=G p) ∧
    ∀ q : Rect,q.1.val∈Icc (-1/80:ℝ) (81/80) → P (chartA.map q)=chartB.map q := by
  let F := normalized G hG
  have hlow (s : Base) : F (s,RelativeFibreBlend.lo (-b) b (by norm_num))=(s,RelativeFibreBlend.lo (-b) b (by norm_num)) := normalized_side G hG _ (Or.inl rfl)
  have hhigh (s : Base) : F (s,RelativeFibreBlend.hi (-b) b (by norm_num))=(s,RelativeFibreBlend.hi (-b) b (by norm_num)) := normalized_side G hG _ (Or.inr rfl)
  obtain ⟨P,hP,hval,_,hlink⟩ := RelativeFibreBlend.relative_comparison (-b) b (by norm_num) F
    (normalized_base G hG) hlow hhigh weight weight_cont weight_bounds chartA chartB G
    (fun p => (normalized_value G hG p).symm) (boundary_fix G hG) (inverse_boundary G hG)
    (projected splice) (projected panelB) hG.link (fixes_link_marks G hG)
  exact ⟨P,hP,hlink,fun q hq => hval q (weight_plateau q.1 hq)⟩

include hG in
theorem planar_comparison_off : ∃ P : R2 ≃ₜ R2,
    P '' projected splice=projected panelB ∧
    (∀ p∈projected splice,P p=G p) ∧
    (∀ q : Rect,q.1.val∈Icc (-1/80:ℝ) (81/80) → P (chartA.map q)=chartB.map q) ∧
    (∀ p,G p∉stripB → P p=G p) := by
  let F := normalized G hG
  have hlow (s : Base) : F (s,RelativeFibreBlend.lo (-b) b (by norm_num))=(s,RelativeFibreBlend.lo (-b) b (by norm_num)) := normalized_side G hG _ (Or.inl rfl)
  have hhigh (s : Base) : F (s,RelativeFibreBlend.hi (-b) b (by norm_num))=(s,RelativeFibreBlend.hi (-b) b (by norm_num)) := normalized_side G hG _ (Or.inr rfl)
  obtain ⟨P,hP,hval,hoff,hlink⟩ := RelativeFibreBlend.relative_comparison (-b) b (by norm_num) F
    (normalized_base G hG) hlow hhigh weight weight_cont weight_bounds chartA chartB G
    (fun p => (normalized_value G hG p).symm) (boundary_fix G hG) (inverse_boundary G hG)
    (projected splice) (projected panelB) hG.link (fixes_link_marks G hG)
  refine ⟨P,hP,hlink,fun q hq => hval q (weight_plateau q.1 hq),?_⟩
  intro p hp
  apply hoff
  intro h
  obtain ⟨q,_,he⟩ := h
  exact hp (rangeB ▸ ⟨q,he⟩)

#print axioms planar_comparison_off

#print axioms normalized_value
#print axioms normalized_base
#print axioms normalized_side
#print axioms normalized_mark
#print axioms planar_comparison
end KnotGeometry.BlueStripPlanarComparison
