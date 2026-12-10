import KnotGeometry.PlanarMeshMarkedRegion
import KnotGeometry.PlanarMeshSubdividedBoundary

/-! Cover a rectangular strip by its actual labelled mesh. Only the
selected vertices need lie in the square after normalization. The
outer edge balance is the full boundary with its three side cuts. -/
noncomputable section
namespace KnotGeometry.PlanarMeshStripCover
open Set PlanarMeshGluing PlanarMeshCover PlanarMeshSquare
open PlanarMeshSubdividedBoundary PlanarMeshMarkedRegion
open scoped BigOperators

theorem column_mem (x a b c : ℝ) (hab : a≤b) (hbc : b≤c) :
    (x,b)∈segment ℝ (x,a) (x,c) := by
  by_cases he : a=c
  · have hb : b=a := le_antisymm (he ▸ hbc) hab
    rw [hb,← he]; exact left_mem_segment ℝ _ _
  · have hc : 0<c-a := sub_pos.mpr (lt_of_le_of_ne (hab.trans hbc) he)
    rw [segment_eq_image]
    refine ⟨(b-a)/(c-a),⟨div_nonneg (sub_nonneg.mpr hab) hc.le,(div_le_one hc).mpr (sub_le_sub_right hbc _)⟩,?_⟩
    apply Prod.ext <;> change _ = _ <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul] <;> field_simp [hc.ne'] <;> ring

theorem misses_column (p : Point) (x a b : ℝ) (hp : p.1≠x) : p∉segment ℝ (x,a) (x,b) := by
  rw [segment_eq_image]
  rintro ⟨t,ht,he⟩
  apply hp
  rw [← he]
  change (1-t)*x+t*x=x
  ring

theorem column_angles (p : Point) (x a b c : ℝ) (hp : p.1≠x)
    (ha : 0≤a) (hab : a≤b) (hbc : b≤c) (hc : c≤1) :
    angle p ((x,0),(x,a))+angle p ((x,a),(x,b))+angle p ((x,b),(x,c))+angle p ((x,c),(x,1))=
      angle p ((x,0),(x,1)) := by
  have h₀ := angle_split p _ _ _ (column_mem x 0 a 1 ha (hab.trans (hbc.trans hc))) (misses_column p x 0 1 hp)
  have h₁ := angle_split p _ _ _ (column_mem x a b 1 hab (hbc.trans hc)) (misses_column p x a 1 hp)
  have h₂ := angle_split p _ _ _ (column_mem x b c 1 hbc hc) (misses_column p x b 1 hp)
  linarith

def boundaryStrip (a b c d e f : ℝ) : List Edge :=
  [((0,0),(1,0)),((1,0),(1,d)),((1,d),(1,e)),((1,e),(1,f)),((1,f),(1,1)),
   ((1,1),(0,1)),((0,1),(0,c)),((0,c),(0,b)),((0,b),(0,a)),((0,a),(0,0))]

theorem strip_degree (a b c d e f : ℝ) (hl : 0≤a ∧ a≤b ∧ b≤c ∧ c≤1)
    (hr : 0≤d ∧ d≤e ∧ e≤f ∧ f≤1) (p : Point) (hp : p∈openSquare 1) :
    ((boundaryStrip a b c d e f).map (angle p)).sum=2*Real.pi := by
  have h₀ := boundary_degree 1 (by norm_num) p hp
  have h₁ := column_angles p 0 a b c (ne_of_gt hp.1.1) hl.1 hl.2.1 hl.2.2.1 hl.2.2.2
  have h₂ := column_angles p 1 d e f (ne_of_lt hp.1.2) hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  have h₃ := angle_reverse p ((0,0),(0,a))
  have h₄ := angle_reverse p ((0,a),(0,b))
  have h₅ := angle_reverse p ((0,b),(0,c))
  have h₆ := angle_reverse p ((0,c),(0,1))
  have h₇ := angle_reverse p ((0,0),(0,1))
  simp only [boundaryStrip,boundary,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h₀ ⊢
  change angle p ((0,a),(0,0))= -angle p ((0,0),(0,a)) at h₃
  change angle p ((0,b),(0,a))= -angle p ((0,a),(0,b)) at h₄
  change angle p ((0,c),(0,b))= -angle p ((0,b),(0,c)) at h₅
  change angle p ((0,1),(0,c))= -angle p ((0,c),(0,1)) at h₆
  change angle p ((0,1),(0,0))= -angle p ((0,0),(0,1)) at h₇
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem region_square (fs : List (Face V)) (p : V → Point) (bd : List Edge)
    (hbound : ∀ f∈fs,∀ v∈vertices f,p v∈square 1)
    (hbal : balanced (fs.map (physicalTriangle p)) bd)
    (hdeg : ∀ q∈openSquare 1,((bd.map (angle q)).sum)≠0) : region fs p=square 1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨f,hf,hw⟩ := in_face fs ⟨w,hw⟩
    have he : evaluate p w∈evaluate p '' faceDomain (vertices f) := ⟨w,hw,rfl⟩
    rw [face_range] at he
    exact convexHull_min (by rintro _ ⟨v,hv,rfl⟩; exact hbound f hf v hv) ((convex_Icc _ _).prod (convex_Icc _ _)) he
  · have he := closed_cover_of_degree 1 (by norm_num) _ bd hbal hdeg
    rw [← range_hulls] at he
    intro q hq
    obtain ⟨w,rfl⟩ := he hq
    exact ⟨w.val,w.property,rfl⟩

theorem affine_region_image (fs : List (Face V)) (p : V → Point) (a b c d e k : ℝ) :
    region fs (fun v => (affine a b c (p v),affine d e k (p v))) =
      (fun x => (affine a b c x,affine d e k x)) '' region fs p := by
  have hh (w : V → ℝ) (hw : w∈domain fs) : evaluate (fun v => (affine a b c (p v),affine d e k (p v))) w=
      (affine a b c (evaluate p w),affine d e k (evaluate p w)) := by
    obtain ⟨f,hf,hw⟩ := in_face fs ⟨w,hw⟩
    rw [← eval_support _ hw.2]
    apply Prod.ext <;> simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    · exact affine_eval p a b c hw
    · exact affine_eval p d e k hw
  rw [region,region,image_image]
  exact image_congr hh

#print axioms strip_degree
#print axioms region_square
#print axioms affine_region_image
end KnotGeometry.PlanarMeshStripCover
