import KnotGeometry.BlueBoxMeshMarks

/-! Assemble the actual independent marked-strip hypotheses from the
full augmented mesh. Only the finite face membership and two mesh
embedding certificates remain to be supplied by the generator. -/
noncomputable section
namespace KnotGeometry.BlueBoxMeshPlanar
open Set PolygonCycle PolygonRealization BlueBoxMeshArcs BlueBoxMeshStrip
open BlueIndependentStripCharts SmoothStripChart IndependentWideStrips
open BlueBoxMeshMarks BlueStripPlanarComparison
open BlueSpliceData Figure2Realizations PlanarMeshGluing PlanarMeshArcTransport
open MarkedProjectionMatching BlueBoxRefinedParameters
set_option maxHeartbeats 1500000

variable (fs : List (Face BlueBoxMeshData.V))
variable (hfs : ∀ f∈stripFaces,f∈fs)
variable (hmarked : ∀ c i,∃ f∈fs,(ids c i).1∈vertices f ∧ (ids c i).2∈vertices f)
variable (G : R2 ≃ₜ R2) (hG : ∀ w : domain fs,G (evaluate RP w.val)=evaluate RQ w.val)

include hmarked hG in
theorem paired_graph : ∀ x : K,G (MarkedProjectionMatching.projected splice A x)=MarkedProjectionMatching.projected panelB B x :=
  graph_comparison G (fun c i t => edge_value fs G hG _ _ (hmarked c i) t)

include hmarked hG hfs in
theorem marked_strip : MarkedStripMap G := by
  refine ⟨?_,strip_image fs hfs G hG,strip_base fs hfs G hG,sides fs hfs G hG,marks fs hfs G hG⟩
  ext p; constructor
  · rintro ⟨_,⟨q,rfl⟩,rfl⟩
    obtain ⟨x,rfl⟩ := A.surjective q
    exact ⟨B x,(paired_graph fs hmarked G hG x).symm⟩
  · rintro ⟨q,rfl⟩
    obtain ⟨x,rfl⟩ := B.surjective q
    exact ⟨_,⟨A x,rfl⟩,paired_graph fs hmarked G hG x⟩

include hmarked hG hfs in
/-- The amended map agrees on every refined graph parameter, and on
an entire neighborhood of the independent smooth box footprint. -/
theorem comparison : ∃ P : R2 ≃ₜ R2,
    (∀ x : K,P (MarkedProjectionMatching.projected splice A x)=MarkedProjectionMatching.projected panelB B x) ∧
    ∀ q : Rect,q.1.val∈Icc (-1/80:ℝ) (81/80) → P (chartA.map q)=chartB.map q := by
  obtain ⟨P,_,hlink,hchart⟩ := BlueStripPlanarComparison.planar_comparison G (marked_strip fs hfs hmarked G hG)
  refine ⟨P,?_,hchart⟩
  intro x
  have hp : MarkedProjectionMatching.projected splice A x∈IndependentWideStrips.projected splice := ⟨A x,rfl⟩
  rw [hlink _ hp]
  exact paired_graph fs hmarked G hG x

include hmarked hG hfs in
theorem comparison_off : ∃ P : R2 ≃ₜ R2,
    (∀ x : K,P (MarkedProjectionMatching.projected splice A x)=MarkedProjectionMatching.projected panelB B x) ∧
    (∀ q : Rect,q.1.val∈Icc (-1/80:ℝ) (81/80) → P (chartA.map q)=chartB.map q) ∧
    (∀ p,G p∉stripB → P p=G p) := by
  obtain ⟨P,_,hlink,hchart,hoff⟩ := BlueStripPlanarComparison.planar_comparison_off G (marked_strip fs hfs hmarked G hG)
  refine ⟨P,?_,hchart,hoff⟩
  intro x
  have hp : MarkedProjectionMatching.projected splice A x∈IndependentWideStrips.projected splice := ⟨A x,rfl⟩
  rw [hlink _ hp]
  exact paired_graph fs hmarked G hG x

#print axioms comparison_off

#print axioms paired_graph
#print axioms marked_strip
#print axioms comparison
end KnotGeometry.BlueBoxMeshPlanar
