import KnotGeometry.ActualSmoothPatches
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! A charted smooth manifold on the genuine quotient of two solid
tori. The atlas is pulled back from the ordinary smooth interior
and signed-strip patches, using one common three-dimensional real
model. Compatibility is proved for every pair of charts, not just
for a chosen homeomorphism of the fillings. -/
noncomputable section
namespace KnotGeometry.ActualFillingAtlas
open Set TopologicalSpace FramingCoordinates
open ActualFillingCollar ActualFillingInteriors SmoothFillingTransitions ActualSmoothPatches
open TorusSeamAtlas (OneModel BoundaryModel SeamModel)
open scoped Manifold ContDiff Topology
set_option maxHeartbeats 1500000

local instance : Fact (Module.finrank ℝ ℂ = 1+1) := finrank_real_complex_fact'

abbrev AModel := ℂ × OneModel
abbrev SModel := (OneModel × OneModel) × ℝ
abbrev AH := ModelProd ℂ OneModel
abbrev SH := TorusSeamAtlas.Model
abbrev E := EuclideanSpace ℝ (Fin 3)

def linearA : AModel ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofFinrankEq (by
    change Module.finrank ℝ (ℂ × OneModel)=Module.finrank ℝ E
    simp [Module.finrank_prod,Complex.finrank_real_complex,finrank_euclideanSpace_fin])

def linearS : SModel ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofFinrankEq (by
    change Module.finrank ℝ ((OneModel × OneModel) × ℝ)=Module.finrank ℝ E
    simp [Module.finrank_prod,finrank_euclideanSpace_fin])

section General
variable {X M N K : Type*} [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace K]
variable {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
variable {HA HB HC : Type*} [TopologicalSpace HA] [TopologicalSpace HB] [TopologicalSpace HC]
variable [ChartedSpace HA M] [ChartedSpace HB N] [ChartedSpace HC K]
variable {IA : ModelWithCorners ℝ A HA} {IB : ModelWithCorners ℝ B HB} {IC : ModelWithCorners ℝ C HC}

theorem smooth_trans (p : PartialHomeomorph M N) (q : PartialHomeomorph N K)
    (hp : ContMDiffOn IA IB ∞ p p.source)
    (hq : ContMDiffOn IB IC ∞ q q.source) :
    ContMDiffOn IA IC ∞ (p.trans q) (p.trans q).source := by
  rw [PartialHomeomorph.trans_source]
  exact hq.comp (hp.mono inter_subset_left) inter_subset_right

theorem self_transition_smooth (p : PartialHomeomorph X M) :
    ContMDiffOn IA IA ∞ (p.symm.trans p) (p.symm.trans p).source := by
  apply contMDiffOn_id.congr
  intro y hy
  exact p.right_inv ((show y ∈ p.target ∩ p.symm ⁻¹' p.source from hy).1)

theorem disjoint_transition_smooth (p : PartialHomeomorph X M) (q : PartialHomeomorph X N)
    (h : Disjoint p.source q.source) :
    ContMDiffOn IA IB ∞ (p.symm.trans q) (p.symm.trans q).source := by
  intro y hy
  have hh : y∈p.target ∩ p.symm ⁻¹' q.source := hy
  exact False.elim (Set.disjoint_left.mp h (p.symm_mapsTo hh.1) hh.2)

variable [IsManifold IA ∞ M] [IsManifold IB ∞ N]
variable [IA.Boundaryless] [IB.Boundaryless]

def linearChart (I : ModelWithCorners ℝ A HA) [I.Boundaryless]
    (L : A ≃L[ℝ] E) (x : M) : PartialHomeomorph M E :=
  ((chartAt HA x).trans I.toHomeomorph.toPartialHomeomorph).trans L.toHomeomorph.toPartialHomeomorph

theorem linearChart_source (L : A ≃L[ℝ] E) (x : M) :
    (linearChart IA L x).source=(chartAt HA x).source := by
  simp [linearChart,PartialHomeomorph.trans_source]

theorem linearChart_smooth (L : A ≃L[ℝ] E) (x : M) :
    ContMDiffOn IA 𝓘(ℝ,E) ∞ (linearChart IA L x) (linearChart IA L x).source := by
  unfold linearChart
  apply smooth_trans (IB := 𝓘(ℝ,A))
  · apply smooth_trans (IB := IA)
    · exact contMDiffOn_chart (I := IA) (n := ∞)
    · exact (contMDiff_model (I := IA) (n := ∞)).contMDiffOn
  · exact L.contDiff.contMDiff.contMDiffOn

theorem linearChart_inverse_smooth (L : A ≃L[ℝ] E) (x : M) :
    ContMDiffOn 𝓘(ℝ,E) IA ∞ (linearChart IA L x).symm (linearChart IA L x).target := by
  change ContMDiffOn 𝓘(ℝ,E) IA ∞ (linearChart IA L x).symm (linearChart IA L x).symm.source
  simp only [linearChart,PartialHomeomorph.trans_symm_eq_symm_trans_symm]
  apply smooth_trans (IB := 𝓘(ℝ,A))
  · exact L.symm.contDiff.contMDiff.contMDiffOn
  · apply smooth_trans (IB := IA)
    · apply (contMDiffOn_model_symm (I := IA) (n := ∞)).mono
      rw [IA.range_eq_univ]
      exact subset_univ _
    · exact contMDiffOn_chart_symm (I := IA) (n := ∞)

/-- A pair of independently defined manifold-valued patches produces
compatible vector-valued charts whenever its actual overlap is smooth. -/
theorem chart_transition (p : PartialHomeomorph X M) (q : PartialHomeomorph X N)
    (L : A ≃L[ℝ] E) (L' : B ≃L[ℝ] E) (x : M) (y : N)
    (h : ContMDiffOn IA IB ∞ (p.symm.trans q) (p.symm.trans q).source) :
    ContDiffOn ℝ ∞ ((p.trans (linearChart IA L x)).symm.trans (q.trans (linearChart IB L' y)))
      ((p.trans (linearChart IA L x)).symm.trans (q.trans (linearChart IB L' y))).source := by
  apply contMDiffOn_iff_contDiffOn.mp
  simp only [PartialHomeomorph.trans_symm_eq_symm_trans_symm,PartialHomeomorph.trans_assoc]
  rw [← PartialHomeomorph.trans_assoc p.symm]
  exact smooth_trans _ _ (linearChart_inverse_smooth (IA := IA) L x)
    (smooth_trans _ _ h (linearChart_smooth (IA := IB) L' y))
end General

def chartL (h : Angular) (x : Ambient) : PartialHomeomorph (Q h) E :=
  (leftPatch h).trans (linearChart AmbientModel linearA x)
def chartR (h : Angular) (x : Ambient) : PartialHomeomorph (Q h) E :=
  (rightPatch h).trans (linearChart AmbientModel linearA x)
def chartS (h : Angular) (x : Boundary × ℝ) : PartialHomeomorph (Q h) E :=
  (seamPatch h).trans (linearChart SeamModel linearS x)

def charts (h : Angular) : Set (PartialHomeomorph (Q h) E) :=
  range (chartL h) ∪ range (chartR h) ∪ range (chartS h)

theorem chartL_mem (h : Angular) (x : Ambient) : chartL h x∈charts h :=
  Or.inl (Or.inl (mem_range_self x))
theorem chartR_mem (h : Angular) (x : Ambient) : chartR h x∈charts h :=
  Or.inl (Or.inr (mem_range_self x))
theorem chartS_mem (h : Angular) (x : Boundary × ℝ) : chartS h x∈charts h :=
  Or.inr (mem_range_self x)

theorem chartL_cover (h : Angular) (q : Q h) (hq : q∈(leftPatch h).source) :
    q∈(chartL h (leftPatch h q)).source := by
  rw [chartL,PartialHomeomorph.trans_source,linearChart_source]
  exact ⟨hq,mem_chart_source AH (leftPatch h q)⟩
theorem chartR_cover (h : Angular) (q : Q h) (hq : q∈(rightPatch h).source) :
    q∈(chartR h (rightPatch h q)).source := by
  rw [chartR,PartialHomeomorph.trans_source,linearChart_source]
  exact ⟨hq,mem_chart_source AH (rightPatch h q)⟩
theorem chartS_cover (h : Angular) (q : Q h) (hq : q∈(seamPatch h).source) :
    q∈(chartS h (seamPatch h q)).source := by
  rw [chartS,PartialHomeomorph.trans_source,linearChart_source]
  exact ⟨hq,mem_chart_source SH (seamPatch h q)⟩

def chosenChart (h : Angular) (q : Q h) : PartialHomeomorph (Q h) E := by
  classical
  exact if q∈(leftPatch h).source then chartL h (leftPatch h q)
  else if q∈(rightPatch h).source then chartR h (rightPatch h q)
  else chartS h (seamPatch h q)

theorem chosen_mem (h : Angular) (q : Q h) : chosenChart h q∈charts h := by
  unfold chosenChart
  split_ifs
  · exact chartL_mem _ _
  · exact chartR_mem _ _
  · exact chartS_mem _ _

theorem chosen_source (h : Angular) (q : Q h) : q∈(chosenChart h q).source := by
  unfold chosenChart
  split_ifs with hL hR
  · exact chartL_cover h q hL
  · exact chartR_cover h q hR
  · apply chartS_cover
    have hc : q∈(leftPatch h).source ∪ (rightPatch h).source ∪ (seamPatch h).source := by
      rw [patches_cover]; exact mem_univ q
    rcases hc with (hc|hc)|hc
    · exact False.elim (hL hc)
    · exact False.elim (hR hc)
    · exact hc

instance fillingCharted (h : Angular) : ChartedSpace E (Q h) where
  atlas := charts h
  chartAt := chosenChart h
  mem_chart_source := chosen_source h
  chart_mem_atlas := chosen_mem h

/-- Pairwise compatibility of the actual atlas, with all nine types
of overlaps accounted for. The two opposite interiors do not meet. -/
theorem filling_compatible (h : Boundary ≃ₘ⟮BoundaryModel,BoundaryModel⟯ Boundary)
    (e f : PartialHomeomorph (Q h.toHomeomorph) E)
    (he : e∈charts h.toHomeomorph) (hf : f∈charts h.toHomeomorph) :
    ContDiffOn ℝ ∞ (e.symm.trans f) (e.symm.trans f).source := by
  classical
  rcases he with (⟨x,rfl⟩|⟨x,rfl⟩)|⟨x,rfl⟩ <;>
    rcases hf with (⟨y,rfl⟩|⟨y,rfl⟩)|⟨y,rfl⟩
  · exact chart_transition _ _ linearA linearA x y (self_transition_smooth _)
  · exact chart_transition _ _ linearA linearA x y
      (disjoint_transition_smooth _ _ (interior_patches_disjoint h.toHomeomorph))
  · exact chart_transition _ _ linearA linearS x y (leftToSeam_smooth h)
  · exact chart_transition _ _ linearA linearA x y
      (disjoint_transition_smooth _ _ (interior_patches_disjoint h.toHomeomorph).symm)
  · exact chart_transition _ _ linearA linearA x y (self_transition_smooth _)
  · exact chart_transition _ _ linearA linearS x y (rightToSeam_smooth _)
  · exact chart_transition _ _ linearS linearA x y (leftToSeam_inverse_smooth h)
  · exact chart_transition _ _ linearS linearA x y (rightToSeam_inverse_smooth _)
  · exact chart_transition _ _ linearS linearS x y (self_transition_smooth _)

/-- The actual quotient with its original topology is a smooth
three-dimensional charted manifold for any smooth attaching map. -/
theorem filling_manifold (h : Boundary ≃ₘ⟮BoundaryModel,BoundaryModel⟯ Boundary) :
    IsManifold 𝓘(ℝ,E) ∞ (Q h.toHomeomorph) := by
  apply isManifold_of_contDiffOn
  intro e f he hf
  change e∈charts h.toHomeomorph at he
  change f∈charts h.toHomeomorph at hf
  simpa [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm] using filling_compatible h e f he hf

#print axioms linearA
#print axioms linearS
#print axioms smooth_trans
#print axioms chart_transition
#print axioms fillingCharted
#print axioms filling_compatible
#print axioms filling_manifold
end KnotGeometry.ActualFillingAtlas
