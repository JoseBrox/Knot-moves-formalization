import KnotGeometry.SphereFilling
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-! The concrete complex-coordinate sphere used by the geometric
constructions is identified with mathlib's ordinary unit sphere in
Euclidean four-space by a real linear coordinate map. Smoothness is
tested using mathlib's standard sphere atlas, not a pulled-back
filling atlas. -/
noncomputable section
namespace KnotGeometry.StandardSphereCoordinates
open Set Metric
open scoped Manifold ContDiff

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev StandardSphere := ↥(Metric.sphere (0:E4) 1)

def coordLinear : (ℂ × ℂ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun p := ![p.1.re,p.1.im,p.2.re,p.2.im]
  invFun x := ((x 0 : ℂ)+(x 1:ℂ)*Complex.I,(x 2:ℂ)+(x 3:ℂ)*Complex.I)
  left_inv p := by
    apply Prod.ext <;> apply Complex.ext <;> simp
  right_inv x := by
    funext i
    fin_cases i <;> simp
  map_add' p q := by
    funext i
    fin_cases i <;> simp
  map_smul' c p := by
    funext i
    fin_cases i <;> simp

def coord : (ℂ × ℂ) ≃L[ℝ] E4 :=
  coordLinear.toContinuousLinearEquiv.trans (PiLp.continuousLinearEquiv (𝕜 := ℝ) (p := 2) (fun _ : Fin 4 => ℝ)).symm

theorem coord_sq (p : ℂ × ℂ) : ‖coord p‖^2=sumSq p := by
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ i : Fin 4, ‖coordLinear p i‖^2)=sumSq p
  simp [coordLinear,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,
    sumSq,Complex.sq_norm,Complex.normSq_apply] <;> ring

theorem coord_mem_iff (p : ℂ × ℂ) :
    coord p∈Metric.sphere (0:E4) 1 ↔ sumSq p=1 := by
  rw [Metric.mem_sphere,dist_zero_right,← coord_sq]
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    have hh := congrArg Real.sqrt h
    rwa [Real.sqrt_sq (norm_nonneg _),Real.sqrt_one] at hh

def toStandard : Sphere3 ≃ₜ StandardSphere where
  toFun p := ⟨coord p.val,(coord_mem_iff p.val).2 p.property⟩
  invFun q := ⟨coord.symm q.val,(coord_mem_iff (coord.symm q.val)).1 (by
    rw [coord.apply_symm_apply]
    exact q.property)⟩
  left_inv p := Subtype.ext (coord.symm_apply_apply p.val)
  right_inv q := Subtype.ext (coord.apply_symm_apply q.val)
  continuous_toFun := (coord.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (coord.symm.continuous.comp continuous_subtype_val).subtype_mk _

local instance : Fact (Module.finrank ℝ E4=3+1) :=
  ⟨by simp [finrank_euclideanSpace_fin]⟩

theorem standard_val_smooth :
    ContMDiff (𝓡 3) 𝓘(ℝ,ℂ × ℂ) ∞ (fun q : StandardSphere => (toStandard.symm q).val) := by
  exact coord.symm.toContinuousLinearMap.contDiff.contMDiff.comp (contMDiff_coe_sphere (n:=3))

section CodRestrict
variable {A H X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ A H} [IsManifold I ∞ X]

theorem smooth_codRestrict_standard (f : X → Sphere3)
    (hf : ContMDiff I 𝓘(ℝ,ℂ × ℂ) ∞ (fun x => (f x).val)) :
    ContMDiff I (𝓡 3) ∞ (fun x => toStandard (f x)) := by
  exact (coord.toContinuousLinearMap.contDiff.contMDiff.comp hf).codRestrict_sphere
    (fun x => (coord_mem_iff (f x).val).2 (f x).property)
end CodRestrict

#print axioms coordLinear
#print axioms coord
#print axioms coord_sq
#print axioms coord_mem_iff
#print axioms toStandard
#print axioms standard_val_smooth
#print axioms smooth_codRestrict_standard
end KnotGeometry.StandardSphereCoordinates
