import KnotGeometry.BlueSmoothBoxes
import KnotGeometry.SmoothThreeLaneGlobal

/-! Independent global extensions of the local smooth box charts. The
comparison agrees with the previous local diffeomorphism on an open
neighborhood of the entire box, for every integer braid. It does not
assert agreement on the complementary polygonal link. -/
noncomputable section
namespace KnotGeometry.BlueGlobalSmoothBoxes
open Set PolygonRealization PolygonCycle SmoothThreeLane BlueSmoothBoxes
open GeometricBraid GeometricBraidBox
open scoped ContDiff

private theorem kA_smooth : ContDiff ℝ ∞ kA := by unfold kA; fun_prop (disch := norm_num)
private theorem hA_smooth : ContDiff ℝ ∞ hA := by unfold hA; fun_prop (disch := norm_num)
private theorem kB_smooth : ContDiff ℝ ∞ kB := by unfold kB; fun_prop (disch := norm_num)
private theorem hB_smooth : ContDiff ℝ ∞ hB := by unfold hB; fun_prop (disch := norm_num)

def globalA : R3 ≃ₜ R3 := (SmoothThreeLaneGlobal.chart kA hA kA_smooth.continuous hA_smooth.continuous).trans coordA
def globalB : R3 ≃ₜ R3 := (SmoothThreeLaneGlobal.chart kB hB kB_smooth.continuous hB_smooth.continuous).trans coordB

def germ : Set R3 := SmoothThreeLaneGlobal.germ kA ∩ SmoothThreeLaneGlobal.germ kB

theorem germ_open : IsOpen germ :=
  (SmoothThreeLaneGlobal.germ_open _ kA_smooth.continuous).inter (SmoothThreeLaneGlobal.germ_open _ kB_smooth.continuous)

theorem box_germ : box⊆germ := fun _ h => ⟨SmoothThreeLaneGlobal.box_germ _ kA_bounds h,SmoothThreeLaneGlobal.box_germ _ kB_bounds h⟩

theorem globalA_value {p : R3} (hp : p∈germ) : globalA p=A p :=
  congrArg coordA (SmoothThreeLaneGlobal.chart_agrees _ _ _ _ hp.1)
theorem globalB_value {p : R3} (hp : p∈germ) : globalB p=B p :=
  congrArg coordB (SmoothThreeLaneGlobal.chart_agrees _ _ _ _ hp.2)

theorem globalA_image {S : Set R3} (hS : S⊆germ) : globalA '' S=A '' S := image_congr (fun _ hp => globalA_value (hS hp))
theorem globalB_image {S : Set R3} (hS : S⊆germ) : globalB '' S=B '' S := image_congr (fun _ hp => globalB_value (hS hp))

def compareGlobal : R3 ≃ₜ R3 := globalA.symm.trans globalB

theorem comparison_value (p : R3) : compareGlobal (globalA p)=globalB p := by
  change globalB (globalA.symm (globalA p))=_
  rw [globalA.symm_apply_apply]

/-- The extension is exactly the earlier independently defined smooth
local map on an open neighborhood, including the closed end faces. -/
theorem germ_agreement {p : R3} (hp : p∈germ) : compareGlobal (globalA p)=BlueSmoothBoxes.compare (globalA p) := by
  have ha : p∈A.source := SmoothThreeLaneGlobal.germ_domain _ hp.1
  rw [comparison_value,globalA_value hp,globalB_value hp]
  change B p=B (A.symm (A p))
  rw [A.left_inv ha]

theorem germ_source : globalA '' germ⊆BlueSmoothBoxes.compare.source := by
  rintro _ ⟨p,hp,rfl⟩
  have ha : p∈A.source := SmoothThreeLaneGlobal.germ_domain _ hp.1
  have hb : p∈B.source := SmoothThreeLaneGlobal.germ_domain _ hp.2
  rw [globalA_value hp]
  change A p∈A.target ∩ A.symm ⁻¹' B.source
  exact ⟨A.mapsTo ha,by rw [mem_preimage,A.left_inv ha]; exact hb⟩

theorem germ_target : globalB '' germ⊆BlueSmoothBoxes.compare.target := by
  rintro _ ⟨p,hp,rfl⟩
  have hs := germ_source ⟨p,hp,rfl⟩
  have he := BlueSmoothBoxes.compare.mapsTo hs
  rwa [← germ_agreement hp,comparison_value] at he

theorem global_smooth : ContDiffOn ℝ ∞ compareGlobal (globalA '' germ) :=
  (compare_smooth.mono germ_source).congr (by rintro _ ⟨p,hp,rfl⟩; exact germ_agreement hp)

theorem global_inv_smooth : ContDiffOn ℝ ∞ compareGlobal.symm (globalB '' germ) := by
  apply (compare_inv_smooth.mono germ_target).congr
  rintro _ ⟨p,hp,rfl⟩
  have he : compareGlobal (globalA p)=globalB p := comparison_value p
  rw [← he,compareGlobal.symm_apply_apply,germ_agreement hp,BlueSmoothBoxes.compare.left_inv (germ_source ⟨p,hp,rfl⟩)]

/-- One global ambient homeomorphism agrees on the entire independently
chosen boxes, all of their subsets, and every fixed-collar braid. -/
theorem compare_image {S : Set R3} (hS : S⊆box) : compareGlobal '' (A '' S)=B '' S := by
  rw [← globalA_image (hS.trans box_germ),← globalB_image (hS.trans box_germ),image_image]
  exact image_congr (fun p _ => comparison_value p)

theorem compare_braid (m : ℤ) (i : Lane) (t : Time) :
    compareGlobal (A (boxStrand m i t.val))=B (boxStrand m i t.val) := by
  have hp := box_germ (braid_inside m i t)
  rw [← globalA_value hp,comparison_value,globalB_value hp]

#print axioms germ_open
#print axioms box_germ
#print axioms globalA_image
#print axioms globalB_image
#print axioms germ_agreement
#print axioms germ_source
#print axioms germ_target
#print axioms global_smooth
#print axioms global_inv_smooth
#print axioms compare_image
#print axioms compare_braid
end KnotGeometry.BlueGlobalSmoothBoxes
