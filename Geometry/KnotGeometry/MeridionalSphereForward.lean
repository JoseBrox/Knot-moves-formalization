import KnotGeometry.CorrectedMeridionalSphere
import KnotGeometry.ActualFillingRotation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The forward sphere map is smooth in the independently constructed
global filling atlas. The two ordinary interior formulas are smooth;
at the seam the signed collar has a single smooth formula on both
sides. This proves ambient smoothness, to be cod-restricted using
the ordinary standard sphere atlas separately. -/
noncomputable section
namespace KnotGeometry.MeridionalSphereForward
open Set Filter
open scoped Manifold ContDiff Topology
open ActualFillingCollar ActualFillingInteriors ActualSmoothPatches
open ActualFillingAtlas ActualFillingRotation SmoothFillingTransitions
open TorusSeamAtlas (BoundaryModel SeamModel boundarySwap)
open CorrectedMeridionalSphere SmoothRadialDisk

local instance : Fact (Module.finrank ℝ ℂ = 1+1) := finrank_real_complex_fact'
local instance : IsManifold 𝓘(ℝ,E) ∞ (Q h) := filling_manifold boundarySwap

theorem sumSq_smooth : ContDiff ℝ ∞ sumSq := by
  have h₁ : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1) := contDiff_fst
  have h₂ : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.2) := contDiff_snd
  exact (h₁.norm_sq ℝ).add (h₂.norm_sq ℝ)

theorem normalized_smoothAt (p : ℂ × ℂ) (hp : 0<sumSq p) :
    ContDiffAt ℝ ∞ normalizedVector p := by
  have hr := sumSq_smooth.contDiffAt.sqrt hp.ne'
  exact (hr.inv (Real.sqrt_pos.2 hp).ne').smul contDiffAt_id

def leftFormula (p : Ambient) : ℂ × ℂ := normalizedVector (p.1,p.2.val)
def rightFormula (p : Ambient) : ℂ × ℂ := normalizedVector (p.2.val,radial p.1)
def seamFormula (p : Boundary × ℝ) : ℂ × ℂ :=
  normalizedVector ((1-p.2) • p.1.2.val,p.1.1.val)

theorem coe_second_smooth :
    ContMDiff AmbientModel 𝓘(ℝ,ℂ) ∞ (fun p : Ambient => p.2.val) :=
  (contMDiff_coe_sphere (n:=1)).comp contMDiff_snd

theorem leftFormula_smooth : ContMDiff AmbientModel 𝓘(ℝ,ℂ × ℂ) ∞ leftFormula := by
  intro p
  have hp : 0<sumSq (p.1,p.2.val) := by
    rw [sumSq,circleNorm]
    positivity
  have hpair : ContMDiff AmbientModel 𝓘(ℝ,ℂ × ℂ) ∞ (fun x : Ambient => (x.1,x.2.val)) :=
    by simpa only [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] using (contMDiff_fst.prodMk coe_second_smooth)
  exact (normalized_smoothAt _ hp).contMDiffAt.comp p hpair.contMDiffAt

theorem rightFormula_smoothOn :
    ContMDiffOn AmbientModel 𝓘(ℝ,ℂ × ℂ) ∞ rightFormula interiorSet := by
  intro p hp
  have hp' : ‖p.1‖<1 := hp
  have hh : ContMDiffAt AmbientModel 𝓘(ℝ,ℂ) ∞ (fun x : Ambient => radial x.1) p :=
    (radial_smoothAt _ (by linarith)).contMDiffAt.comp p contMDiff_fst.contMDiffAt
  have hpair : ContMDiffAt AmbientModel 𝓘(ℝ,ℂ × ℂ) ∞
      (fun x : Ambient => (x.2.val,radial x.1)) p :=
    by simpa only [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] using (coe_second_smooth.contMDiffAt.prodMk hh)
  have hpos : 0<sumSq (p.2.val,radial p.1) := by
    rw [sumSq,circleNorm]
    positivity
  exact ((normalized_smoothAt _ hpos).contMDiffAt.comp p hpair).contMDiffWithinAt

theorem seamFormula_smooth :
    ContMDiff SeamModel 𝓘(ℝ,ℂ × ℂ) ∞ seamFormula := by
  have ha : ContMDiff SeamModel 𝓘(ℝ,ℂ) ∞ (fun p : Boundary × ℝ => p.1.1.val) :=
    (contMDiff_coe_sphere (n:=1)).comp (contMDiff_fst.comp contMDiff_fst)
  have hb : ContMDiff SeamModel 𝓘(ℝ,ℂ) ∞ (fun p : Boundary × ℝ => p.1.2.val) :=
    (contMDiff_coe_sphere (n:=1)).comp (contMDiff_snd.comp contMDiff_fst)
  have ht : ContMDiff SeamModel 𝓘(ℝ,ℝ) ∞ (fun p : Boundary × ℝ => 1-p.2) :=
    contMDiff_const.sub contMDiff_snd
  have hpair : ContMDiff SeamModel 𝓘(ℝ,ℂ × ℂ) ∞
      (fun p : Boundary × ℝ => ((1-p.2) • p.1.2.val,p.1.1.val)) :=
    by simpa only [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] using ((ht.smul hb).prodMk ha)
  intro p
  have hp : 0<sumSq ((1-p.2) • p.1.2.val,p.1.1.val) := by
    rw [seam_vector_sumSq]
    positivity
  exact (normalized_smoothAt _ hp).contMDiffAt.comp p hpair.contMDiffAt

theorem left_coordinate (q : Q h) (hq : q∈(leftPatch h).source) :
    (correctedSphere q).val=leftFormula (leftPatch h q) := by
  rw [leftPatch_source] at hq
  obtain ⟨x,rfl⟩ := hq
  rw [leftPatch_apply]
  exact corrected_left x.val

theorem right_coordinate (q : Q h) (hq : q∈(rightPatch h).source) :
    (correctedSphere q).val=rightFormula (rightPatch h q) := by
  rw [rightPatch_source] at hq
  obtain ⟨x,rfl⟩ := hq
  rw [rightPatch_apply]
  exact corrected_right x.val

theorem seam_coordinate_actual (q : Q h) (hq : q∈(seamPatch h).source) :
    seamPatch h q=signed h q := by
  rw [seamPatch_source] at hq
  exact seamPatch_apply h ⟨q,hq⟩

theorem seam_coordinate (q : Q h) (hq : q∈(seamPatch h).source)
    (ht : -(1/4:ℝ)≤(seamPatch h q).2) :
    (correctedSphere q).val=seamFormula (seamPatch h q) := by
  have hq' : q∈collarSet h := (seamPatch_source h) ▸ hq
  let p := toStrip h ⟨q,hq'⟩
  have he : fromStripRaw h p=q := congrArg Subtype.val (collar_inverse h ⟨q,hq'⟩)
  have hp : p.val=seamPatch h q := (seam_coordinate_actual q hq).symm
  have ht' : -(1/4:ℝ)≤p.val.2 := by rw [hp]; exact ht
  have hv := corrected_strip_value p ht'
  rw [he,hp] at hv
  exact hv

theorem noninterior_signed_zero (q : Q h) :
    q∉(leftPatch h).source → q∉(rightPatch h).source → (signed h q).2=0 := by
  refine Quot.inductionOn q ?_
  intro s
  cases s with
  | inl x =>
    intro hL hR
    rw [leftPatch_source] at hL
    have hn : ¬‖x.1.val‖<1 := fun hh => hL ⟨⟨x,hh⟩,rfl⟩
    change (signed h (left h x)).2=0
    rw [signed_left]
    exact sub_eq_zero.mpr (le_antisymm (diskNorm x.1) (le_of_not_gt hn)).symm
  | inr x =>
    intro hL hR
    rw [rightPatch_source] at hR
    have hn : ¬‖x.1.val‖<1 := fun hh => hR ⟨⟨x,hh⟩,rfl⟩
    change (signed h (right h x)).2=0
    rw [signed_right]
    exact sub_eq_zero.mpr (le_antisymm (diskNorm x.1) (le_of_not_gt hn))

theorem corrected_ambient_smooth :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ × ℂ) ∞ (fun q : Q h => (correctedSphere q).val) := by
  have hLp := patch_smooth (leftPatch h) linearA (chartL_mem h)
  have hRp := patch_smooth (rightPatch h) linearA (chartR_mem h)
  have hSp := patch_smooth (seamPatch h) linearS (chartS_mem h)
  have hL : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℂ × ℂ) ∞
      (fun q : Q h => (correctedSphere q).val) (leftPatch h).source :=
    (leftFormula_smooth.contMDiffOn.comp hLp (t:=univ) (fun _ _ => mem_univ _)).congr left_coordinate
  have hR : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℂ × ℂ) ∞
      (fun q : Q h => (correctedSphere q).val) (rightPatch h).source :=
    (rightFormula_smoothOn.comp hRp (by
      intro q hq
      rw [← rightPatch_target h]
      exact (rightPatch h).map_source hq)).congr right_coordinate
  intro q
  by_cases hqL : q∈(leftPatch h).source
  · exact hL.contMDiffAt ((leftPatch h).open_source.mem_nhds hqL)
  by_cases hqR : q∈(rightPatch h).source
  · exact hR.contMDiffAt ((rightPatch h).open_source.mem_nhds hqR)
  have hcov : q∈(leftPatch h).source∪(rightPatch h).source∪(seamPatch h).source := by
    rw [patches_cover]; exact mem_univ q
  have hqS : q∈(seamPatch h).source := by
    rcases hcov with (h|h)|h
    · exact (hqL h).elim
    · exact (hqR h).elim
    · exact h
  have hzero : (seamPatch h q).2=0 := by
    rw [seam_coordinate_actual q hqS]
    exact noninterior_signed_zero q hqL hqR
  have hsn := (seamPatch h).open_source.mem_nhds hqS
  have hs := hSp.contMDiffAt hsn
  have hn : ∀ᶠ y in 𝓝 q, -(1/4:ℝ)<(seamPatch h y).2 :=
    (continuous_snd.continuousAt.comp hs.continuousAt).eventually
      (Ioi_mem_nhds (by change -(1/4:ℝ)<(seamPatch h q).2; rw [hzero]; norm_num))
  apply (seamFormula_smooth.contMDiffAt.comp q hs).congr_of_eventuallyEq
  filter_upwards [hsn,hn] with y hy ht
  exact seam_coordinate y hy ht.le

#print axioms sumSq_smooth
#print axioms normalized_smoothAt
#print axioms coe_second_smooth
#print axioms leftFormula_smooth
#print axioms rightFormula_smoothOn
#print axioms seamFormula_smooth
#print axioms left_coordinate
#print axioms right_coordinate
#print axioms seam_coordinate_actual
#print axioms seam_coordinate
#print axioms noninterior_signed_zero
#print axioms corrected_ambient_smooth
end KnotGeometry.MeridionalSphereForward
