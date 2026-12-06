import KnotGeometry.MeridionalInverseCoordinates
import KnotGeometry.MeridionalSphereForward
import KnotGeometry.StandardSphereCoordinates

/-! Smoothness of the inverse meridional map into the independently
defined filling atlas, measured in the ordinary mathlib unit sphere
atlas. The local inverse formulas are proved on the actual patches.
In particular, the seam formula uses a single norm ratio, not a
piecewise choice of the larger radius. -/
noncomputable section
namespace KnotGeometry.MeridionalSphereInverse
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open CorrectedMeridionalSphere MeridionalInverseCoordinates
open ActualFillingCollar ActualFillingInteriors ActualSmoothPatches
open ActualFillingAtlas ActualFillingRotation SmoothFillingTransitions
open TorusSeamAtlas (BoundaryModel SeamModel boundarySwap)
open StandardSphereCoordinates SmoothRadialInverse
open SolidTorusExtension (unitFactor)

local instance : Fact (Module.finrank ℝ ℂ = 1+1) := finrank_real_complex_fact'
local instance : IsManifold 𝓘(ℝ,E) ∞ (Q h) := filling_manifold boundarySwap
local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨by simp [finrank_euclideanSpace_fin]⟩

def nonzero : Opens ℂ :=
  ⟨{z | z≠0},(isClosed_eq continuous_id continuous_const).isOpen_compl⟩

theorem direction_smoothAt (z : ℂ) (hz : z≠0) :
    ContMDiffAt 𝓘(ℝ,ℂ) (𝓡 1) ∞ direction z := by
  have hn : ContDiffOn ℝ ∞ (fun w : ℂ => ‖w‖) {w | w≠0} :=
    fun w hw => (contDiffAt_norm ℝ hw).contDiffWithinAt
  have hu : ContDiffOn ℝ ∞ (fun w : ℂ => ‖w‖⁻¹ • w) {w | w≠0} :=
    (hn.inv (fun w hw => norm_ne_zero_iff.mpr hw)).smul contDiffOn_id
  have hnorm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (fun w : nonzero => ‖w.val‖⁻¹ • w.val) :=
    hu.contMDiffOn.comp_contMDiff contMDiff_subtype_val (fun w => w.property)
  have he (w : nonzero) : ‖w.val‖⁻¹ • w.val=(direction w.val).val := by
    rw [direction,dif_neg (show w.val≠0 from w.property)]
    change ‖w.val‖⁻¹ • w.val=w.val/(‖w.val‖:ℂ)
    rw [Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
  have hm (w : nonzero) : ‖w.val‖⁻¹ • w.val∈Metric.sphere (0:ℂ) 1 := by
    rw [he]
    exact (direction w.val).property
  have hd : ContMDiff 𝓘(ℝ,ℂ) (𝓡 1) ∞ (fun w : nonzero => direction w.val) := by
    convert hnorm.codRestrict_sphere (n:=1) hm using 1
    funext w
    apply Subtype.ext
    exact (he w).symm
  exact (contMDiffAt_subtype_iff (x:=⟨z,hz⟩)).mp (hd ⟨z,hz⟩)

theorem left_inverse_smoothAt (p : ℂ × ℂ) (hp : p.2≠0) :
    ContMDiffAt 𝓘(ℝ,ℂ × ℂ) AmbientModel ∞ leftInverse p := by
  have hn : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ => ‖x.2‖) p :=
    (contDiffAt_norm ℝ hp).comp p contDiff_snd.contDiffAt
  have hc : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ => ‖x.2‖⁻¹ • x.1) p :=
    (hn.inv (norm_ne_zero_iff.mpr hp)).smul contDiff_fst.contDiffAt
  have hd : ContMDiffAt 𝓘(ℝ,ℂ × ℂ) (𝓡 1) ∞ (fun x : ℂ × ℂ => direction x.2) p :=
    (direction_smoothAt p.2 hp).comp p contDiff_snd.contDiffAt.contMDiffAt
  exact hc.contMDiffAt.prodMk hd

theorem right_inverse_smoothAt (p : ℂ × ℂ) (hp : p.1≠0)
    (hr : ‖‖p.1‖⁻¹ • p.2‖<1) :
    ContMDiffAt 𝓘(ℝ,ℂ × ℂ) AmbientModel ∞ rightInverse p := by
  have hn : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ => ‖x.1‖) p :=
    (contDiffAt_norm ℝ hp).comp p contDiff_fst.contDiffAt
  have hc : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ => ‖x.1‖⁻¹ • x.2) p :=
    (hn.inv (norm_ne_zero_iff.mpr hp)).smul contDiff_snd.contDiffAt
  have he : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ => unradial (‖x.1‖⁻¹ • x.2)) p :=
    by
      have hu : ContDiffAt ℝ ∞ unradial (‖p.1‖⁻¹ • p.2) := unradial_smoothAt _ hr
      exact hu.comp p hc
  have hd : ContMDiffAt 𝓘(ℝ,ℂ × ℂ) (𝓡 1) ∞ (fun x : ℂ × ℂ => direction x.1) p :=
    (direction_smoothAt p.1 hp).comp p contDiff_fst.contDiffAt.contMDiffAt
  exact he.contMDiffAt.prodMk hd

theorem seam_inverse_smoothAt (p : ℂ × ℂ) (ha : p.1≠0) (hb : p.2≠0) :
    ContMDiffAt 𝓘(ℝ,ℂ × ℂ) SeamModel ∞ seamInverse p := by
  have hna : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ => ‖x.1‖) p :=
    (contDiffAt_norm ℝ ha).comp p contDiff_fst.contDiffAt
  have hnb : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ => ‖x.2‖) p :=
    (contDiffAt_norm ℝ hb).comp p contDiff_snd.contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ => 1-‖x.1‖/‖x.2‖) p :=
    contDiffAt_const.sub (hna.div hnb (norm_ne_zero_iff.mpr hb))
  have hda : ContMDiffAt 𝓘(ℝ,ℂ × ℂ) (𝓡 1) ∞ (fun x : ℂ × ℂ => direction x.1) p :=
    (direction_smoothAt p.1 ha).comp p contDiff_fst.contDiffAt.contMDiffAt
  have hdb : ContMDiffAt 𝓘(ℝ,ℂ × ℂ) (𝓡 1) ∞ (fun x : ℂ × ℂ => direction x.2) p :=
    (direction_smoothAt p.2 hb).comp p contDiff_snd.contDiffAt.contMDiffAt
  exact (hdb.prodMk hda).prodMk hr.contMDiffAt

def inverseMap : StandardSphere ≃ₜ Q h :=
  toStandard.symm.trans correctedSphere.symm

def valMap (x : StandardSphere) : ℂ × ℂ := (toStandard.symm x).val

theorem val_inverse (x : StandardSphere) :
    (correctedSphere (inverseMap x)).val=valMap x :=
  congrArg Subtype.val (correctedSphere.apply_symm_apply (toStandard.symm x))

section Patch
variable {M A HA : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace M] [TopologicalSpace HA] [ChartedSpace HA M]
  {I : ModelWithCorners ℝ A HA}

theorem inverse_patch_smooth (p : PartialHomeomorph (Q h) M) (x : StandardSphere)
    (hx : inverseMap x∈p.source)
    (hp : ContMDiffOn I 𝓘(ℝ,E) ∞ p.symm p.target)
    (hc : ContMDiffAt (𝓡 3) I ∞ (fun y => p (inverseMap y)) x) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ,E) ∞ inverseMap x := by
  have hh := (hp.contMDiffAt (p.open_target.mem_nhds (p.map_source hx))).comp x hc
  apply hh.congr_of_eventuallyEq
  have hn : ∀ᶠ y in 𝓝 x, inverseMap y∈p.source :=
    inverseMap.continuous.continuousAt.eventually (p.open_source.mem_nhds hx)
  filter_upwards [hn] with y hy
  exact (p.left_inv hy).symm
end Patch

theorem inverse_smooth :
    ContMDiff (𝓡 3) 𝓘(ℝ,E) ∞ inverseMap := by
  intro x
  let q := inverseMap x
  by_cases hL : q∈(leftPatch h).source
  · have hne : (valMap x).2≠0 := by
      rw [← val_inverse]
      obtain ⟨y,hy⟩ := (show q∈range (leftInner h) from (leftPatch_source h) ▸ hL)
      change (correctedSphere q).val.2≠0
      rw [← hy]
      exact left_second_ne y.val
    apply inverse_patch_smooth (leftPatch h) x hL
      (patch_inverse_smooth (leftPatch h) linearA (chartL_mem h))
    have hc := (left_inverse_smoothAt (valMap x) hne).comp x standard_val_smooth.contMDiffAt
    apply hc.congr_of_eventuallyEq
    have hn : ∀ᶠ y in 𝓝 x, inverseMap y∈(leftPatch h).source :=
      inverseMap.continuous.continuousAt.eventually ((leftPatch h).open_source.mem_nhds hL)
    filter_upwards [hn] with y hy
    change leftPatch h (inverseMap y)=leftInverse (valMap y)
    rw [← val_inverse]
    exact (left_patch_recover _ hy).symm
  by_cases hR : q∈(rightPatch h).source
  · obtain ⟨y,hy⟩ := (show q∈range (rightInner h) from (rightPatch_source h) ▸ hR)
    have hne : (valMap x).1≠0 := by
      rw [← val_inverse]
      change (correctedSphere q).val.1≠0
      rw [← hy]
      exact right_first_ne y.val
    have hr : ‖‖(valMap x).1‖⁻¹ • (valMap x).2‖<1 := by
      rw [← val_inverse]
      change ‖‖(correctedSphere q).val.1‖⁻¹ • (correctedSphere q).val.2‖<1
      rw [← hy]
      exact right_ratio_inner y
    apply inverse_patch_smooth (rightPatch h) x hR
      (patch_inverse_smooth (rightPatch h) linearA (chartR_mem h))
    have hc := (right_inverse_smoothAt (valMap x) hne hr).comp x standard_val_smooth.contMDiffAt
    apply hc.congr_of_eventuallyEq
    have hn : ∀ᶠ y in 𝓝 x, inverseMap y∈(rightPatch h).source :=
      inverseMap.continuous.continuousAt.eventually ((rightPatch h).open_source.mem_nhds hR)
    filter_upwards [hn] with y hy
    change rightPatch h (inverseMap y)=rightInverse (valMap y)
    rw [← val_inverse]
    exact (right_patch_recover _ hy).symm
  have hcov : q∈(leftPatch h).source∪(rightPatch h).source∪(seamPatch h).source := by
    rw [patches_cover]; exact mem_univ q
  have hS : q∈(seamPatch h).source := by
    rcases hcov with (h'|h')|h'
    · exact (hL h').elim
    · exact (hR h').elim
    · exact h'
  have hz : (seamPatch h q).2=0 := by
    rw [seam_patch_actual q hS]
    exact MeridionalSphereForward.noninterior_signed_zero q hL hR
  have hne : (valMap x).1≠0 ∧ (valMap x).2≠0 := by
    rw [← val_inverse]
    exact seam_patch_nonzero q hS (by rw [hz]; norm_num)
  apply inverse_patch_smooth (seamPatch h) x hS
    (patch_inverse_smooth (seamPatch h) linearS (chartS_mem h))
  have hc := (seam_inverse_smoothAt (valMap x) hne.1 hne.2).comp x standard_val_smooth.contMDiffAt
  apply hc.congr_of_eventuallyEq
  have hn : ∀ᶠ y in 𝓝 x, inverseMap y∈(seamPatch h).source :=
    inverseMap.continuous.continuousAt.eventually ((seamPatch h).open_source.mem_nhds hS)
  have hs := (patch_smooth (seamPatch h) linearS (chartS_mem h)).contMDiffAt
    ((seamPatch h).open_source.mem_nhds hS)
  have hs' : ContinuousAt (fun z : Q h => (seamPatch h z).2) (inverseMap x) :=
    continuous_snd.continuousAt.comp hs.continuousAt
  have hsc : ContinuousAt (fun y : StandardSphere => (seamPatch h (inverseMap y)).2) x :=
    hs'.comp (inverseMap.continuous.continuousAt : ContinuousAt inverseMap x)
  have ht : ∀ᶠ y in 𝓝 x, -(1/4:ℝ)<(seamPatch h (inverseMap y)).2 :=
    hsc.eventually (Ioi_mem_nhds (by change -(1/4:ℝ)<(seamPatch h q).2; rw [hz]; norm_num))
  filter_upwards [hn,ht] with y hy hy'
  change seamPatch h (inverseMap y)=seamInverse (valMap y)
  rw [← val_inverse]
  exact (seam_patch_recover _ hy hy'.le).symm

theorem forward_smooth :
    ContMDiff 𝓘(ℝ,E) (𝓡 3) ∞ (correctedSphere.trans toStandard) :=
  smooth_codRestrict_standard correctedSphere MeridionalSphereForward.corrected_ambient_smooth

def standardMeridionalDiffeomorph : Q h ≃ₘ⟮𝓘(ℝ,E),𝓡 3⟯ StandardSphere where
  toEquiv := (correctedSphere.trans toStandard).toEquiv
  contMDiff_toFun := forward_smooth
  contMDiff_invFun := inverse_smooth

/-- All integral normal rotations of the meridional attachment have
a genuine smooth equivalence to the ordinary smooth sphere. This
uniform endpoint statement concerns the explicit two-torus gluing,
not the still-unproved smooth diagram-family identification. -/
def standardIntegerFilling (n : ℤ) :
    Q (rotatedAttachment h n) ≃ₘ⟮𝓘(ℝ,E),𝓡 3⟯ StandardSphere :=
  (rotateFillingDiffeomorph boundarySwap n).symm.trans standardMeridionalDiffeomorph

#print axioms direction_smoothAt
#print axioms left_inverse_smoothAt
#print axioms right_inverse_smoothAt
#print axioms seam_inverse_smoothAt
#print axioms val_inverse
#print axioms inverse_patch_smooth
#print axioms inverse_smooth
#print axioms forward_smooth
#print axioms standardMeridionalDiffeomorph
#print axioms standardIntegerFilling
end KnotGeometry.MeridionalSphereInverse
