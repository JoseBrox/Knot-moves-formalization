import KnotGeometry.ActualFillingInteriors
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Smooth compatibility of the independently defined surgery seam
with the ordinary solid-torus interior coordinates. The polar map is
only used on the actual nonzero-radius overlap; its two inverse
extensions are smooth on the entire product of the boundary torus
with the real line. All integer exterior rotations are smooth in the
interior, and are the identity in the signed seam coordinates. -/
noncomputable section
namespace KnotGeometry.SmoothFillingTransitions
open Set TopologicalSpace FramingCoordinates SolidTorusExtension
open TorusSeamAtlas ActualFillingCollar ActualFillingInteriors
open scoped Manifold ContDiff Topology

local instance : Fact (Module.finrank ℝ ℂ = 1+1) := finrank_real_complex_fact'

abbrev Ambient := ℂ × Circle
abbrev AmbientModel := (𝓘(ℝ,ℂ)).prod (𝓡 1)

def overlap : Opens Ambient :=
  ⟨{p | 1/2 < ‖p.1‖ ∧ ‖p.1‖ < 1},
    (isOpen_lt continuous_const continuous_fst.norm).inter
      (isOpen_lt continuous_fst.norm continuous_const)⟩

theorem overlap_nonzero (p : overlap) : p.val.1≠0 := by
  intro h
  have hp := p.property.1
  change 1/2 < ‖p.val.1‖ at hp
  rw [h,norm_zero] at hp
  norm_num at hp

def overlapTorus (p : overlap) : Torus :=
  (diskOf p.val.1 p.property.2.le,p.val.2)

def overlapInner (p : overlap) : Inner :=
  ⟨overlapTorus p,p.property.2⟩

def angleOverlap (p : overlap) : Boundary :=
  (unitFactor p.val.1 (overlap_nonzero p),p.val.2)

theorem angle_overlap (p : overlap) :
    angle (overlapTorus p)=angleOverlap p := by
  apply Prod.ext
  · change (if h : p.val.1=0 then 1 else unitFactor p.val.1 h)=_
    rw [dif_neg (overlap_nonzero p)]
    rfl
  · rfl

theorem radius_smooth :
    ContMDiff AmbientModel (𝓘(ℝ,ℝ)) ∞ (fun p : overlap => ‖p.val.1‖) := by
  have hz : ContMDiff AmbientModel (𝓘(ℝ,ℂ)) ∞ (fun p : overlap => p.val.1) :=
    contMDiff_fst.comp contMDiff_subtype_val
  have hn : ContDiffOn ℝ ∞ (fun z : ℂ => ‖z‖) {z | z≠0} :=
    fun z hz => (contDiffAt_norm ℝ hz).contDiffWithinAt
  exact hn.contMDiffOn.comp_contMDiff hz (fun p => overlap_nonzero p)

theorem unit_overlap_smooth :
    ContMDiff AmbientModel (𝓡 1) ∞
      (fun p : overlap => unitFactor p.val.1 (overlap_nonzero p)) := by
  have hz : ContMDiff AmbientModel (𝓘(ℝ,ℂ)) ∞ (fun p : overlap => p.val.1) :=
    contMDiff_fst.comp contMDiff_subtype_val
  have hn : ContDiffOn ℝ ∞ (fun z : ℂ => ‖z‖) {z | z≠0} :=
    fun z hz => (contDiffAt_norm ℝ hz).contDiffWithinAt
  have hu : ContDiffOn ℝ ∞ (fun z : ℂ => ‖z‖⁻¹ • z) {z | z≠0} :=
    (hn.inv (fun z hz => norm_ne_zero_iff.mpr hz)).smul contDiffOn_id
  have h : ContMDiff AmbientModel (𝓘(ℝ,ℂ)) ∞
      (fun p : overlap => ‖p.val.1‖⁻¹ • p.val.1) :=
    hu.contMDiffOn.comp_contMDiff hz (fun p => overlap_nonzero p)
  have he (p : overlap) : ‖p.val.1‖⁻¹ • p.val.1 =
      (unitFactor p.val.1 (overlap_nonzero p)).val := by
    change ‖p.val.1‖⁻¹ • p.val.1 = p.val.1 / (‖p.val.1‖:ℂ)
    rw [Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
  have hm (p : overlap) : ‖p.val.1‖⁻¹ • p.val.1 ∈ Metric.sphere (0:ℂ) 1 := by
    rw [he]
    exact (unitFactor p.val.1 (overlap_nonzero p)).property
  convert h.codRestrict_sphere (n := 1) hm using 1
  funext p
  apply Subtype.ext
  exact (he p).symm

theorem angle_smooth : ContMDiff AmbientModel BoundaryModel ∞ angleOverlap :=
  unit_overlap_smooth.prodMk (contMDiff_snd.comp contMDiff_subtype_val)

def leftCoord (h : Boundary ≃ₘ⟮BoundaryModel,BoundaryModel⟯ Boundary)
    (p : overlap) : Boundary × ℝ :=
  (h.symm (angleOverlap p),1-‖p.val.1‖)

def rightCoord (p : overlap) : Boundary × ℝ :=
  (angleOverlap p,‖p.val.1‖-1)

theorem leftCoord_smooth (h : Boundary ≃ₘ⟮BoundaryModel,BoundaryModel⟯ Boundary) :
    ContMDiff AmbientModel SeamModel ∞ (leftCoord h) := by
  have hr : ContDiff ℝ ∞ (fun r : ℝ => 1-r) := contDiff_const.sub contDiff_id
  exact (h.contMDiff_invFun.comp angle_smooth).prodMk (hr.contMDiff.comp radius_smooth)

theorem rightCoord_smooth : ContMDiff AmbientModel SeamModel ∞ rightCoord := by
  have hr : ContDiff ℝ ∞ (fun r : ℝ => r-1) := contDiff_id.sub contDiff_const
  exact angle_smooth.prodMk (hr.contMDiff.comp radius_smooth)

def leftBack (h : Boundary ≃ₘ⟮BoundaryModel,BoundaryModel⟯ Boundary)
    (p : Boundary × ℝ) : Ambient :=
  ((1-p.2) • (h p.1).1.val,(h p.1).2)

def rightBack (p : Boundary × ℝ) : Ambient :=
  ((1+p.2) • p.1.1.val,p.1.2)

theorem leftBack_smooth (h : Boundary ≃ₘ⟮BoundaryModel,BoundaryModel⟯ Boundary) :
    ContMDiff SeamModel AmbientModel ∞ (leftBack h) := by
  have hb : ContMDiff SeamModel BoundaryModel ∞ (fun p : Boundary × ℝ => h p.1) :=
    h.contMDiff_toFun.comp contMDiff_fst
  have hz : ContMDiff SeamModel (𝓘(ℝ,ℂ)) ∞ (fun p : Boundary × ℝ => (h p.1).1.val) :=
    contMDiff_coe_sphere.comp (contMDiff_fst.comp hb)
  have hr : ContDiff ℝ ∞ (fun r : ℝ => 1-r) := contDiff_const.sub contDiff_id
  exact ((hr.contMDiff.comp contMDiff_snd).smul hz).prodMk (contMDiff_snd.comp hb)

theorem rightBack_smooth : ContMDiff SeamModel AmbientModel ∞ rightBack := by
  have hz : ContMDiff SeamModel (𝓘(ℝ,ℂ)) ∞ (fun p : Boundary × ℝ => p.1.1.val) :=
    contMDiff_coe_sphere.comp (contMDiff_fst.comp contMDiff_fst)
  have hr : ContDiff ℝ ∞ (fun r : ℝ => 1+r) := contDiff_const.add contDiff_id
  exact ((hr.contMDiff.comp contMDiff_snd).smul hz).prodMk
    (contMDiff_snd.comp contMDiff_fst)

theorem left_overlap (h : Angular) (p : overlap) :
    leftInner h (overlapInner p) ∈ collarSet h := p.property.1

theorem right_overlap (h : Angular) (p : overlap) :
    rightInner h (overlapInner p) ∈ collarSet h := p.property.1

theorem left_actual (h : Boundary ≃ₘ⟮BoundaryModel,BoundaryModel⟯ Boundary) (p : overlap) :
    (ActualFillingCollar.collarHomeo h.toHomeomorph
      ⟨leftInner h.toHomeomorph (overlapInner p),left_overlap _ p⟩).val = leftCoord h p := by
  rw [left_transition]
  change (h.toHomeomorph.symm (angle (overlapTorus p)),1-‖p.val.1‖)=_
  rw [angle_overlap]
  rfl

theorem right_actual (h : Angular) (p : overlap) :
    (ActualFillingCollar.collarHomeo h
      ⟨rightInner h (overlapInner p),right_overlap _ p⟩).val = rightCoord p := by
  rw [right_transition]
  change (angle (overlapTorus p),‖p.val.1‖-1)=_
  rw [angle_overlap]
  rfl

def interiorVal (x : Torus) : Ambient := (x.1.val,x.2)

theorem leftBack_actual (h : Boundary ≃ₘ⟮BoundaryModel,BoundaryModel⟯ Boundary)
    (p : Strip) (hp : 0≤p.val.2) :
    interiorVal (posPiece h.toHomeomorph p hp)=leftBack h p.val := rfl

theorem rightBack_actual (p : Strip) (hp : p.val.2≤0) :
    interiorVal (negPiece p hp)=rightBack p.val := rfl

theorem leftBack_inverse (h : Boundary ≃ₘ⟮BoundaryModel,BoundaryModel⟯ Boundary) (p : overlap) :
    leftBack h (leftCoord h p)=p.val := by
  have hx : 0<‖p.val.1‖ := norm_pos_iff.mpr (overlap_nonzero p)
  have hr := congrArg interiorVal (atRadius_recover (overlapTorus p) hx)
  rw [angle_overlap] at hr
  change interiorVal (atRadius (angleOverlap p) ‖p.val.1‖ hx.le p.property.2.le)=p.val at hr
  unfold leftBack leftCoord
  rw [Diffeomorph.apply_symm_apply,show 1-(1-‖p.val.1‖)=‖p.val.1‖ by ring]
  exact hr

theorem rightBack_inverse (p : overlap) : rightBack (rightCoord p)=p.val := by
  have hx : 0<‖p.val.1‖ := norm_pos_iff.mpr (overlap_nonzero p)
  have hr := congrArg interiorVal (atRadius_recover (overlapTorus p) hx)
  rw [angle_overlap] at hr
  change interiorVal (atRadius (angleOverlap p) ‖p.val.1‖ hx.le p.property.2.le)=p.val at hr
  unfold rightBack rightCoord
  rw [show 1+(‖p.val.1‖-1)=‖p.val.1‖ by ring]
  exact hr

def interiorRotation (n : ℤ) (p : Ambient) : Ambient :=
  (((p.2^n:Circle):ℂ)*p.1,p.2)

theorem interiorRotation_smooth (n : ℤ) :
    ContMDiff AmbientModel AmbientModel ∞ (interiorRotation n) := by
  have hc : ContMDiff (𝓡 1) (𝓘(ℝ,ℂ)) ∞ ((↑) : Circle → ℂ) := contMDiff_coe_sphere
  have hm : ContMDiff ((𝓘(ℝ,ℂ)).prod (𝓘(ℝ,ℂ))) (𝓘(ℝ,ℂ)) ∞
      (fun z : ℂ × ℂ => z.1*z.2) := by
    rw [contMDiff_iff]
    exact ⟨continuous_mul,fun _ _ => contDiff_mul.contDiffOn⟩
  have hp : ContMDiff AmbientModel ((𝓘(ℝ,ℂ)).prod (𝓘(ℝ,ℂ))) ∞
      (fun p : Ambient => (((p.2^n:Circle):ℂ),p.1)) :=
    (hc.comp ((power_smooth n).comp contMDiff_snd)).prodMk contMDiff_fst
  exact (hm.comp hp).prodMk contMDiff_snd

theorem interiorRotation_actual (n : ℤ) (x : Torus) :
    interiorVal (rotation n x)=interiorRotation n (interiorVal x) := rfl

theorem interiorRotation_inverse (n : ℤ) (p : Ambient) :
    interiorRotation (-n) (interiorRotation n p)=p := by
  apply Prod.ext
  · change ((p.2^(-n):Circle):ℂ)*(((p.2^n:Circle):ℂ)*p.1)=p.1
    rw [← mul_assoc,← Circle.coe_mul,← zpow_add,neg_add_cancel,zpow_zero]
    simp
  · rfl

/-- Smooth local ambient model in both interior charts, for every
integer, with no bound on the twist parameter. -/
def interiorDiffeomorph (n : ℤ) : Ambient ≃ₘ⟮AmbientModel,AmbientModel⟯ Ambient where
  toEquiv := ⟨interiorRotation n,interiorRotation (-n),
    interiorRotation_inverse n,fun p => by simpa using interiorRotation_inverse (-n) p⟩
  contMDiff_toFun := interiorRotation_smooth n
  contMDiff_invFun := interiorRotation_smooth (-n)

#print axioms radius_smooth
#print axioms unit_overlap_smooth
#print axioms angle_smooth
#print axioms leftCoord_smooth
#print axioms rightCoord_smooth
#print axioms leftBack_smooth
#print axioms rightBack_smooth
#print axioms left_actual
#print axioms right_actual
#print axioms leftBack_actual
#print axioms rightBack_actual
#print axioms leftBack_inverse
#print axioms rightBack_inverse
#print axioms interiorRotation_smooth
#print axioms interiorRotation_actual
#print axioms interiorRotation_inverse
#print axioms interiorDiffeomorph
end KnotGeometry.SmoothFillingTransitions
