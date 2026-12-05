import KnotGeometry.RedRoundCoordinates
import KnotGeometry.SphericalRedTube
import KnotGeometry.GraphPhaseComparison

/-!
Identify the actual panel-C red component with the standard round
unknot in the compactified space, and the truncated actual graph disk
with a genuine meridian disk of its exterior. The surviving black
component lies in an actual solid-torus exterior with a nonzero tube
radius. Compare its standard exterior meridian phase with the graph
character by a continuous real argument correction on the complement.

This concerns the realized source at m=0. It does not construct the
black preferred-longitude tube or identify the complete twisted source
with the checker replacement.
-/
noncomputable section
namespace KnotGeometry.RedExteriorIdentification
open Set PolygonRealization GraphDisks PanelDisks Figure2Realizations
open RedRoundCoordinates StereographicExterior SphericalRedTube
open GraphMeridian GraphPhaseComparison FramingWinding FramingCoordinates

def sourceSphere (p : R3) : Sphere3 := sphereEmbed (redChart p)

theorem sourceSphere_continuous : Continuous sourceSphere :=
  sphereEmbed_continuous.comp redChart.continuous

theorem sourceSphere_injective : Function.Injective sourceSphere :=
  sphereEmbed_injective.comp redChart.injective

theorem source_core_iff (p : R3) :
    (sourceSphere p).val.2=0 ↔ perimeter gridC p :=
  (coordinate_core (redChart p)).trans (actual_core p)

theorem source_core_image :
    sourceSphere '' redSource = {p : Sphere3 | p.val.2=0} := by
  calc
    sourceSphere '' redSource = sphereEmbed '' (redChart '' redSource) := by
      rw [Set.image_image]
      rfl
    _ = _ := by rw [red_source_image]; exact coordinate_core_image

def blackSphere (p : BlackDomain) : Sphere3 := sourceSphere (blackCut p).val

theorem blackSphere_continuous : Continuous blackSphere :=
  sourceSphere_continuous.comp (continuous_subtype_val.comp blackCut_continuous)

theorem blackSphere_injective : Function.Injective blackSphere := by
  intro x y h
  have he := linkMap_injective panelC panelC_realized.good (sourceSphere_injective h)
  exact eq_of_heq (Sigma.mk.inj_iff.mp he).2

theorem blackSphere_avoids (p : BlackDomain) : (blackSphere p).val.2 ≠ 0 :=
  fun h => (blackCut p).property ((source_core_iff _).mp h)

/-- The compact surviving knot admits an actual disjoint red tube. -/
theorem source_cap_exists :
    ∃ R : Radii, ∀ p : BlackDomain, ‖(blackSphere p).val.1‖≤R.r := by
  have hc : IsCompact (range blackSphere) := isCompact_range blackSphere_continuous
  obtain ⟨r,hr,hr',hh⟩ := compact_in_cap (range blackSphere) hc (by
    rintro x ⟨p,rfl⟩
    exact blackSphere_avoids p)
  exact ⟨radii r hr hr',fun p => hh (blackSphere p) ⟨p,rfl⟩⟩

theorem redTube_core (R : Radii) (w : Circle) :
    ((plusTube R).tube () (zeroDisk,w)).val=(w.val,0) := by
  rw [plusTube,reframe_core]
  change (normalRadius R.s (0:ℂ) • w.val,R.s • (0:ℂ))=_
  simp [normalRadius]

theorem actual_red_tube_core (R : Radii) :
    sourceSphere '' redSource = range (fun w : Circle => (plusTube R).tube () (zeroDisk,w)) := by
  rw [source_core_image]
  ext p
  constructor
  · intro hp
    change p.val.2=0 at hp
    have he := p.property
    unfold sumSq at he
    rw [hp,norm_zero] at he
    have hn : ‖p.val.1‖=1 := by nlinarith [norm_nonneg p.val.1]
    refine ⟨circleOf _ hn,?_⟩
    apply Subtype.ext
    rw [redTube_core]
    exact Prod.ext rfl hp.symm
  · rintro ⟨w,rfl⟩
    change ((plusTube R).tube () (zeroDisk,w)).val.2=0
    rw [redTube_core]

def blackExterior (R : Radii) (h : ∀ p : BlackDomain, ‖(blackSphere p).val.1‖≤R.r)
    (p : BlackDomain) : FramedTubes.Exterior (plusTube R) :=
  ⟨blackSphere p,(plus_exterior_criterion R (blackSphere p)).mpr (h p)⟩

def blackInTorus (R : Radii) (h : ∀ p : BlackDomain, ‖(blackSphere p).val.1‖≤R.r)
    (p : BlackDomain) : Torus := plusExterior R (blackExterior R h p)

theorem blackInTorus_continuous (R : Radii) (h : ∀ p : BlackDomain, ‖(blackSphere p).val.1‖≤R.r) :
    Continuous (blackInTorus R h) := by
  have hc : Continuous (blackExterior R h) :=
    blackSphere_continuous.subtype_mk (fun p => (plus_exterior_criterion R (blackSphere p)).mpr (h p))
  exact (plusExterior R).continuous.comp hc

theorem blackInTorus_injective (R : Radii) (h : ∀ p : BlackDomain, ‖(blackSphere p).val.1‖≤R.r) :
    Function.Injective (blackInTorus R h) := by
  intro x y he
  exact blackSphere_injective (congrArg (fun p : FramedTubes.Exterior (plusTube R) => p.val) ((plusExterior R).injective he))

def second (p : GraphComplement gridC) : ℂ := (sourceSphere p.val).val.2

theorem second_ne (p : GraphComplement gridC) : second p ≠ 0 :=
  fun h => p.property ((source_core_iff p.val).mp h)

theorem second_continuous : Continuous second :=
  continuous_snd.comp (continuous_subtype_val.comp
    (sourceSphere_continuous.comp continuous_subtype_val))

def exteriorPhase (p : GraphComplement gridC) : Circle :=
  SolidTorusExtension.unitFactor (second p) (second_ne p)

theorem exteriorPhase_continuous : Continuous exteriorPhase :=
  SolidTorusExtension.continuous_unitFactor _ second_continuous second_ne

theorem second_im (p : GraphComplement gridC) :
    (second p).im = 2*(10*gridC.diffR p.val)/denominator (redChart p.val) := by
  change 2*(redChart p.val).2/denominator (redChart p.val)=_
  rw [redChart_height]

theorem second_re_zero (p : GraphComplement gridC) (h : gridC.diffR p.val=0) :
    (second p).re = (‖(redChart p.val).1‖^2-1)/denominator (redChart p.val) := by
  change (q (redChart p.val)-1)/denominator (redChart p.val)=_
  rw [q_norm,redChart_height,h]
  ring

theorem phase_im (p : GraphComplement gridC) :
    (exteriorPhase p : ℂ).im=(second p).im/‖second p‖ := by
  change ((second p)/((‖second p‖:ℝ):ℂ)).im=_
  exact Complex.div_ofReal_im _ _

theorem phase_up (p : GraphComplement gridC) (h : 0<gridC.diffR p.val) :
    0<(exteriorPhase p : ℂ).im := by
  rw [phase_im,second_im]
  exact div_pos (div_pos (by positivity) (denominator_pos _)) (norm_pos_iff.mpr (second_ne p))

theorem phase_down (p : GraphComplement gridC) (h : gridC.diffR p.val<0) :
    (exteriorPhase p : ℂ).im<0 := by
  rw [phase_im,second_im]
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (denominator_pos _))
    (norm_pos_iff.mpr (second_ne p))

theorem unit_real_neg (z : ℂ) (h : z≠0) (hi : z.im=0) (hr : z.re<0) :
    (SolidTorusExtension.unitFactor z h : ℂ)=-1 := by
  have he : z=(z.re:ℂ) := Complex.ext rfl (by simpa using hi)
  change z/(‖z‖:ℂ)=-1
  rw [he,Complex.norm_real,Real.norm_of_nonpos hr.le,Complex.ofReal_neg]
  have hn : (z.re:ℂ)≠0 := by exact_mod_cast hr.ne
  field_simp [hn] <;> ring

theorem unit_real_pos (z : ℂ) (h : z≠0) (hi : z.im=0) (hr : 0<z.re) :
    (SolidTorusExtension.unitFactor z h : ℂ)=1 := by
  have he : z=(z.re:ℂ) := Complex.ext rfl (by simpa using hi)
  change z/(‖z‖:ℂ)=1
  rw [he,Complex.norm_real,Real.norm_of_nonneg hr.le]
  exact div_self (by exact_mod_cast hr.ne')

/-- The actual standard meridional map and the graph character have
    the same values on the central plane. -/
theorem phase_zero (p : GraphComplement gridC) (h : gridC.diffR p.val=0) :
    exteriorPhase p=graphPhase gridC p := by
  classical
  apply Subtype.ext
  rw [graph_zero gridC p h]
  have hi : (second p).im=0 := by rw [second_im,h] <;> ring
  have hs : (redChart p.val).2=0 := by rw [redChart_height,h,mul_zero]
  have hne : ‖(redChart p.val).1‖≠1 := by
    intro he
    exact p.property ((actual_core p.val).mp ⟨he,hs⟩)
  by_cases hd : gridC.insideR p.val
  · rw [if_pos hd]
    have hn := lt_of_le_of_ne ((redChart_inside p.val).mpr hd) hne
    have hprod := mul_pos (sub_pos.mpr hn)
      (show 0<1+‖(redChart p.val).1‖ by positivity)
    have hr : (second p).re<0 := by
      rw [second_re_zero p h]
      exact div_neg_of_neg_of_pos (by nlinarith) (denominator_pos _)
    exact unit_real_neg _ _ hi hr
  · rw [if_neg hd]
    have hn : 1<‖(redChart p.val).1‖ :=
      lt_of_not_ge (fun hh => hd ((redChart_inside p.val).mp hh))
    have hprod := mul_pos (sub_pos.mpr hn)
      (show 0<‖(redChart p.val).1‖+1 by positivity)
    have hr : 0<(second p).re := by
      rw [second_re_zero p h]
      exact div_pos (by nlinarith) (denominator_pos _)
    exact unit_real_pos _ _ hi hr

theorem source_standard_degree :
    ∃ l : AngleLift (fun t => exteriorPhase (blackCut (blackLoop t))), increment l = -1 :=
  source_degree_comparison exteriorPhase exteriorPhase_continuous phase_up phase_down phase_zero

theorem blackTorus_phase (R : Radii)
    (h : ∀ p : BlackDomain, ‖(blackSphere p).val.1‖≤R.r) (p : BlackDomain) :
    (blackInTorus R h p).2=exteriorPhase (blackCut p) := rfl

/-- The canonical meridional angle of the actual red solid-torus
    exterior has winding −1 along the whole source black knot. -/
theorem actual_exterior_degree (R : Radii)
    (h : ∀ p : BlackDomain, ‖(blackSphere p).val.1‖≤R.r) :
    ∃ l : AngleLift (fun t => (blackInTorus R h (blackLoop t)).2), increment l = -1 := by
  have he : (fun t => (blackInTorus R h (blackLoop t)).2) =
      fun t => exteriorPhase (blackCut (blackLoop t)) := by
    funext t
    exact blackTorus_phase R h (blackLoop t)
  rw [he]
  exact source_standard_degree

def negativeAngle : Circle := circleOf (-1) (by simp)

def exteriorDisk (R : Radii) (z : Disk) : Sphere3 :=
  (capFrom R.r R.r_pos R.r_lt (z,negativeAngle)).val

/-- The actual red graph disk, after removing the interior of the
    round red tube, is precisely the standard meridian disk of the
    exterior at phase −1. No exterior arc is changed by this statement. -/
theorem actual_meridian_disk (R : Radii) :
    sourceSphere '' {p : R3 | onDisk gridC p} ∩ {p : Sphere3 | ‖p.val.1‖≤R.r}
      = range (exteriorDisk R) := by
  ext p
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hcap⟩
    let y : Cap R.r := ⟨sourceSphere x,hcap⟩
    have hn : ¬ perimeter gridC x :=
      fun h => cap_second_ne R.r_lt y ((source_core_iff x).mpr h)
    let w : GraphComplement gridC := ⟨x,hn⟩
    have he : exteriorPhase w=negativeAngle := by
      rw [phase_zero w hx.2]
      apply Subtype.ext
      rw [graph_zero gridC w hx.2,if_pos hx.1] <;> rfl
    let t := capTo R.r R.r_pos R.r_lt y
    have ht : t.2=negativeAngle := he
    refine ⟨t.1,?_⟩
    change (capFrom R.r R.r_pos R.r_lt (t.1,negativeAngle)).val=sourceSphere x
    rw [← ht]
    have hpair : (t.1,t.2)=t := rfl
    rw [hpair]
    exact congrArg Subtype.val (capFrom_to R.r R.r_pos R.r_lt y)
  · rintro ⟨z,rfl⟩
    let p : Sphere3 := exteriorDisk R z
    have hB : p.val.2=normalRadius R.r z.val • (-1:ℂ) := rfl
    have hi : p.val.2.im=0 := by rw [hB,Complex.smul_im]; simp
    have hr : p.val.2.re<0 := by
      rw [hB,Complex.smul_re]
      simp only [smul_eq_mul,Complex.neg_re,Complex.one_re,mul_neg,mul_one]
      exact neg_lt_zero.mpr (normalRadius_pos R.r_pos R.r_lt z)
    have hn : p.val ≠ ((0,1) : ℂ × ℂ) := by
      intro he
      rw [he] at hr
      norm_num at hr
    let y : Punctured := ⟨p,hn⟩
    let u := stereo.symm y
    let x := redChart.symm u
    have hchart : redChart x=u := redChart.apply_symm_apply u
    have hx : sourceSphere x=p := by
      change sphereEmbed (redChart x)=p
      rw [hchart]
      exact congrArg Subtype.val (stereo.apply_symm_apply y)
    have hu : u.2=0 := by
      change p.val.2.im/(1-p.val.2.re)=0
      rw [hi,zero_div]
    have hq : q u<1 := by
      change q (back y)<1
      rw [q_back]
      apply (div_lt_one (sub_re_pos y)).mpr
      change 1+p.val.2.re<1-p.val.2.re
      linarith
    have hnorm : ‖u.1‖≤1 := by
      rw [q_norm,hu] at hq
      nlinarith [norm_nonneg u.1]
    have hd : onDisk gridC x := by
      apply (actual_disk x).mp
      rw [hchart]
      exact ⟨hnorm,hu⟩
    exact ⟨⟨x,hd,hx⟩,(capFrom R.r R.r_pos R.r_lt (z,negativeAngle)).property⟩

#print axioms sourceSphere_continuous
#print axioms sourceSphere_injective
#print axioms source_core_image
#print axioms blackSphere_injective
#print axioms source_cap_exists
#print axioms actual_red_tube_core
#print axioms blackInTorus_continuous
#print axioms blackInTorus_injective
#print axioms exteriorPhase_continuous
#print axioms phase_zero
#print axioms source_standard_degree
#print axioms actual_exterior_degree
#print axioms actual_meridian_disk
end KnotGeometry.RedExteriorIdentification
