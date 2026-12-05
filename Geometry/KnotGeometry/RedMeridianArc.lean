import KnotGeometry.RedExteriorIdentification
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
The actual marked passages in a common meridian-arc coordinate.
The open arc is chosen by compactness of the entire surviving knot.
Its fibre coordinates have explicit continuous profiles obtained
by inverting the stereographic phase on the three vertical strands.
No assumption that the Euclidean product slab is already a
solid-torus product collar is made.
-/
noncomputable section
namespace KnotGeometry.RedMeridianArc
open Set PolygonRealization GraphDisks PanelDisks Figure2Realizations
open StraightenedRegions RedRoundCoordinates StereographicExterior
open GraphMeridian GraphPhaseComparison RedExteriorIdentification
open SphericalRedTube MarkedDiskCollars ComplexConjugate

abbrev RSpace := RedRoundCoordinates.Space

def roundBlack : Set RSpace := redChart '' other panelC 1
def roundMap (p : BlackDomain) : RSpace := redChart (blackCut p).val

theorem roundMap_continuous : Continuous roundMap :=
  redChart.continuous.comp (continuous_subtype_val.comp blackCut_continuous)

theorem round_range : range roundMap = roundBlack := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(blackCut x).val,⟨⟨blackIndex,x⟩,by change blackIndex.val ≠ 1; decide,rfl⟩,rfl⟩
  · rintro ⟨y,⟨⟨i,x⟩,hi,rfl⟩,rfl⟩
    have hlen : i.val < 2 := i.isLt
    change i.val ≠ 1 at hi
    have he : i=blackIndex := Fin.ext (by change i.val=0; omega)
    subst i
    exact ⟨x,rfl⟩

def roundBox : Set RSpace := {p | ‖p.1‖≤1 ∧ -(1:ℝ)≤p.2 ∧ p.2≤1}

theorem rounded_box (x : R3) :
    rounded x ∈ roundBox ↔ x ∈ box gridC := by
  change (‖(rounded x).1‖≤1 ∧ -(1:ℝ)≤(rounded x).2 ∧ (rounded x).2≤1) ↔
    (gridC.insideR x ∧ -(width:ℝ)≤x.2.2 ∧ x.2.2≤(width:ℝ))
  rw [rounded_inside,rounded_height]
  norm_num [MarkedDiskCollars.width]
  intro _
  constructor
  · rintro ⟨b,c⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨b,c⟩
    exact ⟨by linarith,by linarith⟩

theorem round_exact_region : roundBlack ∩ roundBox = roundPassages := by
  have he : roundBlack = rounded '' transportedC := by
    unfold roundBlack transportedC
    rw [Set.image_image]
    rfl
  rw [he,← round_marked_image,← C_exact_region]
  ext p
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hp⟩
    exact ⟨x,⟨hx,(rounded_box x).mp hp⟩,rfl⟩
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,(rounded_box x).mpr hy⟩

theorem round_marked_subset : roundPassages ⊆ roundBlack := by
  rw [← round_exact_region]
  exact inter_subset_left

def innerBox : Set RSpace := {p | ‖p.1‖<1 ∧ |p.2|<1}

theorem innerBox_open : IsOpen innerBox :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)

theorem innerBox_subset : innerBox ⊆ roundBox := by
  intro p hp
  obtain ⟨a,b⟩ := hp
  obtain ⟨c,d⟩ := abs_lt.mp b
  exact ⟨a.le,c.le,d.le⟩

def gap (z : ℂ) : ℝ := 1-‖z‖^2

theorem gap_pos (z : ℂ) (h : ‖z‖<1) : 0<gap z := by
  unfold gap
  nlinarith [mul_pos (sub_pos.mpr h) (show 0<1+‖z‖ by positivity)]

theorem gap_le_one (z : ℂ) : gap z≤1 := by unfold gap; nlinarith [sq_nonneg ‖z‖]

def rawNormal (p : RSpace) : ℂ := ⟨p.2^2-gap p.1,2*p.2⟩

theorem rawNormal_ne (p : RSpace) (h : p ∉ roundCore) : rawNormal p≠0 := by
  intro he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  change p.2^2-gap p.1=0 at hr
  change 2*p.2=0 at hi
  have hz : p.2=0 := by linarith
  apply h
  change ‖p.1‖=1 ∧ p.2=0
  refine ⟨?_,hz⟩
  unfold gap at hr
  rw [hz] at hr
  nlinarith [norm_nonneg p.1]

theorem sphere_normal (p : RSpace) :
    (sphereEmbed p).val.2=(denominator p)⁻¹ • rawNormal p := by
  apply Complex.ext
  · change (q p-1)/denominator p = _
    rw [q_norm,rawNormal,Complex.smul_re,smul_eq_mul]
    unfold gap
    rw [div_eq_mul_inv]
    ring
  · change 2*p.2/denominator p=_
    rw [rawNormal,Complex.smul_im,smul_eq_mul,div_eq_mul_inv]
    ring

theorem unitFactor_pos_scale (a : ℝ) (ha : 0<a) (z : ℂ) (hz : z≠0) :
    ∀ h : a • z≠0, SolidTorusExtension.unitFactor (a • z) h =
      SolidTorusExtension.unitFactor z hz := by
  intro h
  apply Subtype.ext
  change (a • z)/(‖a • z‖:ℂ)=z/(‖z‖:ℂ)
  rw [norm_smul,Real.norm_of_nonneg ha.le,Complex.real_smul,Complex.ofReal_mul]
  have ha' : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hn : (‖z‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  exact mul_div_mul_left _ _ ha'

def roundAngle (p : RSpace) (h : p∉roundCore) : Circle :=
  SolidTorusExtension.unitFactor (rawNormal p) (rawNormal_ne p h)

theorem black_phase_round (p : BlackDomain) (h : roundMap p∉roundCore) :
    exteriorPhase (blackCut p)=roundAngle (roundMap p) h := by
  apply Subtype.ext
  change (sphereEmbed (roundMap p)).val.2/(‖(sphereEmbed (roundMap p)).val.2‖:ℂ) =
    (rawNormal (roundMap p))/(‖rawNormal (roundMap p)‖:ℂ)
  rw [sphere_normal,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (denominator_pos _).le),
    Complex.real_smul,Complex.ofReal_mul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero (denominator_pos (roundMap p)).ne'))

theorem roundMap_avoids (p : BlackDomain) : roundMap p∉roundCore := by
  apply surviving_disjoint
  change roundMap p∈roundBlack
  rw [← round_range]
  exact mem_range_self p

theorem roundAngle_re (p : RSpace) (h : p∉roundCore) :
    (roundAngle p h : ℂ).re=(p.2^2-gap p.1)/‖rawNormal p‖ := by
  change (rawNormal p/(‖rawNormal p‖:ℂ)).re=_
  rw [Complex.div_ofReal_re]
  rfl

theorem roundAngle_im (p : RSpace) (h : p∉roundCore) :
    (roundAngle p h : ℂ).im=2*p.2/‖rawNormal p‖ := by
  change (rawNormal p/(‖rawNormal p‖:ℂ)).im=_
  rw [Complex.div_ofReal_im]
  rfl

theorem phase_negative_center (p : BlackDomain)
    (h : exteriorPhase (blackCut p)=negativeAngle) : roundMap p∈innerBox := by
  rw [black_phase_round p (roundMap_avoids p)] at h
  have hi := congrArg (fun w : Circle => (w:ℂ).im) h
  have hr := congrArg (fun w : Circle => (w:ℂ).re) h
  change (roundAngle (roundMap p) (roundMap_avoids p):ℂ).im=(negativeAngle:ℂ).im at hi
  change (roundAngle (roundMap p) (roundMap_avoids p):ℂ).re=(negativeAngle:ℂ).re at hr
  norm_num [negativeAngle,circleOf] at hi hr
  rw [roundAngle_im] at hi
  rw [roundAngle_re] at hr
  have hn := norm_pos_iff.mpr (rawNormal_ne _ (roundMap_avoids p))
  have hz : (roundMap p).2=0 := by
    have he := (div_eq_zero_iff.mp hi).resolve_right hn.ne'
    linarith
  have hh := (div_lt_iff₀ hn).mp (show ((roundMap p).2^2-gap (roundMap p).1)/‖rawNormal (roundMap p)‖<0 by linarith [hr])
  rw [zero_mul] at hh
  change ‖(roundMap p).1‖<1 ∧ |(roundMap p).2|<1
  rw [hz] at hh
  unfold gap at hh
  refine ⟨?_,by rw [hz,abs_zero]; norm_num⟩
  by_contra hn'
  push_neg at hn'
  nlinarith [mul_nonneg (sub_nonneg.mpr hn') (show 0≤‖(roundMap p).1‖+1 by positivity)]

/-- A compactness lemma: shrink a neighbourhood of a level so that its
    preimage lies in a given open set. -/
theorem compact_level_neighbourhood {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] (f : X → Y) (hf : Continuous f)
    (O : Set X) (hO : IsOpen O) (y : Y) (h : ∀ x, f x=y → x∈O) :
    ∃ U : Set Y, IsOpen U ∧ y∈U ∧ ∀ x, f x∈U → x∈O := by
  let U := (f '' Oᶜ)ᶜ
  have hc : IsClosed (f '' Oᶜ) := (hO.isClosed_compl.isCompact.image hf).isClosed
  refine ⟨U,hc.isOpen_compl,?_,?_⟩
  · rintro ⟨x,hx,he⟩
    exact hx (h x he)
  · intro x hx
    by_contra hn
    exact hx ⟨x,hn,rfl⟩

def ratio (w : Circle) : ℝ := (w:ℂ).im/(-(w:ℂ).re)

def goodAngles : Set Circle :=
  {w | (w:ℂ).re<0 ∧ |(w:ℂ).im|< -(w:ℂ).re}

theorem goodAngles_open : IsOpen goodAngles := by
  have hre : Continuous (fun w : Circle => (w:ℂ).re) :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous (fun w : Circle => (w:ℂ).im) :=
    Complex.continuous_im.comp continuous_subtype_val
  exact (isOpen_lt hre continuous_const).inter (isOpen_lt him.abs hre.neg)

theorem negativeAngle_good : negativeAngle∈goodAngles := by
  change (negativeAngle:ℂ).re<0 ∧ |(negativeAngle:ℂ).im|< -(negativeAngle:ℂ).re
  norm_num [negativeAngle,circleOf]

theorem ratio_small (w : Circle) (h : w∈goodAngles) : |ratio w|<1 := by
  rw [ratio,abs_div,abs_of_pos (neg_pos.mpr h.1)]
  exact (div_lt_one (neg_pos.mpr h.1)).mpr h.2

/-- All points of the full black knot over this angular neighbourhood
    belong to the certified marked strands. -/
theorem common_angle_neighbourhood :
    ∃ U : Set Circle, IsOpen U ∧ negativeAngle∈U ∧ U⊆goodAngles ∧
      ∀ p : BlackDomain, exteriorPhase (blackCut p)∈U → roundMap p∈roundPassages := by
  obtain ⟨V,hV,hy,h⟩ := compact_level_neighbourhood
    (exteriorPhase ∘ blackCut) (exteriorPhase_continuous.comp blackCut_continuous)
    (roundMap ⁻¹' innerBox) (innerBox_open.preimage roundMap_continuous)
    negativeAngle phase_negative_center
  refine ⟨V∩goodAngles,hV.inter goodAngles_open,⟨hy,negativeAngle_good⟩,
    inter_subset_right,?_⟩
  intro p hp
  rw [← round_exact_region,← round_range]
  exact ⟨mem_range_self p,innerBox_subset (h p hp.1)⟩

def angleParam (u : ℝ) : Circle := (GraphMeridian.unitExp (Real.pi/2*u))⁻¹

theorem angleParam_continuous : Continuous angleParam :=
  (Circle.exp.continuous.comp (by fun_prop : Continuous (fun u : ℝ => Real.pi/2*u))).inv

theorem angleParam_center : angleParam 2=negativeAngle := by
  apply Subtype.ext
  rw [angleParam,Circle.coe_inv_eq_conj]
  have he : Real.pi/2*(2:ℝ)=Real.pi := by ring
  rw [he]
  change conj (Circle.exp Real.pi:ℂ)=-1
  rw [Circle.coe_exp,Complex.exp_pi_mul_I]
  simp

/-- A genuine closed subarc of the chosen open neighbourhood, in the
    negatively oriented meridian parameter of SolidTorusExtension. -/
theorem common_meridian_arc :
    ∃ ε : ℝ, 0<ε ∧ ε<1 ∧
      ∀ u : ℝ, |u-2|≤ε →
        angleParam u∈goodAngles ∧
        ∀ p : BlackDomain, exteriorPhase (blackCut p)=angleParam u →
          roundMap p∈roundPassages := by
  obtain ⟨U,hU,hc,hu,h⟩ := common_angle_neighbourhood
  have hpre : IsOpen (angleParam ⁻¹' U) := hU.preimage angleParam_continuous
  have htwo : (2:ℝ)∈angleParam ⁻¹' U := by
    change angleParam 2∈U
    rwa [angleParam_center]
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp hpre 2 htwo
  let ε := min (δ/2) (1/2)
  have he : 0<ε := lt_min (by positivity) (by norm_num)
  have he' : ε≤δ/2 := min_le_left _ _
  refine ⟨ε,he,(min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro u hu'
  have hm : u∈Metric.ball (2:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq]
    linarith
  have ht : angleParam u∈U := hd hm
  exact ⟨hu ht,fun p hp => h p (hp ▸ ht)⟩

/-! Invert the phase of a vertical strand with a fixed transverse point.
    Rationalization avoids dividing by the phase tangent at its zero. -/
def root (z : ℂ) (w : Circle) : ℝ := Real.sqrt (1+(ratio w)^2*gap z)
def heightAt (z : ℂ) (w : Circle) : ℝ := ratio w*gap z/(1+root z w)

theorem root_sq (z : ℂ) (w : Circle) (hz : ‖z‖<1) :
    root z w^2=1+(ratio w)^2*gap z :=
  Real.sq_sqrt (by have hp := mul_nonneg (sq_nonneg (ratio w)) (gap_pos z hz).le; linarith)

theorem root_ge_one (z : ℂ) (w : Circle) (hz : ‖z‖<1) :
    1≤root z w := by
  have he := root_sq z w hz
  have hn : 0≤root z w := Real.sqrt_nonneg _
  have hp := mul_nonneg (sq_nonneg (ratio w)) (gap_pos z hz).le
  by_contra h
  push_neg at h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0<1+root z w by linarith)]

theorem height_gap (z : ℂ) (w : Circle) (hz : ‖z‖<1) :
    gap z-heightAt z w^2=2*gap z/(1+root z w) := by
  have hr := root_sq z w hz
  have hn : 1+root z w≠0 := by linarith [root_ge_one z w hz]
  unfold heightAt
  field_simp [hn]
  linear_combination gap z * (1+root z w) * hr

theorem height_eq (z : ℂ) (w : Circle) (hz : ‖z‖<1) :
    2*heightAt z w=ratio w*(gap z-heightAt z w^2) := by
  rw [height_gap z w hz]
  unfold heightAt
  ring

theorem height_gap_pos (z : ℂ) (w : Circle) (hz : ‖z‖<1) :
    0<gap z-heightAt z w^2 := by
  rw [height_gap z w hz]
  exact div_pos (by linarith [gap_pos z hz]) (by linarith [root_ge_one z w hz])

theorem height_small (z : ℂ) (w : Circle) (hz : ‖z‖<1) (hw : w∈goodAngles) :
    |heightAt z w|<1 := by
  unfold heightAt
  rw [abs_div,abs_mul,abs_of_pos (gap_pos z hz),
    abs_of_pos (show 0<1+root z w by linarith [root_ge_one z w hz])]
  apply (div_lt_one (by linarith [root_ge_one z w hz] : 0<1+root z w)).mpr
  have h := mul_lt_mul_of_pos_right (ratio_small w hw) (gap_pos z hz)
  linarith [gap_le_one z,root_ge_one z w hz]

theorem height_continuousOn (z : ℂ) (hz : ‖z‖<1) :
    ContinuousOn (heightAt z) {w : Circle | (w:ℂ).re<0} := by
  have hre : Continuous (fun w : Circle => (w:ℂ).re) :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous (fun w : Circle => (w:ℂ).im) :=
    Complex.continuous_im.comp continuous_subtype_val
  have hratio : ContinuousOn ratio {w : Circle | (w:ℂ).re<0} :=
    him.continuousOn.div hre.neg.continuousOn (fun w hw => (neg_pos.mpr hw).ne')
  have hr : ContinuousOn (root z) {w : Circle | (w:ℂ).re<0} :=
    Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.add ((hratio.pow 2).mul continuousOn_const))
  exact (hratio.mul continuousOn_const).div (continuousOn_const.add hr)
    (fun w _ => by linarith [root_ge_one z w hz])

theorem normal_height (z : ℂ) (w : Circle) (hz : ‖z‖<1) (hw : (w:ℂ).re<0) :
    rawNormal (z,heightAt z w) =
      ((gap z-heightAt z w^2)/(-(w:ℂ).re)) • (w:ℂ) := by
  have he := height_eq z w hz
  apply Complex.ext
  · change heightAt z w^2-gap z =
      (((gap z-heightAt z w^2)/(-(w:ℂ).re)) • (w:ℂ)).re
    rw [Complex.smul_re,smul_eq_mul]
    field_simp [hw.ne]
    ring
  · change 2*heightAt z w =
      (((gap z-heightAt z w^2)/(-(w:ℂ).re)) • (w:ℂ)).im
    rw [Complex.smul_im,smul_eq_mul,he,ratio]
    ring

theorem angle_height (z : ℂ) (w : Circle) (hz : ‖z‖<1) (hw : (w:ℂ).re<0)
    (h : (z,heightAt z w)∉roundCore) :
    roundAngle (z,heightAt z w) h=w := by
  apply Subtype.ext
  change rawNormal (z,heightAt z w)/(‖rawNormal (z,heightAt z w)‖:ℂ)=w.val
  rw [normal_height z w hz hw]
  have ha := div_pos (height_gap_pos z w hz) (neg_pos.mpr hw)
  rw [norm_smul,Real.norm_of_nonneg ha.le,circleNorm,mul_one,Complex.real_smul]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ha.ne')

theorem height_unique (z : ℂ) (s : ℝ) (w : Circle) (hz : ‖z‖<1)
    (hw : (w:ℂ).re<0) (hn : (z,s)∉roundCore)
    (h : roundAngle (z,s) hn=w) : s=heightAt z w := by
  have hr := congrArg (fun v : Circle => (v:ℂ).re) h
  have hi := congrArg (fun v : Circle => (v:ℂ).im) h
  change (roundAngle (z,s) hn:ℂ).re=(w:ℂ).re at hr
  change (roundAngle (z,s) hn:ℂ).im=(w:ℂ).im at hi
  rw [roundAngle_re] at hr
  rw [roundAngle_im] at hi
  change (s^2-gap z)/‖rawNormal (z,s)‖=(w:ℂ).re at hr
  change 2*s/‖rawNormal (z,s)‖=(w:ℂ).im at hi
  have hp := norm_pos_iff.mpr (rawNormal_ne _ hn)
  have hgap : 0<gap z-s^2 := by
    have he := (div_lt_iff₀ hp).mp (show (s^2-gap z)/‖rawNormal (z,s)‖<0 by rw [hr]; exact hw)
    linarith
  have he : 2*s=ratio w*(gap z-s^2) := by
    rw [ratio,← hi,← hr]
    have hden : s^2-gap z≠0 := by linarith
    field_simp [hp.ne',hgap.ne',hden] <;> ring
  have ht := height_eq z w hz
  have hs₀ : 0≤ratio w*s := by
    have hh := mul_nonneg (sq_nonneg (ratio w)) hgap.le
    nlinarith [congrArg (fun a : ℝ => ratio w*a) he]
  have ht₀ : 0≤ratio w*heightAt z w := by
    have hh := mul_nonneg (sq_nonneg (ratio w)) (height_gap_pos z w hz).le
    nlinarith [congrArg (fun a : ℝ => ratio w*a) ht]
  have hfactor : (s-heightAt z w)*(2+ratio w*(s+heightAt z w))=0 := by
    linear_combination he-ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right (by nlinarith))

def profile (r : ℝ) (i : Fin 3) (w : Circle) : ℂ :=
  (2/(r*denominator (diskPoint i,heightAt (diskPoint i) w))) • diskPoint i

theorem profile_continuousOn (r : ℝ) (hr : 0<r) (i : Fin 3) :
    ContinuousOn (profile r i) {w : Circle | (w:ℂ).re<0} := by
  have hc : ContinuousOn (fun w : Circle => (diskPoint i,heightAt (diskPoint i) w))
      {w : Circle | (w:ℂ).re<0} :=
    continuousOn_const.prodMk (height_continuousOn _ (diskPoint_inner i))
  have hd := denominator_continuous.comp_continuousOn hc
  exact (continuousOn_const.div (continuousOn_const.mul hd)
    (fun w _ => mul_ne_zero hr.ne' (denominator_pos _).ne')).smul continuousOn_const

theorem profile_coord (R : Radii)
    (h : ∀ p : BlackDomain, ‖(blackSphere p).val.1‖≤R.r)
    (p : BlackDomain) (i : Fin 3) (w : Circle)
    (he : roundMap p=(diskPoint i,heightAt (diskPoint i) w)) :
    (blackInTorus R h p).1.val=profile R.r i w := by
  change R.r⁻¹ • (raw (roundMap p)).1=_
  rw [he]
  change R.r⁻¹ • ((2/denominator (diskPoint i,heightAt (diskPoint i) w)) • diskPoint i)=_
  rw [smul_smul]
  unfold profile
  congr 1
  field_simp [R.r_pos.ne',(denominator_pos _).ne'] <;> ring

/-- The entire fibre of the actual surviving knot over every angle of
    the common arc consists of precisely the three explicit profiles. -/
theorem source_arc_profiles (R : Radii)
    (h : ∀ p : BlackDomain, ‖(blackSphere p).val.1‖≤R.r) :
    ∃ ε : ℝ, 0<ε ∧ ε<1 ∧ ∀ u : ℝ, |u-2|≤ε →
      {z : ℂ | ∃ p : BlackDomain, (blackInTorus R h p).2=angleParam u ∧
        (blackInTorus R h p).1.val=z} =
      range (fun i : Fin 3 => profile R.r i (angleParam u)) := by
  obtain ⟨ε,hε,hε',hc⟩ := common_meridian_arc
  refine ⟨ε,hε,hε',?_⟩
  intro u hu
  let w := angleParam u
  obtain ⟨hw,hmark⟩ := hc u hu
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    have hphase : exteriorPhase (blackCut p)=w := (blackTorus_phase R h p).symm.trans hp
    obtain ⟨i,hs,hs',he⟩ := hmark p hphase
    have hpair : roundMap p=(diskPoint i,(roundMap p).2) := Prod.ext he rfl
    have hn : (diskPoint i,(roundMap p).2)∉roundCore := by
      rw [← hpair]
      exact roundMap_avoids p
    have ha := (black_phase_round p (roundMap_avoids p)).symm.trans hphase
    have ha' : roundAngle (diskPoint i,(roundMap p).2) hn=w := by
      simpa only [← hpair] using ha
    have ht := height_unique _ _ w (diskPoint_inner i) hw.1 hn ha'
    refine ⟨i,(profile_coord R h p i w ?_).symm⟩
    exact Prod.ext he ht
  · rintro ⟨i,rfl⟩
    let x : RSpace := (diskPoint i,heightAt (diskPoint i) w)
    have hh := abs_lt.mp (height_small _ w (diskPoint_inner i) hw)
    have hm : x∈roundPassages := ⟨i,hh.1.le,hh.2.le,rfl⟩
    have hx : x∈range roundMap := by rw [round_range]; exact round_marked_subset hm
    obtain ⟨p,hp⟩ := hx
    have hn : x∉roundCore := by rw [← hp]; exact roundMap_avoids p
    have ha : roundAngle x hn=w := angle_height _ w (diskPoint_inner i) hw.1 hn
    refine ⟨p,?_,profile_coord R h p i w hp⟩
    rw [blackTorus_phase,black_phase_round p (roundMap_avoids p)]
    simpa only [hp] using ha

#print axioms round_range
#print axioms round_exact_region
#print axioms compact_level_neighbourhood
#print axioms common_angle_neighbourhood
#print axioms common_meridian_arc
#print axioms height_gap
#print axioms height_continuousOn
#print axioms angle_height
#print axioms height_unique
#print axioms profile_continuousOn
#print axioms source_arc_profiles
end KnotGeometry.RedMeridianArc
