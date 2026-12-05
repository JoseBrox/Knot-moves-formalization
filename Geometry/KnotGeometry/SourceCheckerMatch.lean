import KnotGeometry.RedMeridianArc
import KnotGeometry.CheckerExteriorTwist
import KnotGeometry.MovingPunctures

/-!
Relative identification of the actual red exterior strands with the
exact central PL checker paths. A sufficiently small common meridian
arc is chosen around the actual disk. The three source profiles are
matched by a single jointly continuous boundary-fixed coordinate
change, followed by a fixed puncture transport and a radial warp.
Conjugation then gives a genuine +1 filling map which fixes the
entire complementary angular region, including the end fibres.

This is the central replacement in its genuine torus coordinates.
It does not assert that an independently redrawn full projected word
is the resulting link; the planar outer collars and relative
projection comparison remain a separate geometric obligation.
-/
noncomputable section
namespace KnotGeometry.SourceCheckerMatch
open Set RedMeridianArc RedRoundCoordinates RedExteriorIdentification
open SphericalRedTube StereographicExterior
open GraphMeridian (BlackDomain)
open MovingPunctures RelativeExteriorConjugation DiskPointTransport
open SolidTorusExtension CheckerExteriorTwist LocalizedSurgeryTwist DiskTwistRealization

theorem strict_cap :
    ∃ R : Radii, ∀ p : BlackDomain, ‖(blackSphere p).val.1‖<R.r := by
  obtain ⟨R,hR⟩ := source_cap_exists
  let r := (1+R.r)/2
  have hp : 0<r := by unfold r; linarith [R.r_pos]
  have ht : r<1 := by unfold r; linarith [R.r_lt]
  refine ⟨radii r hp ht,?_⟩
  intro p
  change ‖(blackSphere p).val.1‖<r
  unfold r
  linarith [hR p,R.r_lt]

theorem angle_coordinate (s : ℝ) :
    angleParam s=meridianParam (s:AddCircle (4:ℝ)) :=
  (meridianParam_unit s).symm

theorem point_norm0 : ‖diskPoint 0‖=3/5 := by
  change ‖(rounded (40,108,0)).1‖=3/5
  rw [rounded_radius]
  norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤3/5),
    abs_of_nonneg (by norm_num : (0:ℝ)≤1/5)]

theorem point_norm1 : ‖diskPoint 1‖=0 := by
  change ‖(rounded (55,110,0)).1‖=0
  rw [rounded_radius]
  norm_num

theorem point_norm2 : ‖diskPoint 2‖=11/15 := by
  change ‖(rounded (220/3,110,0)).1‖=11/15
  rw [rounded_radius]
  norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤11/15)]

theorem height_center (z : ℂ) : heightAt z (angleParam 2)=0 := by
  rw [angleParam_center]
  have h : ratio negativeAngle=0 := by
    unfold ratio
    norm_num [negativeAngle,circleOf]
  rw [heightAt,h,zero_mul,zero_div]

def center (r : ℝ) (i : Fin 3) : ℂ := profile r i (angleParam 2)

theorem center_norm (r : ℝ) (hr : 0<r) (i : Fin 3) :
    ‖center r i‖=2*‖diskPoint i‖/(r*(‖diskPoint i‖^2+1)) := by
  unfold center profile
  rw [height_center,denominator,q_norm]
  have h : 0≤2/(r*(‖diskPoint i‖^2+0^2+1)) := by positivity
  change ‖(2/(r*(‖diskPoint i‖^2+0^2+1))) • diskPoint i‖=_
  rw [norm_smul,Real.norm_of_nonneg h]
  ring

theorem center_injective (r : ℝ) (hr : 0<r) : Function.Injective (center r) := by
  intro i j h
  have hn := congrArg (fun z : ℂ => r*‖z‖) h
  change r*‖center r i‖=r*‖center r j‖ at hn
  rw [center_norm r hr,center_norm r hr] at hn
  have hc (z : ℝ) : r*(2*z/(r*(z^2+1)))=2*z/(z^2+1) := by
    have hz : z^2+1≠0 := by positivity
    field_simp [hr.ne',hz] <;> ring
  rw [hc,hc] at hn
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    change 2*‖diskPoint 0‖/(‖diskPoint 0‖^2+1)=2*‖diskPoint 1‖/(‖diskPoint 1‖^2+1) at hn
    norm_num [point_norm0,point_norm1] at hn
  · exfalso
    change 2*‖diskPoint 0‖/(‖diskPoint 0‖^2+1)=2*‖diskPoint 2‖/(‖diskPoint 2‖^2+1) at hn
    norm_num [point_norm0,point_norm2] at hn
  · exfalso
    change 2*‖diskPoint 1‖/(‖diskPoint 1‖^2+1)=2*‖diskPoint 0‖/(‖diskPoint 0‖^2+1) at hn
    norm_num [point_norm1,point_norm0] at hn
  · rfl
  · exfalso
    change 2*‖diskPoint 1‖/(‖diskPoint 1‖^2+1)=2*‖diskPoint 2‖/(‖diskPoint 2‖^2+1) at hn
    norm_num [point_norm1,point_norm2] at hn
  · exfalso
    change 2*‖diskPoint 2‖/(‖diskPoint 2‖^2+1)=2*‖diskPoint 0‖/(‖diskPoint 0‖^2+1) at hn
    norm_num [point_norm2,point_norm0] at hn
  · exfalso
    change 2*‖diskPoint 2‖/(‖diskPoint 2‖^2+1)=2*‖diskPoint 1‖/(‖diskPoint 1‖^2+1) at hn
    norm_num [point_norm2,point_norm1] at hn
  · rfl

theorem center_inner (R : Radii)
    (h : ∀ p : BlackDomain, ‖(blackSphere p).val.1‖<R.r)
    (i : Fin 3) : ‖center R.r i‖<1 := by
  let hc := fun p : BlackDomain => (h p).le
  obtain ⟨e,he,_,hf⟩ := source_arc_profiles R hc
  have heq := hf 2 (by simpa using he.le)
  have hm : center R.r i ∈ range (fun i => profile R.r i (angleParam 2)) := ⟨i,rfl⟩
  rw [← heq] at hm
  obtain ⟨p,_,hp⟩ := hm
  rw [← hp]
  change ‖R.r⁻¹ • (blackSphere p).val.1‖<1
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr R.r_pos.le),← div_eq_inv_mul]
  exact (div_lt_one R.r_pos).mpr (h p)

/-- Shrink the common arc so that all three actual moving profiles
lie in mutually disjoint support balls about their central values. -/
theorem small_arc (r : ℝ) (hr : 0<r) (S : Supports (center r))
    (e : ℝ) (he : 0<e) :
    ∃ ε : ℝ, 0<ε ∧ ε≤e ∧ ∀ s, |s-2|≤ε →
      (angleParam s:ℂ).re<0 ∧
        ∀ i, ‖profile r i (angleParam s)-center r i‖<S.r := by
  let P (i : Fin 3) (s : ℝ) := profile r i (angleParam s)
  let A : Set ℝ := {s | (angleParam s:ℂ).re<0}
  have ha : IsOpen A := isOpen_lt
    (Complex.continuous_re.comp (continuous_subtype_val.comp angleParam_continuous)) continuous_const
  have htwo : (2:ℝ)∈A := by
    change (angleParam 2:ℂ).re<0
    rw [angleParam_center]
    norm_num [negativeAngle,circleOf]
  have hp (i : Fin 3) : ContinuousOn (P i) A :=
    (profile_continuousOn r hr i).comp angleParam_continuous.continuousOn (fun s hs => hs)
  let B (i : Fin 3) : Set ℝ := {s | ‖P i s-center r i‖<S.r}
  have hb (i : Fin 3) : IsOpen (A∩B i) := by
    exact ((hp i).sub (continuousOn_const : ContinuousOn (fun _ : ℝ => center r i) A)).norm.isOpen_inter_preimage ha
      (isOpen_Iio : IsOpen (Iio S.r))
  have hmem (i : Fin 3) : (2:ℝ)∈A∩B i := by
    refine ⟨htwo,?_⟩
    change ‖center r i-center r i‖<S.r
    rw [sub_self,norm_zero]
    exact S.pos
  let O := (A∩B 0)∩(A∩B 1)∩(A∩B 2)
  have ho : IsOpen O := ((hb 0).inter (hb 1)).inter (hb 2)
  have h2 : (2:ℝ)∈O := ⟨⟨hmem 0,hmem 1⟩,hmem 2⟩
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp ho 2 h2
  let ε := min e (δ/2)
  have hε : 0<ε := lt_min he (by positivity)
  have hεe : ε≤e := min_le_left _ _
  have hεδ : ε≤δ/2 := min_le_right _ _
  refine ⟨ε,hε,hεe,?_⟩
  intro s hs
  have hm : s∈Metric.ball (2:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq]
    linarith
  have hO : s∈O := hd hm
  refine ⟨hO.1.1.1,?_⟩
  intro i
  fin_cases i
  · exact hO.1.1.2
  · exact hO.1.2.2
  · exact hO.2.2

def displacement (r ε : ℝ) (w : Circle) (i : Fin 3) : ℂ :=
  profile r i (angleParam (arcCoord ε w))-center r i

theorem displacement_continuous (r ε : ℝ) (hr : 0<r)
    (h : ∀ w : Circle, (angleParam (arcCoord ε w):ℂ).re<0) (i : Fin 3) :
    Continuous (fun w => displacement r ε w i) := by
  have hg := angleParam_continuous.comp (arcCoord_continuous ε)
  have hc := (profile_continuousOn r hr i).comp_continuous hg h
  exact hc.sub continuous_const

theorem displacement_value (r ε s : ℝ) (hε : ε<1) (hs : |s-2|≤ε) (i : Fin 3) :
    displacement r ε (meridianParam (s:AddCircle (4:ℝ))) i =
      profile r i (angleParam s)-center r i := by
  rw [displacement,arcCoord_value ε s hε hs]

/-! Static checker punctures, followed by a radial warp matching
the exact positive linear scale of the checker base paths. -/
variable {l h : ℝ}

def anchor (M : Model l h) (i : Fin 3) : ℂ :=
  (M.a/10000) • ((69:ℂ)*direction i)

theorem anchor_bound (M : Model l h) (i : Fin 3) :
    ‖anchor M i‖≤M.a*69/100 := by
  have hp : 0≤M.a/10000 := div_nonneg M.a_pos.le (by norm_num)
  rw [anchor,norm_smul,Real.norm_of_nonneg hp,norm_mul]
  have h : ‖(69:ℂ)‖=69 := by norm_num
  rw [h]
  have hb := mul_le_mul_of_nonneg_left (direction_bound i) (show (0:ℝ)≤69 by norm_num)
  have hc := mul_le_mul_of_nonneg_left hb hp
  linarith [M.a_pos]

theorem anchor_inner (M : Model l h) (i : Fin 3) : ‖anchor M i‖<1 := by
  have hb := anchor_bound M i
  linarith [M.a_lt,M.a_pos]

theorem anchor_injective (M : Model l h) : Function.Injective (anchor M) := by
  intro i j he
  unfold anchor at he
  rw [Complex.real_smul,Complex.real_smul] at he
  have hn : (↑(M.a/10000):ℂ)≠0 := Complex.ofReal_ne_zero.mpr
    (div_pos M.a_pos (by norm_num)).ne'
  exact direction_injective (mul_left_cancel₀ (by norm_num : (69:ℂ)≠0) (mul_left_cancel₀ hn he))

def anchorRadius (M : Model l h) : ℝ := M.a*69/100

def targetRadius (M : Model l h) (ε : ℝ) (w : Circle) : ℝ :=
  M.a*baseScale (index l h (arcCoord ε w))/100

theorem anchorRadius_pos (M : Model l h) : 0<anchorRadius M := by
  unfold anchorRadius
  linarith [M.a_pos]

theorem anchorRadius_lt (M : Model l h) : anchorRadius M<1 := by
  unfold anchorRadius
  linarith [M.a_pos,M.a_lt]

theorem targetRadius_bounds (M : Model l h) (ε : ℝ) (w : Circle) :
    0<targetRadius M ε w ∧ targetRadius M ε w<1 := by
  have hpos := baseScale_pos (index l h (arcCoord ε w))
  have hb : baseScale (index l h (arcCoord ε w))≤88 := by
    unfold baseScale
    linarith [clip_le_one ((index l h (arcCoord ε w)-1)/4)]
  unfold targetRadius
  constructor
  · exact div_pos (mul_pos M.a_pos hpos) (by norm_num)
  · have hh := mul_le_mul_of_nonneg_left hb M.a_pos.le
    linarith [M.a_lt,M.a_pos]

theorem targetRadius_continuous (M : Model l h) (ε : ℝ) :
    Continuous (targetRadius M ε) :=
  (continuous_const.mul (baseScale_continuous.comp
    ((index_continuous l h).comp (arcCoord_continuous ε)))).div_const _

def checkerScale (M : Model l h) (ε : ℝ) : Torus ≃ₜ Torus :=
  radialTorus (anchorRadius M) (anchorRadius_pos M) (anchorRadius_lt M)
    (targetRadius M ε) (targetRadius_continuous M ε) (targetRadius_bounds M ε)

theorem checkerScale_boundary (M : Model l h) (ε : ℝ) (v w : Circle) :
    checkerScale M ε (asDisk v,w)=(asDisk v,w) := by
  apply Prod.ext
  · apply Subtype.ext
    change radialMap (anchorRadius M) (targetRadius M ε w) v.val=v.val
    rw [radialMap,circleNorm,scale_boundary (anchorRadius_pos M) (anchorRadius_lt M)]
    simp
  · rfl

theorem checkerScale_angle (M : Model l h) (ε : ℝ) (x : Torus) :
    (checkerScale M ε x).2=x.2 := rfl

theorem checkerScale_value (M : Model l h) (ε s : ℝ) (hε : ε<1)
    (hs : |s-2|≤ε) (i : Fin 3) :
    checkerScale M ε (diskOf (anchor M i) (anchor_inner M i).le,
      meridianParam (s:AddCircle (4:ℝ)))=baseInTorus M i s := by
  apply Prod.ext
  · apply Subtype.ext
    change radialMap (anchorRadius M)
      (targetRadius M ε (meridianParam (s:AddCircle (4:ℝ)))) (anchor M i)=scaledBase M i s
    rw [radialMap,scale_small (anchorRadius_pos M) (anchorRadius_lt M) (anchor_bound M i)]
    unfold targetRadius
    rw [arcCoord_value ε s hε hs,scaledBase,curve_middle _ _ (index_bounds l h s).1 (index_bounds l h s).2]
    have he : M.a*baseScale (index l h s)/100 / anchorRadius M = baseScale (index l h s)/69 := by
      unfold anchorRadius
      field_simp [M.a_pos.ne']
      <;> ring
    rw [he,anchor,baseCoeff,Complex.real_smul,Complex.real_smul,Complex.ofReal_div]
    push_cast
    ring
  · rfl

def sourceTorus (R : Radii)
    (hR : ∀ p : BlackDomain, ‖(blackSphere p).val.1‖<R.r) : Set Torus :=
  range (blackInTorus R (fun p => (hR p).le))

def closedArc (ε : ℝ) : Set Circle :=
  {w | ∃ s : ℝ, |s-2|≤ε ∧ meridianParam (s:AddCircle (4:ℝ))=w}

def openArc (ε : ℝ) : Set Circle :=
  {w | ∃ s : ℝ, |s-2|<ε ∧ meridianParam (s:AddCircle (4:ℝ))=w}

structure Match where
  R : Radii
  inside : ∀ p : BlackDomain, ‖(blackSphere p).val.1‖<R.r
  ε : ℝ
  pos : 0<ε
  small : ε<1
  M : Model (2-ε) (2+ε)
  H : Torus ≃ₜ Torus
  boundary : ∀ v w : Circle, H (asDisk v,w)=(asDisk v,w)
  angle : ∀ x : Torus, (H x).2=x.2
  fibres : ∀ s : ℝ, |s-2|≤ε →
    H '' (sourceTorus R inside ∩ {x | x.2=meridianParam (s:AddCircle (4:ℝ))}) =
      range (fun i : Fin 3 => baseInTorus M i s)
  labelled : ∀ s : ℝ, |s-2|≤ε → ∀ (i : Fin 3) (p : BlackDomain),
    (blackInTorus R (fun p => (inside p).le) p).1.val = profile R.r i (angleParam s) →
    (blackInTorus R (fun p => (inside p).le) p).2 = meridianParam (s:AddCircle (4:ℝ)) →
    H (blackInTorus R (fun p => (inside p).le) p) = baseInTorus M i s

/-- Construct one genuine boundary-relative coordinate change matching
all three actual source profiles throughout the full chosen arc. -/
theorem match_exists : Nonempty Match := by
  obtain ⟨R,hR⟩ := strict_cap
  let hc := fun p : BlackDomain => (hR p).le
  obtain ⟨e,he,he',hprofile⟩ := source_arc_profiles R hc
  obtain ⟨S⟩ := supports_exist (center R.r) (center_inner R hR) (center_injective R.r R.r_pos)
  obtain ⟨ε,hε,hεe,hmove⟩ := small_arc R.r R.r_pos S e he
  have hε' : ε<1 := hεe.trans_lt he'
  obtain ⟨M⟩ := model_exists (2-ε) (2+ε) (by linarith) (by linarith) (by linarith)
  have hdis : ∀ w i, ‖displacement R.r ε w i‖<S.r := fun w i =>
    (hmove (arcCoord ε w) (arcCoord_range ε hε.le w)).2 i
  have hdcont : ∀ i, Continuous (fun w => displacement R.r ε w i) :=
    displacement_continuous R.r ε R.r_pos
      (fun w => (hmove _ (arcCoord_range ε hε.le w)).1)
  let P := motion S (displacement R.r ε) hdis hdcont
  obtain ⟨G,hG,hG'⟩ := match_triples (center R.r) (anchor M)
    (center_inner R hR) (anchor_inner M)
    (center_injective R.r R.r_pos) (anchor_injective M)
  let Q : Torus ≃ₜ Torus := (restrictDisk G hG).prodCongr (Homeomorph.refl Circle)
  let H := (P.symm.trans Q).trans (checkerScale M ε)
  have hP : ∀ v w : Circle, P (asDisk v,w)=(asDisk v,w) :=
    motion_boundary S _ hdis hdcont
  have hPa : ∀ x : Torus, (P x).2=x.2 := motion_angle S _ hdis hdcont
  have hHa : ∀ x : Torus, (H x).2=x.2 := by
    intro x
    change (checkerScale M ε (Q (P.symm x))).2=x.2
    rw [checkerScale_angle]
    change (P.symm x).2=x.2
    rw [← hPa (P.symm x),P.apply_symm_apply]
  refine ⟨⟨R,hR,ε,hε,hε',M,H,?_,hHa,?_,?_⟩⟩
  · intro v w
    change checkerScale M ε (Q (P.symm (asDisk v,w)))=_
    rw [boundary_inverse P hP]
    have heq : Q (asDisk v,w)=(asDisk v,w) :=
      Prod.ext (restrictDisk_boundary G hG v) rfl
    rw [heq,checkerScale_boundary]
  · intro s hs
    let w := meridianParam (s:AddCircle (4:ℝ))
    have hh := hprofile s (hs.trans hεe)
    rw [angle_coordinate] at hh
    let c (i : Fin 3) : Torus := (diskOf (center R.r i) (center_inner R hR i).le,w)
    have hpc (i : Fin 3) : (P (c i)).1.val=profile R.r i (angleParam s) := by
      change (motion S (displacement R.r ε) hdis hdcont
        (diskOf (center R.r i) (center_inner R hR i).le,w)).1.val=_
      rw [motion_centers S _ hdis hdcont (fun i => (center_inner R hR i).le),
        displacement_value R.r ε s hε' hs]
      abel
    have hqc (i : Fin 3) : Q (c i)=(diskOf (anchor M i) (anchor_inner M i).le,w) := by
      apply Prod.ext
      · apply Subtype.ext
        exact hG' i
      · rfl
    have hHc (i : Fin 3) : H (P (c i))=baseInTorus M i s := by
      change checkerScale M ε (Q (P.symm (P (c i))))=_
      rw [P.symm_apply_apply,hqc]
      exact checkerScale_value M ε s hε' hs i
    ext x
    constructor
    · rintro ⟨y,⟨⟨p,rfl⟩,hp⟩,rfl⟩
      have hy : (blackInTorus R hc p).1.val ∈
          {z : ℂ | ∃ p : BlackDomain, (blackInTorus R hc p).2=w ∧ (blackInTorus R hc p).1.val=z} :=
        ⟨p,hp,rfl⟩
      rw [hh] at hy
      obtain ⟨i,hi⟩ := hy
      have heq : P (c i)=blackInTorus R hc p := by
        apply Prod.ext
        · exact Subtype.ext ((hpc i).trans (by simpa only [angle_coordinate] using hi))
        · rw [hPa]
          exact hp.symm
      exact ⟨i,(hHc i).symm.trans (congrArg H heq)⟩
    · rintro ⟨i,rfl⟩
      have hy : profile R.r i (meridianParam (s:AddCircle (4:ℝ))) ∈
          range (fun i => profile R.r i (meridianParam (s:AddCircle (4:ℝ)))) := ⟨i,rfl⟩
      rw [← hh] at hy
      obtain ⟨p,hp,hi⟩ := hy
      have heq : P (c i)=blackInTorus R hc p := by
        apply Prod.ext
        · exact Subtype.ext ((hpc i).trans (by simpa only [angle_coordinate] using hi.symm))
        · rw [hPa]
          exact hp.symm
      refine ⟨blackInTorus R hc p,⟨⟨p,rfl⟩,hp⟩,?_⟩
      rw [← heq,hHc]

  · intro s hs i p hp hphase
    let w := meridianParam (s:AddCircle (4:ℝ))
    let c (i : Fin 3) : Torus := (diskOf (center R.r i) (center_inner R hR i).le,w)
    have hpc (i : Fin 3) : (P (c i)).1.val=profile R.r i (angleParam s) := by
      change (motion S (displacement R.r ε) hdis hdcont
        (diskOf (center R.r i) (center_inner R hR i).le,w)).1.val=_
      rw [motion_centers S _ hdis hdcont (fun i => (center_inner R hR i).le),
        displacement_value R.r ε s hε' hs]
      abel
    have hqc (i : Fin 3) : Q (c i)=(diskOf (anchor M i) (anchor_inner M i).le,w) := by
      apply Prod.ext
      · apply Subtype.ext
        exact hG' i
      · rfl
    have hHc (i : Fin 3) : H (P (c i))=baseInTorus M i s := by
      change checkerScale M ε (Q (P.symm (P (c i))))=_
      rw [P.symm_apply_apply,hqc]
      exact checkerScale_value M ε s hε' hs i
    have heq : P (c i)=blackInTorus R hc p := by
      apply Prod.ext
      · exact Subtype.ext ((hpc i).trans hp.symm)
      · rw [hPa]
        exact hphase.symm
    rw [← heq,hHc]

def replacement (N : Match) : Torus ≃ₜ Torus :=
  conjugate N.H (exterior N.M)

theorem replacement_seam (N : Match) (b : Boundary) :
    replacement N (plusOne b)=meridional (seamChange N.M.correction b) :=
  conjugate_seam N.H (exterior N.M) N.M.correction N.boundary (exterior_seam N.M) b

theorem replacement_fixed (N : Match) (x : Torus) (hx : x.2∉openArc N.ε) :
    replacement N x=x := by
  apply conjugate_fixed_off N.H (exterior N.M) (openArc N.ε) N.angle _ x hx
  intro y hy
  obtain ⟨s,hs,he⟩ := AddCircle.eq_coe_Ico (meridianParam.symm y.2)
  have hw : meridianParam (s:AddCircle (4:ℝ))=y.2 := by rw [he,meridianParam.apply_symm_apply]
  have ho : s≤2-N.ε ∨ 2+N.ε≤s := by
    by_contra hn
    push_neg at hn
    exact hy ⟨s,abs_lt.mpr ⟨by linarith,by linarith⟩,hw⟩
  apply exterior_fixed
  rw [← hw]
  exact localFactor_off _ _ _ N.M.order hs ho

/-- The selected source point on labelled strand i is carried to the
    exact checker point on that same strand, rather than only to an
    unlabelled member of the transverse fibre. -/
theorem labelled_replacement (N : Match) (s : ℝ) (hs : |s-2|≤N.ε)
    (i : Fin 3) (p : BlackDomain)
    (hp : (blackInTorus N.R (fun p => (N.inside p).le) p).1.val =
      profile N.R.r i (angleParam s))
    (hphase : (blackInTorus N.R (fun p => (N.inside p).le) p).2 =
      meridianParam (s:AddCircle (4:ℝ))) :
    ((N.H (replacement N (blackInTorus N.R (fun p => (N.inside p).le) p))).1.val,
      (N.H (replacement N (blackInTorus N.R (fun p => (N.inside p).le) p))).2) =
    (scaledTwisted N.M i s,meridianParam (s:AddCircle (4:ℝ))) := by
  have hb := abs_le.mp hs
  have ht : s∈Ico (0:ℝ) 4 := ⟨by linarith [N.small],by linarith [N.small]⟩
  have he := conjugate_coordinate N.H (exterior N.M)
    (blackInTorus N.R (fun p => (N.inside p).le) p)
  change N.H (replacement N (blackInTorus N.R (fun p => (N.inside p).le) p)) =
    exterior N.M (N.H (blackInTorus N.R (fun p => (N.inside p).le) p)) at he
  rw [he,N.labelled s hs i p hp hphase]
  exact checker_paths N.M i s ht

def twistedFibre (N : Match) (s : ℝ) : Set Torus :=
  {x | ∃ i : Fin 3, x.1.val=scaledTwisted N.M i s ∧
    x.2=meridianParam (s:AddCircle (4:ℝ))}

theorem exact_replacement_fibre (N : Match) (s : ℝ) (hs : |s-2|≤N.ε) :
    N.H '' (replacement N '' (sourceTorus N.R N.inside ∩
      {x | x.2=meridianParam (s:AddCircle (4:ℝ))})) = twistedFibre N s := by
  have hb := abs_le.mp hs
  have ht : s∈Ico (0:ℝ) 4 := ⟨by linarith [N.small],by linarith [N.small]⟩
  have himage : N.H '' (replacement N '' (sourceTorus N.R N.inside ∩
      {x | x.2=meridianParam (s:AddCircle (4:ℝ))})) =
      exterior N.M '' (N.H '' (sourceTorus N.R N.inside ∩
      {x | x.2=meridianParam (s:AddCircle (4:ℝ))})) := by
    rw [Set.image_image,Set.image_image]
    apply congrArg (fun f : Torus → Torus => f '' _)
    funext x
    exact conjugate_coordinate N.H (exterior N.M) x
  rw [himage,N.fibres s hs]
  ext x
  constructor
  · rintro ⟨y,⟨i,rfl⟩,rfl⟩
    have he := checker_paths N.M i s ht
    exact ⟨i,congrArg Prod.fst he,congrArg Prod.snd he⟩
  · rintro ⟨i,hi,hi'⟩
    have he := checker_paths N.M i s ht
    refine ⟨baseInTorus N.M i s,⟨i,rfl⟩,?_⟩
    exact Prod.ext (Subtype.ext ((congrArg Prod.fst he).trans hi.symm))
      ((congrArg Prod.snd he).trans hi'.symm)

def remainder (N : Match) : Set Torus :=
  sourceTorus N.R N.inside \ {x | x.2∈openArc N.ε}

def inserted (N : Match) : Set Torus :=
  ⋃ s ∈ {s : ℝ | |s-2|≤N.ε}, N.H.symm '' twistedFibre N s

/-- Full relative replacement: retain the original complementary arcs
pointwise, including the end fibres; the inserted paths are exactly
the checker central strands in the constructed coordinates. -/
theorem relative_replacement (N : Match) :
    replacement N '' sourceTorus N.R N.inside=inserted N∪remainder N := by
  have hpre (s : ℝ) (hs : |s-2|≤N.ε) :
      replacement N '' (sourceTorus N.R N.inside ∩
        {x | x.2=meridianParam (s:AddCircle (4:ℝ))}) =
        N.H.symm '' twistedFibre N s := by
    rw [← exact_replacement_fibre N s hs,Set.image_image]
    have he : (fun x : Torus => N.H.symm (N.H x)) = id := funext N.H.symm_apply_apply
    rw [he,Set.image_id]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    by_cases hw : y.2∈openArc N.ε
    · obtain ⟨s,hs,he⟩ := hw
      left
      apply mem_iUnion.mpr
      refine ⟨s,mem_iUnion.mpr ⟨hs.le,?_⟩⟩
      rw [← hpre s hs.le]
      exact ⟨y,⟨hy,he.symm⟩,rfl⟩
    · right
      rw [replacement_fixed N y hw]
      exact ⟨hy,hw⟩
  · rintro (hx|hx)
    · simp only [inserted,mem_iUnion] at hx
      obtain ⟨s,hh,hx⟩ := hx
      rw [← hpre s hh] at hx
      exact image_subset _ inter_subset_left hx
    · exact ⟨x,hx.1,replacement_fixed N x hx.2⟩

/-- Actual filling equivalence for this relative representative, with
arbitrary additional attachments retained. -/
def sourceReplacementFilling {B V : Type*} [TopologicalSpace V] (N : Match)
    (U : Set Torus) (hu : ∀ b, plusOne b∉U) (e : B → Cut U) (j : B → V) :
    Glued (Sum.elim (plusCut U hu) e) (bothInclusions j) ≃ₜ
    Glued (Sum.elim (RelativeExteriorConjugation.targetCut (replacement N) N.M.correction
        (replacement_seam N) U hu)
      (fun b => cutHomeo (replacement N) U (e b))) (bothInclusions j) :=
  relativePlusWithOthers (replacement N) N.M.correction N.M.correction_continuous
    (replacement_seam N) U hu e j

#print axioms strict_cap
#print axioms center_injective
#print axioms center_inner
#print axioms small_arc
#print axioms displacement_continuous
#print axioms checkerScale_value
#print axioms match_exists
#print axioms replacement_seam
#print axioms replacement_fixed
#print axioms labelled_replacement
#print axioms exact_replacement_fibre
#print axioms relative_replacement
#print axioms sourceReplacementFilling
end KnotGeometry.SourceCheckerMatch
