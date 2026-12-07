import KnotGeometry.BlueUpperBoxPlacement
import KnotGeometry.BluePolarCompression

/-! Choose the corrected upper marking before compressing the actual
blue tube. The upper tube is restricted in that marking, so its full
parametrization is fixed by the subsequent compression. All retained
attachments are unchanged. The transported blue tube has exact meridian
sections in the corrected marking, including the fixed phase -i. -/
noncomputable section
namespace KnotGeometry.BlueCorrectedMeridian
open Set FramedTubes FramingCoordinates StereographicExterior PolygonCycle PolygonRealization
open BlueSlideExterior BlueRadialAdmissible BlueDiskNeighborhood BlueNestedPair
open BlueUpperChartGerms BlueUpperBoxPlacement BoxGermExtension BlueUpperGermMotion
open BluePolarCompression CoreTubeFilling ExteriorTubePullback FramedTubeRestrictionAt
open scoped Topology
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

def phase : Circle := ⟨-Complex.I,by rw [Metric.mem_sphere,dist_zero_right,norm_neg,Complex.norm_I]⟩

theorem phase_val (w : Circle) : (phase*w).val=(⟨w.val.im,-w.val.re⟩ : ℂ) := by
  rw [Circle.coe_mul]
  change -Complex.I*w.val= _
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

def meridianDisk (r : ℝ) (hr : 0<r) (hr' : r<1) (w : Circle) : Disk :=
  diskOf (r • (phase*w).val) (by rw [norm_smul,Real.norm_of_nonneg hr.le,circleNorm,mul_one]; exact hr'.le)

theorem meridianDisk_norm (r : ℝ) (hr : 0<r) (hr' : r<1) (w : Circle) : ‖(meridianDisk r hr hr' w).val‖=r := by
  change ‖r • (phase*w).val‖=r
  rw [norm_smul,Real.norm_of_nonneg hr.le,circleNorm,mul_one]

variable {E : Admissible} {R : Restriction E} (C : ClearSystem E R)

/-- The outer marking is changed only by a relative ambient map. It
is not an arbitrary normal framing of the upper curve. -/
structure Corrected where
  outer : FramedTubes Sphere3 Unit
  L : FramedTubes Sphere3 Ind
  r : ℝ
  pos : 0<r
  lt_one : r<1
  upper_concentric : ∀ t : Torus,L.tube upperIndex t=outer.tube () (coreMap r pos lt_one t)
  retained_avoid : ∀ j : Ind,j=lowerIndex ∨ j=redIndex → ∀ t u : Torus,outer.tube () t≠L.tube j u
  outer_boundary : ∀ b : Boundary,outer.tube () (fillingInclusion b)=(Q C).tube () (fillingInclusion b)
  lower_exact : ∀ t : Torus,L.tube lowerIndex t=C.L.tube lowerIndex t
  red_exact : ∀ t : Torus,L.tube redIndex t=C.L.tube redIndex t
  filling : Filled (BlueActualDetour.actual E.D) ≃ₜ Filled L
  radius : Disk → ℝ
  radius_pos : ∀ z,0<radius z
  radius_lt : ∀ z,radius z<1
  longitude : Disk → Circle
  exact_blue : ∀ z w,L.tube blueIndex (z,w)=outer.tube () (meridianDisk (radius z) (radius_pos z) (radius_lt z) w,longitude z)

/-- The actual scalar profile in the corrected marking. The positive
angular slope uses the actual polygon longitude, not a chosen orientation. -/
structure SectionData (N : Corrected C) where
  k : ℝ
  k_pos : 0<k
  k_lt : k<1
  f : ℝ × ℝ → ℝ
  continuous_f : Continuous f
  η : ℝ
  η_pos : 0<η
  strict_f : ∀ h : ℝ,|h|≤η → StrictMonoOn (fun x => f (1+x,h)) (Icc (-η) η)
  κ : ℝ
  κ_pos : 0<κ
  w₀ : _root_.Circle
  radius_eq : ∀ z,N.radius z=f (BluePolarTube.rad k z,BluePolarTube.ht k z)
  longitude_eq : ∀ z,N.longitude z=w₀*Circle.exp (κ*BluePolarTube.ht k z)

/-- The actual marked polygon longitude has positive exponential
slope along its parameter, including at the upper puncture. -/
theorem longitude_exp (t : Time) : BlueParallelBand.longitude t=
    Circle.exp (2*Real.pi/period BlueParallelBand.P.n*timeCoord BlueParallelBand.edge t) := by
  change AddCircle.homeomorphCircle (period_pos BlueParallelBand.P.n).ne'
    (↑(timeCoord BlueParallelBand.edge t):AddCircle (period BlueParallelBand.P.n))=_
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]

/-- Exact full meridian sections in a boundary-fixed actual upper
marking. The two ambient motions are deliberately ordered: first
remark the upper tube, then compress the blue tube after restricting
the remarked upper tube in the fixed open set. -/
theorem corrected_profile_exists : ∃ N : Corrected C, Nonempty (SectionData C N) := by
  let b := min (E.D.ρ/4) (1/2)
  have hb : 0<b := lt_min (by linarith [E.D.positive]) (by norm_num)
  have hb' : b≤1 := (min_le_right _ _).trans (by norm_num)
  have hρ : 0<E.D.ρ := E.D.positive
  have hbr : 2*b<E.D.ρ := by linarith [min_le_left (E.D.ρ/4) (1/2 : ℝ)]
  obtain ⟨G⟩ := model_exists b hb
  obtain ⟨d,hd,hdb,hexact⟩ := ambient_exact G
  let F := ambient G
  have hfixedCore := ambient_core C G hb' hbr hρ
  have hfixedOther := ambient_retained C G hb' hbr hρ
  obtain ⟨M,⟨D⟩⟩ := polar_motion_profile_exists C (d/65) (by positivity)
  let L₀ := C.L.push F
  let Q₀ := BluePreferredSystem.single L₀ upperIndex
  have hU (w : Circle) : L₀.tube upperIndex (zeroDisk,w)∈M.U := by
    change F (C.L.tube upperIndex (zeroDisk,w))∈M.U
    rw [hfixedCore]
    exact M.upper_core w
  obtain ⟨r,hr,hr',hfit⟩ := restrict_core (L₀.tube upperIndex) (L₀.continuous_tube _) M.U M.U_open hU
  let A := restrictAt L₀ upperIndex r hr hr'
  let B := restrictAt A blueIndex M.s M.s_pos M.s_lt
  let L := B.push M.H
  have hup (t : Torus) : L.tube upperIndex t=Q₀.tube () (coreMap r hr hr' t) := by
    change M.H ((restrictAt A blueIndex M.s M.s_pos M.s_lt).tube upperIndex t)=_
    rw [other _ _ _ _ _ _ (by decide : upperIndex≠blueIndex)]
    change M.H ((restrictAt L₀ upperIndex r hr hr').tube upperIndex t)=_
    rw [chosen,M.fixed _ (hfit t)]
    rfl
  have hkeep (j : Ind) (hj : j=lowerIndex ∨ j=redIndex) (t : Torus) : L.tube j t=C.L.tube j t := by
    have hb' : j≠blueIndex := by rcases hj with rfl|rfl <;> decide
    have hu' : j≠upperIndex := by rcases hj with rfl|rfl <;> decide
    change M.H ((restrictAt A blueIndex M.s M.s_pos M.s_lt).tube j t)=_
    rw [other _ _ _ _ _ _ hb']
    change M.H ((restrictAt L₀ upperIndex r hr hr').tube j t)=_
    rw [other _ _ _ _ _ _ hu']
    change M.H (F (C.L.tube j t))=_
    rw [hfixedOther j hu',M.fixed]
    rcases hj with rfl|rfl
    · exact M.lower_tube t
    · exact M.red_tube t
  have hblue (z : Disk) (w : Circle) : L.tube blueIndex (z,w)=sphereEmbed (M.radius z • w.val+BluePolarCompression.p,M.height z) := by
    change M.H ((restrictAt A blueIndex M.s M.s_pos M.s_lt).tube blueIndex (z,w))=_
    rw [chosen]
    change M.H ((restrictAt L₀ upperIndex r hr hr').tube blueIndex (coreMap M.s M.s_pos M.s_lt (z,w)))=_
    rw [other _ _ _ _ _ _ (by decide : blueIndex≠upperIndex)]
    change M.H (F (C.L.tube blueIndex (coreMap M.s M.s_pos M.s_lt (z,w))))=_
    rw [hfixedOther blueIndex (by decide),M.exact_blue]
  let rad : Disk → ℝ := fun z => 65*M.radius z/E.D.ρ
  have radpos (z : Disk) : 0<rad z := div_pos (mul_pos (by norm_num) (M.radius_pos z)) hρ
  have radlt (z : Disk) : rad z<1 := by
    apply (div_lt_one hρ).mpr
    have h := M.radius_small z
    change 65*M.radius z<E.D.ρ
    linarith [min_le_left (E.D.ρ/4) (1/2 : ℝ)]
  let t (z : Disk) : Time := ⟨(M.height z/2+10)/20,by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (M.height_small z)
    have hb₁ : b≤1/2 := min_le_right _ _
    constructor <;> linarith⟩
  let lon : Disk → Circle := fun z => BlueParallelBand.longitude (t z)
  suffices hh : ∃ N : Corrected C, N.radius=rad ∧ N.longitude=lon by
    obtain ⟨N,hNrad,hNlon⟩ := hh
    let f : ℝ × ℝ → ℝ := fun q => 65*D.f q/E.D.ρ
    let κ := Real.pi/(20*period BlueParallelBand.P.n)
    let w₀ : _root_.Circle := BlueParallelBand.longitude BlueSlideDisk.middleTime
    have hκ : 0<κ := div_pos Real.pi_pos (by have := period_pos BlueParallelBand.P.n; positivity)
    refine ⟨N,⟨D.k,D.k_pos,D.k_lt,f,((continuous_const.mul D.continuous_f).div_const _),D.η,D.η_pos,?_,κ,hκ,w₀,?_,?_⟩⟩
    · intro h hh x hx y hy hxy
      exact (div_lt_div_iff_of_pos_right hρ).mpr (mul_lt_mul_of_pos_left (D.strict_f h hh hx hy hxy) (by norm_num))
    · intro z
      rw [hNrad]
      change 65*M.radius z/E.D.ρ=f _
      rw [D.radius_eq]
    · intro z
      rw [hNlon]
      change BlueParallelBand.longitude (t z)=w₀*Circle.exp (κ*BluePolarTube.ht D.k z)
      rw [longitude_exp,show w₀=BlueParallelBand.longitude BlueSlideDisk.middleTime from rfl,longitude_exp,← Circle.exp_add,← D.height_eq]
      congr 1
      unfold timeCoord t BlueSlideDisk.middleTime κ
      simp only
      field_simp [(period_pos BlueParallelBand.P.n).ne'] <;> ring
  refine ⟨⟨Q₀,L,r,hr,hr',hup,?_,?_,hkeep lowerIndex (Or.inl rfl),hkeep redIndex (Or.inr rfl),?_,rad,radpos,radlt,lon,?_⟩,rfl,rfl⟩
  · intro j hj x y he
    change F (C.L.tube upperIndex x)=L.tube j y at he
    rw [hkeep j hj,← hfixedOther j (by rcases hj with rfl|rfl <;> decide) y] at he
    have h := C.L.component_of_eq (F.injective he)
    rcases hj with rfl|rfl <;> contradiction
  · intro v
    change F (C.L.tube upperIndex (fillingInclusion v))=C.L.tube upperIndex (fillingInclusion v)
    apply ambient_off C G hb' hbr hρ
    rintro ⟨u,hu,he⟩
    have hh := C.L.injective_tube upperIndex he
    change ‖u.1.val‖<1 at hu
    rw [hh] at hu
    change ‖v.1.val‖<1 at hu
    rw [circleNorm] at hu
    exact (lt_irrefl _ hu)
  · exact C.filling.trans ((C.L.filledPush F).trans ((FramedTubeRestrictionAt.filling L₀ upperIndex r hr hr').symm.trans
      ((FramedTubeRestrictionAt.filling A blueIndex M.s M.s_pos M.s_lt).symm.trans (B.filledPush M.H))))
  · intro z w
    rw [hblue]
    change sphereEmbed (M.radius z • w.val+BluePolarCompression.p,M.height z)=
      F (C.L.tube upperIndex (meridianDisk (rad z) (radpos z) (radlt z) w,lon z))
    change _=F (C.L.tube upperIndex (meridianDisk (rad z) (radpos z) (radlt z) w,BlueParallelBand.longitude (t z)))
    rw [BluePeripheralSource.upper_section]
    let u := 65*M.radius z*w.val.im
    let v := -(65*M.radius z*w.val.re)
    let l := M.height z/2
    have hu : |u|≤d := by
      unfold u
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<65),abs_of_pos (M.radius_pos z)]
      have hn := (Complex.abs_im_le_norm w.val).trans_eq (circleNorm w)
      have hm := mul_le_of_le_one_right (mul_nonneg (by norm_num : (0:ℝ)≤65) (M.radius_pos z).le) hn
      linarith [M.radius_small z]
    have hv : |v|≤d := by
      unfold v
      rw [abs_neg,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<65),abs_of_pos (M.radius_pos z)]
      have hn := (Complex.abs_re_le_norm w.val).trans_eq (circleNorm w)
      have hm := mul_le_of_le_one_right (mul_nonneg (by norm_num : (0:ℝ)≤65) (M.radius_pos z).le) hn
      linarith [M.radius_small z]
    have hl : |l|≤d := by unfold l; rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [M.height_small z]
    have hp : (20+20*(t z).val,200+E.D.ρ*(meridianDisk (rad z) (radpos z) (radlt z) w).val.re,
      -1+2*(t z).val+E.D.ρ*(meridianDisk (rad z) (radpos z) (radlt z) w).val.im)=physical u v l := by
      unfold physical meridianDisk
      simp only [diskOf,Complex.smul_re,Complex.smul_im,phase_val]
      unfold t rad u v l
      apply Prod.ext
      · change 20+20*((M.height z/2+10)/20)=30+M.height z/2
        ring
      · apply Prod.ext
        · change 200+E.D.ρ*(65*M.radius z/E.D.ρ*w.val.im)=200+65*M.radius z*w.val.im
          field_simp [hρ.ne'] <;> ring
        · change -1+2*((M.height z/2+10)/20)+E.D.ρ*(65*M.radius z/E.D.ρ*(-w.val.re))=M.height z/2/10+ -(65*M.radius z*w.val.re)
          field_simp [hρ.ne'] <;> ring
    rw [hp,hexact ((u,v),l) ⟨hu,hv,hl⟩]
    congr 1
    apply Prod.ext
    · change M.radius z • w.val+BlueRoundCoordinates.blueDiskPoint 0=(⟨-v/65,BlueUpperChartGerms.q+u/65⟩ : ℂ)
      rw [BlueUpperChartExact.puncture]
      apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,u,v] <;> ring
    · change M.height z=2*l
      unfold l
      ring

theorem corrected_exists : Nonempty (Corrected C) := by
  obtain ⟨N,_⟩ := corrected_profile_exists C
  exact ⟨N⟩

variable (N : Corrected C)

theorem radius_outside (z : Disk) : N.r<N.radius z := by
  by_contra! h
  let u := meridianDisk (N.radius z) (N.radius_pos z) (N.radius_lt z) (1:Circle)
  have hnorm : ‖N.r⁻¹ • u.val‖≤1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr N.pos.le),← div_eq_inv_mul,meridianDisk_norm]
    exact (div_le_one N.pos).mpr h
  let t : Torus := (diskOf (N.r⁻¹ • u.val) hnorm,N.longitude z)
  have he : coreMap N.r N.pos N.lt_one t=(u,N.longitude z) := by
    apply Prod.ext
    · apply Subtype.ext
      change N.r • (N.r⁻¹ • u.val)=u.val
      rw [smul_smul,mul_inv_cancel₀ N.pos.ne',one_smul]
    · rfl
  have hh : N.L.tube upperIndex t=N.L.tube blueIndex (z,1) := by
    rw [N.upper_concentric,he,N.exact_blue]
  exact (by decide : upperIndex≠blueIndex) (N.L.component_of_eq hh)

#print axioms phase_val
#print axioms meridianDisk_norm
#print axioms longitude_exp
#print axioms corrected_profile_exists
#print axioms corrected_exists
#print axioms radius_outside
end KnotGeometry.BlueCorrectedMeridian
