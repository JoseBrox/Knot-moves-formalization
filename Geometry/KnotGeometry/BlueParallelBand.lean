import KnotGeometry.BlueReferenceSystem
import KnotGeometry.BlueSourceBand
import KnotGeometry.RelativePreferredFraming

/-! Move the upper side of the actual A band to an actual normal
section of the reference tube. The normal coordinate is the negative
real unit, pointing from the upper passage towards the lower passage.
The longitude is adjusted within edge 44 to keep graph height fixed.
The same section survives the supported preferred-framing correction. -/
noncomputable section
namespace KnotGeometry.BlueParallelBand
open Set PolygonCycle PolygonRealization GraphDisks PanelDisks Figure2Realizations
open MarkedDiskCollars SourcePassages CollarStraightening StraightenedRegions
open FramedTubes FramingCoordinates
open scoped Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

abbrev P := BlueReferenceSystem.P 0
def edge : Edge P.n := ⟨44,by decide +kernel⟩
def frames : MiterTube.Frames P := BlueReferenceSystem.frames 0
def normal : Disk := asDisk (-1 : Circle)

theorem edge_values :
    (RectilinearFrames.raw P edge).dx=1 ∧ (RectilinearFrames.raw P edge).dy=0 ∧
    (RectilinearFrames.raw P edge).L=20 ∧ (RectilinearFrames.raw P edge).a=0 ∧
    (RectilinearFrames.raw P edge).b=0 := by decide +kernel

theorem vertex_start : P.at edge=⟨20,200,-1,-50,true⟩ := rfl
theorem vertex_finish : P.at (next edge)=⟨40,200,1,51,true⟩ := rfl

theorem section_coords (ρ : ℝ) (z : Disk) (t : Time) :
    MiterTube.spatial frames ρ z (sample edge t)=
      (20+20*t.val,200+ρ*z.val.re,-1+2*t.val+ρ*z.val.im) := by
  rw [MiterTube.spatial_sample]
  obtain ⟨hdx,hdy,hL,ha,hb⟩ := edge_values
  unfold MiterEdge.Data.forward MiterEdge.Data.xi MiterTube.samplePoint
  change (((P.at edge).x:ℝ)+((RectilinearFrames.raw P edge).dx:ℝ)*
    (((RectilinearFrames.raw P edge).L:ℝ)*t.val+ρ*z.val.re*
      (((RectilinearFrames.raw P edge).a:ℝ)+
       ((RectilinearFrames.raw P edge).b-(RectilinearFrames.raw P edge).a:ℝ)*t.val))
       -((RectilinearFrames.raw P edge).dy:ℝ)*(ρ*z.val.re),
    ((P.at edge).y:ℝ)+((RectilinearFrames.raw P edge).dy:ℝ)*
    (((RectilinearFrames.raw P edge).L:ℝ)*t.val+ρ*z.val.re*
      (((RectilinearFrames.raw P edge).a:ℝ)+
       ((RectilinearFrames.raw P edge).b-(RectilinearFrames.raw P edge).a:ℝ)*t.val))
       +((RectilinearFrames.raw P edge).dx:ℝ)*(ρ*z.val.re),
    ((P.at edge).z:ℝ)+(((P.at (next edge)).z:ℝ)-(P.at edge).z)*t.val+ρ*z.val.im)=_
  rw [vertex_start,vertex_finish,hdx,hdy,hL,ha,hb]
  norm_num <;> ring

def rad (ρ : ℝ) : ℝ := max 0 (min 1 ρ)
theorem rad_bounds (ρ : ℝ) : 0≤rad ρ ∧ rad ρ≤1 := by
  unfold rad
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
theorem rad_eq (ρ : ℝ) (h : 0≤ρ ∧ ρ≤1) : rad ρ=ρ := by
  unfold rad
  rw [min_eq_right h.2,max_eq_right h.1]

def timeValue (ρ : ℝ) (v : Time) : ℝ :=
  (BlueSourceBand.height v+2-rad ρ/120)/(4-rad ρ/120)

theorem timeValue_bounds (ρ : ℝ) (v : Time) :
    0<timeValue ρ v ∧ timeValue ρ v<1 := by
  have h := BlueSourceBand.height_bounds v
  obtain ⟨hr,hr'⟩ := rad_bounds ρ
  have hd : 0<4-rad ρ/120 := by linarith
  unfold timeValue
  exact ⟨div_pos (by linarith [h.1]) hd,
    (div_lt_one hd).mpr (by linarith [h.2])⟩

def topTime (ρ : ℝ) (v : Time) : Time :=
  ⟨timeValue ρ v,(timeValue_bounds ρ v).1.le,(timeValue_bounds ρ v).2.le⟩

theorem timeValue_continuous : Continuous (fun p : ℝ × Time => timeValue p.1 p.2) := by
  have hr : Continuous rad := by unfold rad; fun_prop
  have hv : Continuous BlueSourceBand.height := by unfold BlueSourceBand.height; fun_prop
  unfold timeValue
  exact ((hv.comp continuous_snd).add continuous_const |>.sub
    ((hr.comp continuous_fst).div_const 120)).div
    (continuous_const.sub ((hr.comp continuous_fst).div_const 120)) (fun p => by
      have h := (rad_bounds p.1).2
      linarith)

theorem time_zero (v : Time) : topTime 0 v=BlueSourceBand.upperTime v := by
  apply Subtype.ext
  change timeValue 0 v=paramA0 (BlueSourceBand.height v)
  unfold timeValue paramA0
  rw [rad_eq 0 (by norm_num)]
  ring

def physicalTop (ρ : ℝ) (v : Time) : R3 :=
  (20+20*timeValue ρ v,200-rad ρ,-1+2*timeValue ρ v)

theorem physicalTop_continuous : Continuous (fun p : ℝ × Time => physicalTop p.1 p.2) := by
  have hr : Continuous rad := by unfold rad; fun_prop
  unfold physicalTop
  exact (continuous_const.add (continuous_const.mul timeValue_continuous)).prodMk
    ((continuous_const.sub (hr.comp continuous_fst)).prodMk
      (continuous_const.add (continuous_const.mul timeValue_continuous)))

/-- Exact evaluation of the actual bilinear graph in the upper cell. -/
theorem graph_value (t ρ : ℝ) (ht : 0≤t ∧ t≤1) (hr : 0≤ρ ∧ ρ≤1) :
    heightR gridA.terms (20+20*t,200-ρ)=1-2*t-ρ/120+ρ*t/120 := by
  have hx : Ramp.evalR (.interval 20 40) (20+20*t)=t := by
    change max 0 (min 1 ((20+20*t-20)/(40-20)))=t
    rw [show (20+20*t-20)/(40-20)=t by ring,min_eq_right ht.2,max_eq_right ht.1]
  have h₀ : Ramp.evalR (.interval 80 90) (200-ρ)=1 := by
    change max 0 (min 1 ((200-ρ-80)/(90-80)))=1
    rw [min_eq_left (by linarith [hr.2]),max_eq_right (by norm_num)]
  have h₁ : Ramp.evalR (.interval 90 100) (200-ρ)=1 := by
    change max 0 (min 1 ((200-ρ-90)/(100-90)))=1
    rw [min_eq_left (by linarith [hr.2]),max_eq_right (by norm_num)]
  have h₂ : Ramp.evalR (.interval 100 200) (200-ρ)=1-ρ/100 := by
    change max 0 (min 1 ((200-ρ-100)/(200-100)))=_
    rw [show (200-ρ-100)/(200-100)=1-ρ/100 by ring,
      min_eq_right (by linarith [hr.1]),max_eq_right (by linarith [hr.2])]
  have h₃ : Ramp.evalR (.interval 200 210) (200-ρ)=0 := by
    change max 0 (min 1 ((200-ρ-200)/(210-200)))=0
    rw [max_eq_left (le_trans (min_le_right _ _) (by linarith [hr.1]))]
  simp only [heightR,gridA,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Term.evalR,
    Prod.fst,Prod.snd,hx,h₀,h₁,h₂,h₃]
  norm_num [Ramp.evalR] <;> ring

theorem top_height (ρ : ℝ) (v : Time) :
    gridA.diffR (physicalTop ρ v)=BlueSourceBand.height v := by
  change -1+2*timeValue ρ v-
    heightR gridA.terms (20+20*timeValue ρ v,200-rad ρ)=_
  rw [graph_value _ _ ⟨(timeValue_bounds ρ v).1.le,(timeValue_bounds ρ v).2.le⟩ (rad_bounds ρ)]
  have hd : 4-rad ρ/120≠0 := by have h := (rad_bounds ρ).2; linarith
  have ht : timeValue ρ v*(4-rad ρ/120)=BlueSourceBand.height v+2-rad ρ/120 := by
    unfold timeValue
    exact div_mul_cancel₀ _ hd
  linear_combination ht

theorem top_inside (ρ : ℝ) (v : Time) : gridA.insideR (physicalTop ρ v) := by
  obtain ⟨a,b⟩ := timeValue_bounds ρ v
  obtain ⟨c,d⟩ := rad_bounds ρ
  change (20:ℝ)≤20+20*timeValue ρ v ∧ 20+20*timeValue ρ v≤40 ∧
    80≤200-rad ρ ∧ 200-rad ρ≤210
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- Above the lower straightening support, the chart leaves the y
coordinate exactly unchanged, including on the entire upper tube. -/
theorem chart_y (p : R3) (hp : 100≤p.2.1) : (chartA p).2.1=p.2.1 := by
  change (ay (ax (flatten gridA p))).2.1=_
  have h : (ax (flatten gridA p)).2.1=p.2.1 := rfl
  have he : ay (ax (flatten gridA p))=ax (flatten gridA p) := by
    let q := ax (flatten gridA p)
    change ay (q.1,q.2.1,q.2.2)=(q.1,q.2.1,q.2.2)
    unfold ay
    apply yStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num)
    exact Or.inr (Or.inl (h.symm ▸ hp))
  rw [he,h]

def top (ρ : ℝ) (v : Time) : R3 := chartA (physicalTop ρ v)

theorem top_y (ρ : ℝ) (v : Time) : (top ρ v).2.1=200-rad ρ := by
  apply chart_y
  change 100≤200-rad ρ
  linarith [(rad_bounds ρ).2]

theorem top_z (ρ : ℝ) (v : Time) : (top ρ v).2.2=BlueSourceBand.height v := by
  change (straightA (flatten gridA (physicalTop ρ v))).2.2=_
  rw [A_height]
  exact top_height ρ v

theorem top_x (ρ : ℝ) (v : Time) : 20≤(top ρ v).1 ∧ (top ρ v).1≤40 := by
  have h : gridA.insideR (top ρ v) := by
    change gridA.insideR (straightA (flatten gridA (physicalTop ρ v)))
    rw [A_inside]
    exact top_inside ρ v
  exact ⟨h.1,h.2.1⟩

def flatBand (ρ : ℝ) (p : BlueSourceBand.BandParameter) : R3 :=
  (mix (top ρ p.2).1 30 p.1.val,
    mix (200-rad ρ) (2200/23) p.1.val,BlueSourceBand.height p.2)

def band (ρ : ℝ) (p : BlueSourceBand.BandParameter) : R3 :=
  chartA.symm (flatBand ρ p)

theorem band_continuous_joint : Continuous (fun x : ℝ × BlueSourceBand.BandParameter =>
    band x.1 x.2) := by
  let B := ℝ × BlueSourceBand.BandParameter
  have ht : Continuous (fun x : ℝ × Time => top x.1 x.2) :=
    chartA.continuous.comp physicalTop_continuous
  have hq : Continuous (fun x : B => (x.1,x.2.2)) :=
    continuous_fst.prodMk continuous_snd.snd
  have hx : Continuous (fun x : B => (top x.1 x.2.2).1) :=
    (ht.comp hq).fst
  have hu : Continuous (fun x : B => x.2.1.val) :=
    continuous_subtype_val.comp continuous_snd.fst
  have hr : Continuous (fun x : B => rad x.1) :=
    (show Continuous rad by unfold rad; fun_prop).comp continuous_fst
  have hv : Continuous (fun x : B => BlueSourceBand.height x.2.2) :=
    (show Continuous BlueSourceBand.height by unfold BlueSourceBand.height; fun_prop).comp continuous_snd.snd
  apply chartA.symm.continuous.comp
  change Continuous (fun x : B => flatBand x.1 x.2)
  unfold flatBand mix
  exact (((continuous_const.sub hu).mul hx).add (hu.mul continuous_const)).prodMk
    ((((continuous_const.sub hu).mul (continuous_const.sub hr)).add
      (hu.mul continuous_const)).prodMk hv)

theorem band_injective (ρ : ℝ) : Function.Injective (band ρ) := by
  intro p q h
  have he := chartA.symm.injective h
  have hy := congrArg (fun x : R3 => x.2.1) he
  have hz := congrArg (fun x : R3 => x.2.2) he
  change mix (200-rad ρ) (2200/23) p.1.val=
    mix (200-rad ρ) (2200/23) q.1.val at hy
  have hc : (2200/23:ℝ)-(200-rad ρ)≠0 := by linarith [(rad_bounds ρ).2]
  have hu : p.1.val=q.1.val := by
    unfold mix at hy
    have hh : ((2200/23:ℝ)-(200-rad ρ))*(p.1.val-q.1.val)=0 := by
      linear_combination hy
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hc)
  have hv : p.2.val=q.2.val := by
    change BlueSourceBand.height p.2=BlueSourceBand.height q.2 at hz
    unfold BlueSourceBand.height at hz
    linarith
  exact Prod.ext (Subtype.ext hu) (Subtype.ext hv)

theorem upper_side (ρ : ℝ) (v : Time) : band ρ (zeroTime,v)=physicalTop ρ v := by
  apply chartA.injective
  change chartA (chartA.symm (flatBand ρ (zeroTime,v)))=_
  rw [Homeomorph.apply_symm_apply]
  apply Prod.ext
  · simp [flatBand,mix,zeroTime,top]
  · apply Prod.ext
    · simpa [flatBand,mix,zeroTime] using (top_y ρ v).symm
    · exact (top_z ρ v).symm

theorem lower_side (ρ : ℝ) (v : Time) :
    band ρ (oneTime,v)=BlueSourceBand.band 0 (oneTime,v) := by
  unfold band BlueSourceBand.band
  congr 1
  simp [flatBand,mix,oneTime,BlueSourceBand.flatBand] <;> ring

theorem upper_tube (ρ : ℝ) (hρ : 0≤ρ ∧ ρ≤1) (v : Time) :
    band ρ (zeroTime,v)=MiterTube.tube frames ρ
      (normal,domainHomeo P.n (sample edge (topTime ρ v))) := by
  rw [upper_side]
  unfold MiterTube.tube
  rw [Homeomorph.symm_apply_apply,section_coords]
  rw [show (normal.val : ℂ)=-1 by rfl]
  simp [physicalTop,topTime,rad_eq ρ hρ] <;> ring

theorem band_zero (p : BlueSourceBand.BandParameter) :
    band 0 p=BlueSourceBand.band 0 p := by
  have he : top 0 p.2=(30,200,BlueSourceBand.height p.2) := by
    have hu := upper_tube 0 (by norm_num) p.2
    rw [upper_side] at hu
    unfold MiterTube.tube at hu
    rw [Homeomorph.symm_apply_apply,MiterTube.spatial_zero,time_zero] at hu
    have hb := BlueSourceBand.band_upper p.2
    change BlueSourceBand.band 0 (zeroTime,p.2)=
      polygonMap P (sample edge (BlueSourceBand.upperTime p.2)) at hb
    rw [← hb] at hu
    rw [top,hu]
    change chartA (chartA.symm (BlueSourceBand.flatBand 0 (zeroTime,p.2)))=_
    rw [Homeomorph.apply_symm_apply]
    simp [BlueSourceBand.flatBand,zeroTime]
  unfold band BlueSourceBand.band
  congr 1
  simp [flatBand,he,rad_eq 0 (by norm_num),mix,BlueSourceBand.flatBand]
  <;> ring <;> tauto

theorem flatBand_box (ρ : ℝ) (p : BlueSourceBand.BandParameter) :
    flatBand ρ p∈box gridA := by
  have hu := p.1.property
  obtain ⟨a,b⟩ := top_x ρ p.2
  obtain ⟨c,d⟩ := rad_bounds ρ
  have hy₀ : 80≤200-rad ρ := by linarith
  have hy₁ : 200-rad ρ≤210 := by linarith
  have hz := BlueSourceBand.height_bounds p.2
  refine ⟨?_,?_⟩
  · change (20:ℝ)≤mix (top ρ p.2).1 30 p.1.val ∧
      mix (top ρ p.2).1 30 p.1.val≤40 ∧
      80≤mix (200-rad ρ) (2200/23) p.1.val ∧
      mix (200-rad ρ) (2200/23) p.1.val≤210
    exact ⟨mix_ge a (by norm_num) hu.1 hu.2,mix_le b (by norm_num) hu.1 hu.2,
      mix_ge hy₀ (by norm_num) hu.1 hu.2,mix_le hy₁ (by norm_num) hu.1 hu.2⟩
  · simpa [flatBand,width] using And.intro hz.1.le hz.2.le

theorem actual_intersection (ρ : ℝ) (hρ : 0<ρ ∧ ρ≤1)
    (p : BlueSourceBand.BandParameter) :
    band ρ p∈other panelA 2 ↔ p.1.val=1 := by
  have him : band ρ p∈other panelA 2 ↔ flatBand ρ p∈transportedA := by
    constructor
    · intro h
      exact ⟨band ρ p,h,chartA.apply_symm_apply _⟩
    · rintro ⟨q,hq,he⟩
      have hq' : q=band ρ p := chartA.injective (he.trans (chartA.apply_symm_apply _).symm)
      rw [← hq']
      exact hq
  rw [him]
  have he : flatBand ρ p∈transportedA ↔ flatBand ρ p∈markedA := by
    rw [← A_exact_region]
    exact ⟨fun h => ⟨h,flatBand_box ρ p⟩,fun h => h.1⟩
  rw [he]
  have hu := p.1.property
  have hr := rad_eq ρ ⟨hρ.1.le,hρ.2⟩
  constructor
  · intro hm
    rcases hm with ⟨s,_,_,h⟩|⟨s,_,_,h⟩
    · have hy := congrArg (fun x : R3 => x.2.1) h
      change mix (200-rad ρ) (2200/23) p.1.val=200 at hy
      have hlt : mix (200-rad ρ) (2200/23) p.1.val≤200-ρ := by
        rw [hr]
        exact mix_le le_rfl (by linarith [hρ.2]) hu.1 hu.2
      linarith [hρ.1]
    · have hy := congrArg (fun x : R3 => x.2.1) h
      change mix (200-rad ρ) (2200/23) p.1.val=2200/23 at hy
      rw [hr] at hy
      unfold mix at hy
      by_contra hn
      have hh : 0<1-p.1.val := sub_pos.mpr (lt_of_le_of_ne hu.2 hn)
      nlinarith [mul_pos hh (show 0<200-ρ-2200/23 by linarith [hρ.2])]
  · intro h
    have hz := BlueSourceBand.height_bounds p.2
    right
    refine ⟨BlueSourceBand.height p.2,hz.1.le,hz.2.le,?_⟩
    simp [flatBand,mix,h] <;> ring

/-- On the marked upper edge the global correction can be supported
away from the entire edge, not merely from the two band endpoints. -/
def longitude (t : Time) : Circle := domainHomeo P.n (sample edge t)
def longitudeArc (t : Time) : ℝ := 4*(1-timeCoord edge t/period P.n)

theorem longitudeArc_bounds (t : Time) :
    longitudeArc t∈Ico (0:ℝ) 4 ∧ longitudeArc t≤1 := by
  have hn : P.n+1=46 := by decide +kernel
  have hp : period P.n=46 := by unfold period; exact_mod_cast hn
  unfold longitudeArc timeCoord
  rw [hp]
  change (0≤4*(1-(44+t.val)/46) ∧ 4*(1-(44+t.val)/46)<4) ∧
    4*(1-(44+t.val)/46)≤1
  exact ⟨⟨by linarith [t.property.2],by linarith [t.property.1]⟩,by linarith [t.property.1]⟩

theorem longitude_value (t : Time) :
    longitude t=SolidTorusExtension.meridianParam (longitudeArc t:AddCircle (4:ℝ)) := by
  change AddCircle.homeomorphCircle (period_pos P.n).ne'
    (↑(timeCoord edge t):AddCircle (period P.n))=_
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,
    LocalizedSurgeryTwist.meridianParam_unit]
  change Circle.exp (2*Real.pi/period P.n*timeCoord edge t)=
    (Circle.exp (Real.pi/2*longitudeArc t))⁻¹
  rw [← Circle.exp_neg]
  have he : -(Real.pi/2*longitudeArc t)=
    2*Real.pi/period P.n*timeCoord edge t-2*Real.pi := by
    unfold longitudeArc
    ring
  rw [he,sub_eq_add_neg,Circle.exp_add,Circle.exp_neg,Circle.exp_two_pi,inv_one,mul_one]

theorem corrected_upper (L : FramedTubes R3 Unit)
    (ρ : ℝ) (hρ : 0≤ρ ∧ ρ≤1) (hL : ∀ t,L.tube () t=MiterTube.tube frames ρ t)
    (k : ℤ) (v : Time) :
    band ρ (zeroTime,v)=
      (RelativePreferredFraming.localizedTube (-k) 1 2 (by norm_num) (by norm_num)
        (by norm_num) L).tube () (normal,longitude (topTime ρ v)) := by
  rw [longitude_value]
  rw [RelativePreferredFraming.localized_fibre_fixed _ _ _ _ _ _ _
    _ (longitudeArc_bounds _).1 (Or.inl (longitudeArc_bounds _).2)]
  rw [← longitude_value,hL]
  exact upper_tube ρ hρ v

#print axioms section_coords
#print axioms graph_value
#print axioms top_height
#print axioms top_y
#print axioms band_continuous_joint
#print axioms band_injective
#print axioms upper_side
#print axioms lower_side
#print axioms upper_tube
#print axioms band_zero
#print axioms actual_intersection
#print axioms longitudeArc_bounds
#print axioms longitude_value
#print axioms corrected_upper
end KnotGeometry.BlueParallelBand
