import KnotGeometry.BlueEnlargedUpper

/-! A second explicit ambient coordinate system for the band, designed
to agree with the physical polar normal coordinates at the enlarged
upper tube. The cross-section transitions by an orientation-preserving
affine matrix, not by an unverified interpolation of homeomorphisms.
The central band of this chart differs in its interior from the
original parallel band; avoidance and the full detour attachment must
be proved for this radialized band before using it for the slide. -/
noncomputable section
namespace KnotGeometry.BlueSeamAffine
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open BlueActualDetour BluePreferredSystem BlueEnlargedUpper BlueRoundCoordinates BlueReferenceSystem
open GraphDisks StraightenedRegions CollarStraightening PanelDisks
open BlueParallelBand (rad rad_bounds rad_eq timeValue timeValue_bounds)
open scoped Topology
set_option maxHeartbeats 6000000

def beta (ρ : ℝ) : ℝ := 1/(10*(4-rad ρ/120))
def middle (ρ : ℝ) : ℝ := (2-rad ρ/120)/(4-rad ρ/120)
def time (ρ v : ℝ) : ℝ := middle ρ+beta ρ*(v-1/2)

theorem beta_pos (ρ : ℝ) : 0<beta ρ := by
  have hr := (rad_bounds ρ).2
  unfold beta
  exact one_div_pos.mpr (by linarith)

theorem time_marked (ρ : ℝ) (v : Time) : time ρ v.val=timeValue ρ v := by
  unfold time middle beta timeValue BlueSourceBand.height
  have hn : 4-rad ρ/120≠0 := by linarith [(rad_bounds ρ).2]
  have he (d a x : ℝ) (hd : d≠0) :
      a/d+(1/(10*d))*(x-1/2)=((x-1/2)/10+a)/d := by
    field_simp [hd] <;> ring
  rw [he _ _ _ hn]
  congr 1
  ring

def weight (q : ℝ) : ℝ := max 0 (min 1 (2-q))
def radius (ρ q : ℝ) : ℝ := max (ρ/2) q

theorem weight_bounds (q : ℝ) : 0≤weight q ∧ weight q≤1 := by
  unfold weight
  exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
theorem weight_upper (q : ℝ) (hq : q≤1) : weight q=1 := by
  unfold weight
  rw [min_eq_left (by linarith),max_eq_right zero_le_one]
theorem weight_lower (q : ℝ) (hq : 2≤q) : weight q=0 := by
  unfold weight
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

def aa (ρ q : ℝ) : ℝ := weight q*(20*beta ρ)
def bb (q : ℝ) : ℝ := 1-weight q
def cc (ρ q : ℝ) : ℝ :=
  weight q*((4-q/120)*beta ρ)+(1-weight q)/10
def dd (ρ q : ℝ) : ℝ := weight q*radius ρ q
def det (ρ q : ℝ) : ℝ := aa ρ q*dd ρ q+bb q*cc ρ q

theorem det_pos (ρ : ℝ) (hρ : 0<ρ) (q : ℝ) : 0<det ρ q := by
  obtain ⟨h0,h1⟩ := weight_bounds q
  have hb := beta_pos ρ
  have hr : 0<radius ρ q := (by linarith : 0<ρ/2).trans_le (le_max_left _ _)
  have hc : 0≤weight q*((4-q/120)*beta ρ) := by
    by_cases h : 2≤q
    · rw [weight_lower q h,zero_mul]
    · exact mul_nonneg h0 (mul_nonneg (by linarith) hb.le)
  by_cases h : weight q=1
  · unfold det aa bb cc dd
    rw [h]
    simp
    positivity
  · have hlt : weight q<1 := lt_of_le_of_ne h1 h
    have hc' : 0<cc ρ q := by unfold cc; linarith
    have ha : 0≤aa ρ q := mul_nonneg h0 (by positivity)
    have hd : 0≤dd ρ q := mul_nonneg h0 hr.le
    unfold det
    have hp : 0<bb q*cc ρ q := mul_pos (by unfold bb; linarith) hc'
    linarith [mul_nonneg ha hd]

def xCenter (ρ q : ℝ) : ℝ :=
  weight q*(20+20*middle ρ)+(1-weight q)*30
def hCenter (ρ q : ℝ) : ℝ :=
  weight q*((4-q/120)*middle ρ-2+q/120)
def xValue (ρ q v w : ℝ) : ℝ :=
  xCenter ρ q+aa ρ q*(v-1/2)-bb q*w
def hValue (ρ q v w : ℝ) : ℝ :=
  hCenter ρ q+cc ρ q*(v-1/2)+dd ρ q*w

def vValue (ρ q x h : ℝ) : ℝ :=
  1/2+(dd ρ q*(x-xCenter ρ q)+bb q*(h-hCenter ρ q))/det ρ q
def wValue (ρ q x h : ℝ) : ℝ :=
  (aa ρ q*(h-hCenter ρ q)-cc ρ q*(x-xCenter ρ q))/det ρ q

theorem recover_v (ρ : ℝ) (hρ : 0<ρ) (q v w : ℝ) :
    vValue ρ q (xValue ρ q v w) (hValue ρ q v w)=v := by
  unfold vValue xValue hValue
  field_simp [(det_pos ρ hρ q).ne']
  unfold det
  ring
theorem recover_w (ρ : ℝ) (hρ : 0<ρ) (q v w : ℝ) :
    wValue ρ q (xValue ρ q v w) (hValue ρ q v w)=w := by
  unfold wValue xValue hValue
  field_simp [(det_pos ρ hρ q).ne']
  unfold det
  ring
theorem recover_x (ρ : ℝ) (hρ : 0<ρ) (q x h : ℝ) :
    xValue ρ q (vValue ρ q x h) (wValue ρ q x h)=x := by
  unfold vValue wValue xValue
  field_simp [(det_pos ρ hρ q).ne']
  unfold det
  ring
theorem recover_h (ρ : ℝ) (hρ : 0<ρ) (q x h : ℝ) :
    hValue ρ q (vValue ρ q x h) (wValue ρ q x h)=h := by
  unfold vValue wValue hValue
  field_simp [(det_pos ρ hρ q).ne']
  unfold det
  ring

def forward (ρ : ℝ) (p : R3) : R3 :=
  (xValue ρ p.1 p.2.1 p.2.2,200-p.1,hValue ρ p.1 p.2.1 p.2.2)
def backward (ρ : ℝ) (p : R3) : R3 :=
  (200-p.2.1,vValue ρ (200-p.2.1) p.1 p.2.2,wValue ρ (200-p.2.1) p.1 p.2.2)

theorem backward_forward (ρ : ℝ) (hρ : 0<ρ) (p : R3) :
    backward ρ (forward ρ p)=p := by
  unfold backward forward
  simp only [Prod.fst,Prod.snd]
  rw [show 200-(200-p.1)=p.1 by ring,recover_v ρ hρ,recover_w ρ hρ]

theorem forward_backward (ρ : ℝ) (hρ : 0<ρ) (p : R3) :
    forward ρ (backward ρ p)=p := by
  unfold backward forward
  simp only [Prod.fst,Prod.snd]
  rw [recover_x ρ hρ,recover_h ρ hρ,show 200-(200-p.2.1)=p.2.1 by ring]

theorem forward_continuous (ρ : ℝ) : Continuous (forward ρ) := by
  unfold forward xValue hValue xCenter hCenter aa bb cc dd weight radius
  fun_prop

theorem det_continuous (ρ : ℝ) : Continuous (det ρ) := by
  unfold det aa bb cc dd weight radius
  fun_prop

theorem backward_continuous (ρ : ℝ) (hρ : 0<ρ) : Continuous (backward ρ) := by
  have hq : Continuous (fun p : R3 => 200-p.2.1) := continuous_const.sub continuous_snd.fst
  have hd : Continuous (fun p : R3 => det ρ (200-p.2.1)) := (det_continuous ρ).comp hq
  have hne (p : R3) : det ρ (200-p.2.1)≠0 := (det_pos ρ hρ _).ne'
  have hv : Continuous (fun p : R3 =>
    dd ρ (200-p.2.1)*(p.1-xCenter ρ (200-p.2.1))+
    bb (200-p.2.1)*(p.2.2-hCenter ρ (200-p.2.1))) := by
    unfold dd bb xCenter hCenter weight radius
    fun_prop
  have hw : Continuous (fun p : R3 =>
    aa ρ (200-p.2.1)*(p.2.2-hCenter ρ (200-p.2.1))-
    cc ρ (200-p.2.1)*(p.1-xCenter ρ (200-p.2.1))) := by
    unfold aa cc xCenter hCenter weight
    fun_prop
  unfold backward vValue wValue
  exact hq.prodMk ((continuous_const.add (hv.div hd hne)).prodMk (hw.div hd hne))

def affineChart (ρ : ℝ) (hρ : 0<ρ) : R3 ≃ₜ R3 where
  toFun := forward ρ
  invFun := backward ρ
  left_inv := backward_forward ρ hρ
  right_inv := forward_backward ρ hρ
  continuous_toFun := forward_continuous ρ
  continuous_invFun := backward_continuous ρ hρ

theorem forward_upper (ρ q v w : ℝ) (h0 : ρ/2≤q) (h1 : q≤1) :
    forward ρ (q,v,w)=
      (20+20*time ρ v,200-q,(4-q/120)*time ρ v-2+q/120+q*w) := by
  unfold forward xValue hValue xCenter hCenter aa bb cc dd time radius
  simp only [Prod.fst,Prod.snd,weight_upper q h1,max_eq_right h0]
  apply Prod.ext
  · ring
  · apply Prod.ext
    · rfl
    · ring

theorem forward_lower (ρ q v w : ℝ) (hq : 2≤q) :
    forward ρ (q,v,w)=(30-w,200-q,(v-1/2)/10) := by
  unfold forward xValue hValue xCenter hCenter aa bb cc dd
  simp only [Prod.fst,Prod.snd,weight_lower q hq]
  apply Prod.ext
  · ring
  · apply Prod.ext
    · rfl
    · ring

def physical (ρ : ℝ) (hρ : 0<ρ) : R3 ≃ₜ R3 :=
  ((affineChart ρ hρ).trans ax).trans chartA.symm

/-- On the full normal-coordinate sector the physical chart has the
exact affine miter-tube coordinates, not just agreement on its center
line. Here q is the inward planar offset and w is the normal slope. -/
theorem physical_upper (ρ : ℝ) (hρ : 0<ρ) (q v w : ℝ)
    (h0 : ρ/2≤q) (h1 : q≤1) (ht : 0≤time ρ v ∧ time ρ v≤1) :
    physical ρ hρ (q,v,w)=
      (20+20*time ρ v,200-q,-1+2*time ρ v+q*w) := by
  let p : R3 := (20+20*time ρ v,200-q,-1+2*time ρ v+q*w)
  have hq0 : 0≤q := by linarith
  have hf : flatten gridA p=forward ρ (q,v,w) := by
    rw [forward_upper ρ q v w h0 h1]
    change (p.1,p.2.1,gridA.diffR p)=_
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · change -1+2*time ρ v+q*w-heightR gridA.terms (20+20*time ρ v,200-q)=_
        rw [BlueParallelBand.graph_value _ _ ht ⟨hq0,h1⟩]
        ring
  have ha : ay (ax (flatten gridA p))=ax (flatten gridA p) := by
    let s := ax (flatten gridA p)
    change ay (s.1,s.2.1,s.2.2)=(s.1,s.2.1,s.2.2)
    have hy : s.2.1=200-q := rfl
    unfold ay
    apply yStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num)
    exact Or.inr (Or.inl (by rw [hy]; linarith))
  change chartA.symm (ax (forward ρ (q,v,w)))=p
  apply chartA.injective
  rw [chartA.apply_symm_apply]
  change ax (forward ρ (q,v,w))=ay (ax (flatten gridA p))
  rw [ha,hf]

/-- At the lower marked line, the chart is literally the existing
source-band chart on its attaching interval. -/
theorem physical_lower (ρ : ℝ) (hρ : 0<ρ) (v : Time) :
    physical ρ hρ (200-2200/23,v.val,0)=BlueParallelBand.band ρ (oneTime,v) := by
  rw [BlueParallelBand.lower_side]
  change chartA.symm (ax (forward ρ (200-2200/23,v.val,0)))=
    chartA.symm (BlueSourceBand.flatBand 0 (oneTime,v))
  rw [forward_lower _ _ _ _ (by norm_num)]
  apply congrArg chartA.symm
  have hf : ((30-0,200-(200-2200/23),(v.val-1/2)/10) : R3)=
    (30,2200/23,BlueSourceBand.height v) := by
    norm_num [BlueSourceBand.height]
  rw [hf]
  have ha : ax (30,2200/23,BlueSourceBand.height v)=(30,2200/23,BlueSourceBand.height v) := by
    unfold ax
    apply xStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num)
    exact Or.inr (Or.inr (Or.inl (by norm_num)))
  rw [ha]
  simp [BlueSourceBand.flatBand,oneTime] <;> ring

variable (A : Enlarged)

/-- Exact equality with the actual enlarged preferred upper tube in
the entire angular sector meeting the source band. -/
theorem actual_sector (q w : ℝ) (v : Time) (z : Disk)
    (h0 : A.D.ρ/2≤q) (h1 : q≤1)
    (hre : q= -(2*A.D.ρ*z.val.re)) (him : q*w=2*A.D.ρ*z.val.im) :
    blueSphere (physical A.D.ρ A.D.positive (q,v.val,w))=
      (bigUpper A).tube () (z,longitude A.D v) := by
  have ht := timeValue_bounds A.D.ρ v
  have he := time_marked A.D.ρ v
  have htime : 0≤time A.D.ρ v.val ∧ time A.D.ρ v.val≤1 := by
    rw [he]
    exact ⟨ht.1.le,ht.2.le⟩
  rw [physical_upper _ _ _ _ _ h0 h1 htime,he]
  have hbig : (bigUpper A).tube () (z,longitude A.D v)=
    blueSphere (MiterTube.tube BlueParallelBand.frames (2*A.D.ρ) (z,longitude A.D v)) := by
    change (normalized (system A.D.R A.big A.cap_big) A.D.n).tube (.inr 0) _=_
    unfold longitude
    rw [BlueParallelBand.longitude_value,normalized_fixed _ _ _ _
      (BlueParallelBand.longitudeArc_bounds _).1 (Or.inl (BlueParallelBand.longitudeArc_bounds _).2)]
    change blueSphere (A.big.tube 0 _)=_
    rw [A.reference_big]
    rfl
  rw [hbig]
  unfold longitude BlueParallelBand.longitude MiterTube.tube
  rw [Homeomorph.symm_apply_apply,BlueParallelBand.section_coords]
  apply congrArg blueSphere
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change 200-q=200+2*A.D.ρ*z.val.re
      linarith
    · change -1+2*timeValue A.D.ρ v+q*w=
        -1+2*timeValue A.D.ρ v+2*A.D.ρ*z.val.im
      rw [him]

#print axioms time_marked
#print axioms det_pos
#print axioms recover_v
#print axioms recover_w
#print axioms recover_x
#print axioms recover_h
#print axioms affineChart
#print axioms forward_upper
#print axioms forward_lower
#print axioms physical_upper
#print axioms physical_lower
#print axioms actual_sector
end KnotGeometry.BlueSeamAffine
