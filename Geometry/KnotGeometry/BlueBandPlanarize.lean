import KnotGeometry.BlueBandStrip

/-! A supported ambient homeomorphism making the whole central band
planar in the straightened graph-disk chart. The complete original
retained A strands are fixed pointwise. -/
noncomputable section
namespace KnotGeometry.BlueBandPlanarize
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open BlueSeamAffine BlueRadialBand BlueBandStrip
open GraphDisks CollarStraightening StraightenedRegions PanelDisks Figure2Realizations
open SlabMoves
open scoped Topology
set_option maxHeartbeats 1500000

def qClip (y : ℝ) : ℝ := max 0 (min finishQ (200-y))
theorem qClip_bounds (y : ℝ) : 0≤qClip y ∧ qClip y≤finishQ := by
  exact ⟨le_max_left _ _,max_le (by linarith [finish_pos]) (min_le_left _ _)⟩
theorem qClip_at (q : ℝ) (hq : 0≤q) (hq' : q≤finishQ) : qClip (200-q)=q := by
  unfold qClip
  rw [show 200-(200-q)=q by ring,min_eq_right hq',max_eq_right hq]

def vRaw (ρ q z : ℝ) : ℝ := (z-hCenter ρ q)/cc ρ q+1/2

def vClip (ρ q z : ℝ) : Time := ⟨max 0 (min 1 (vRaw ρ q z)),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem vClip_at (ρ q : ℝ) (v : Time) : vClip ρ q (hValue ρ q v.val 0)=v := by
  have hv : vRaw ρ q (hValue ρ q v.val 0)=v.val := by
    unfold vRaw hValue
    field_simp [(slope_pos ρ q).ne'] <;> ring
  apply Subtype.ext
  change max 0 (min 1 (vRaw ρ q (hValue ρ q v.val 0)))=v.val
  rw [hv,min_eq_right v.property.2,max_eq_right v.property.1]

def aRaw (ρ : ℝ) (p : Plane) : ℝ :=
  ((strip ρ (qClip p.1) (vClip ρ (qClip p.1) p.2).val).1-20)/20

theorem aRaw_bounds (ρ : ℝ) (p : Plane) : 0<aRaw ρ p ∧ aRaw ρ p<1 := by
  have h := strip_inner ρ (qClip p.1) (vClip ρ (qClip p.1) p.2) (qClip_bounds p.1).1 (qClip_bounds p.1).2
  unfold aRaw
  constructor <;> linarith [h.1,h.2]

theorem aRaw_continuous (ρ : ℝ) : Continuous (aRaw ρ) := by
  have hq : Continuous (fun p : Plane => qClip p.1) := by unfold qClip; fun_prop
  have hc : Continuous (cc ρ) := by unfold cc weight; fun_prop
  have hh : Continuous (hCenter ρ) := by unfold hCenter weight; fun_prop
  have hv : Continuous (fun p : Plane => (vClip ρ (qClip p.1) p.2).val) := by
    change Continuous (fun p : Plane => max 0 (min 1 ((p.2-hCenter ρ (qClip p.1))/cc ρ (qClip p.1)+1/2)))
    exact continuous_const.max (continuous_const.min (((continuous_snd.sub (hh.comp hq)).div (hc.comp hq) (fun p => (slope_pos ρ (qClip p.1)).ne')).add continuous_const))
  exact (((continuous_fst.comp ((strip_continuous ρ).comp (hq.prodMk hv))).sub continuous_const).div_const 20)

def cutoff (z : ℝ) : ℝ := max 0 (min 1 (5-50*|z|))
theorem cutoff_bounds (z : ℝ) : 0≤cutoff z ∧ cutoff z≤1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
theorem cutoff_inner (z : ℝ) (h : |z|≤2/25) : cutoff z=1 := by
  unfold cutoff
  rw [min_eq_left (by linarith),max_eq_right zero_le_one]
theorem cutoff_outer (z : ℝ) (h : 1/10≤|z|) : cutoff z=0 := by
  unfold cutoff
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

def centerX (ρ : ℝ) (p : Plane) : ℝ := mix (1/2) (aRaw ρ p) (cutoff p.2)

theorem centerX_continuous (ρ : ℝ) : Continuous (centerX ρ) := by
  have hw : Continuous (fun p : Plane => cutoff p.2) := by unfold cutoff; fun_prop
  have ha := aRaw_continuous ρ
  unfold centerX mix
  fun_prop

theorem centerX_bounds (ρ : ℝ) (p : Plane) : 0<centerX ρ p ∧ centerX ρ p<1 := by
  obtain ⟨h,h'⟩ := aRaw_bounds ρ p
  obtain ⟨hw,hw'⟩ := cutoff_bounds p.2
  have hmin : 0<min (1/2:ℝ) (aRaw ρ p) := lt_min (by norm_num) h
  have hmax : max (1/2:ℝ) (aRaw ρ p)<1 := max_lt (by norm_num) h'
  exact ⟨hmin.trans_le (mix_ge (min_le_left _ _) (min_le_right _ _) hw hw'),
    (mix_le (le_max_left _ _) (le_max_right _ _) hw hw').trans_lt hmax⟩

theorem centerX_off (ρ : ℝ) (p : Plane)
    (h : p.1≤2200/23 ∨ 200≤p.1 ∨ 1/10≤|p.2|) : centerX ρ p=1/2 := by
  rcases h with hy|hy|hz
  · have hq : qClip p.1=finishQ := by
      unfold qClip
      rw [min_eq_left (by unfold finishQ; linarith),max_eq_right (by linarith [finish_pos])]
    have ha : aRaw ρ p=1/2 := by unfold aRaw; rw [hq,strip_finish]; norm_num
    unfold centerX mix; rw [ha]; ring
  · have hq : qClip p.1=0 := by
      unfold qClip
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    have ha : aRaw ρ p=1/2 := by unfold aRaw; rw [hq,strip_start]; norm_num
    unfold centerX mix; rw [ha]; ring
  · unfold centerX
    rw [cutoff_outer _ hz]
    simp [mix]

def planarize (ρ : ℝ) : R3 ≃ₜ R3 :=
  (xChart 20 40 (by norm_num)).trans
    ((SlabMoves.vertical (centerX ρ) (fun _ => 1/2) (centerX_continuous ρ) continuous_const
      (centerX_bounds ρ) (by intro p; norm_num)).trans (xChart 20 40 (by norm_num)).symm)

theorem planarize_value (ρ x y z : ℝ) : planarize ρ (x,y,z)=
    (20+20*warp (centerX ρ (y,z)) (1/2) ((x-20)/20),y,z) := by
  change (20+(40-20)*warp (centerX ρ (y,z)) (1/2) ((x-20)/(40-20)),y,z)=_
  norm_num

theorem planarize_fixed (ρ x y z : ℝ)
    (h : x≤20 ∨ 40≤x ∨ y≤2200/23 ∨ 200≤y ∨ 1/10≤|z|) :
    planarize ρ (x,y,z)=(x,y,z) := by
  rw [planarize_value]
  have hw : warp (centerX ρ (y,z)) (1/2) ((x-20)/20)=(x-20)/20 := by
    rcases h with hx|hx|h
    · exact warp_below (centerX_bounds ρ _).1 (by linarith)
    · exact warp_above (centerX_bounds ρ _).2 (by linarith)
    · rw [centerX_off ρ _ h]; simp [warp]
  rw [hw]; congr 1; ring

theorem planarize_strip (ρ q : ℝ) (v : Time) (hq : 0≤q) (hq' : q≤finishQ) :
    planarize ρ (strip ρ q v.val)=(30,200-q,hValue ρ q v.val 0) := by
  let x := (strip ρ q v.val).1
  let z := hValue ρ q v.val 0
  have he : strip ρ q v.val=(x,200-q,z) := rfl
  have ha : centerX ρ (200-q,z)=(x-20)/20 := by
    unfold centerX aRaw
    rw [show (200-q,z).1=200-q by rfl,qClip_at q hq hq',show (200-q,z).2=z by rfl]
    change mix (1/2) (((strip ρ q (vClip ρ q (hValue ρ q v.val 0)).val).1-20)/20) (cutoff z)=_
    rw [vClip_at,cutoff_inner _ (height_bound ρ q v hq)]
    simp [mix,x]
  rw [he,planarize_value,← ha,warp_at (centerX_bounds ρ _).1 (centerX_bounds ρ _).2]
  norm_num
  rfl

theorem planarize_physical (ρ : ℝ) (hρ : 0<ρ) (q : ℝ) (v : Time) (hq : 0≤q) (hq' : q≤finishQ) :
    planarize ρ (chartA (physical ρ hρ (q,v.val,0)))=(30,200-q,hValue ρ q v.val 0) := by
  change planarize ρ (chartA (chartA.symm (strip ρ q v.val)))=_
  rw [chartA.apply_symm_apply]
  exact planarize_strip ρ q v hq hq'

/-- The support misses every original retained strand pointwise. -/
theorem planarize_retained (ρ : ℝ) (p : R3) (hp : p∈transportedA) : planarize ρ p=p := by
  rcases p with ⟨x,y,z⟩
  by_cases hb : (x,y,z)∈box gridA
  · have hm : (x,y,z)∈markedA := by rw [← A_exact_region]; exact ⟨hp,hb⟩
    rcases hm with hm|hm
    · obtain ⟨s,_,_,he⟩ := hm
      have hy : y=200 := congrArg (fun p : R3 => p.2.1) he
      exact planarize_fixed ρ x y z (Or.inr (Or.inr (Or.inr (Or.inl hy.ge))))
    · obtain ⟨s,_,_,he⟩ := hm
      have hy : y=2200/23 := congrArg (fun p : R3 => p.2.1) he
      exact planarize_fixed ρ x y z (Or.inr (Or.inr (Or.inl hy.le)))
  · apply planarize_fixed
    by_contra hn
    push_neg at hn
    apply hb
    have hz := abs_lt.mp hn.2.2.2.2
    refine ⟨?_,?_⟩
    · change 20≤x ∧ x≤40 ∧ 80≤y ∧ y≤210
      exact ⟨hn.1.le,hn.2.1.le,by linarith [hn.2.2.1],by linarith [hn.2.2.2.1]⟩
    · simpa [MarkedDiskCollars.width] using And.intro hz.1.le hz.2.le

#print axioms qClip_at
#print axioms vClip_at
#print axioms aRaw_bounds
#print axioms aRaw_continuous
#print axioms centerX_continuous
#print axioms centerX_bounds
#print axioms centerX_off
#print axioms planarize_fixed
#print axioms planarize_strip
#print axioms planarize_physical
#print axioms planarize_retained
end KnotGeometry.BlueBandPlanarize
