import KnotGeometry.BlueLocalLegExhaustion

/-! Read the five retained local arcs of the source mesh as exact
subintervals of the three original polygon edges, and identify the
removed attaching intervals. -/
noncomputable section
namespace KnotGeometry.BlueLocalRetainedArcs
open Set PolygonCycle PolygonRealization Figure2Realizations
open GraphDisks PanelDisks SourcePassages MarkedDiskCollars
open BlueLocalArcPaths BlueLocalLegExhaustion BlueSeparatedCore BlueSeparatedLegs BlueSeparatedChart
open BlueStandardBandCore
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

def horiz : E panelA := ⟨⟨1,by decide⟩,⟨68,by decide⟩⟩
def path (e : E panelA) (t : ℝ) : R3 := atR (start panelA e) (finish panelA e) t

theorem path_value (e : E panelA) (t : Time) : path e t.val=linkMap panelA (sampleLink panelA e t) := rfl

def pieceH : GraphDisks.Piece := ⟨0,1,.noHit⟩

theorem flat_upper (t : ℝ) (ht : 0≤t) (ht' : t≤1) : flatten gridA (path edgeA0 t)=(20+20*t,200,4*t-2) := by
  have hp : pieceA0.ok gridA (start panelA edgeA0) (finish panelA edgeA0) := by decide +kernel
  have hd : gridA.diffQ (atQ (start panelA edgeA0) (finish panelA edgeA0) pieceA0.lo) = (-2 : ℚ) := by decide +kernel
  have hk : slopeQ gridA (start panelA edgeA0) (finish panelA edgeA0) pieceA0 = (4 : ℚ) := by decide +kernel
  have h₀ : (pieceA0.lo : ℝ) ≤ t := by norm_num [pieceA0]; exact ht
  have h₁ : t ≤ (pieceA0.hi : ℝ) := by norm_num [pieceA0]; exact ht'
  unfold path
  rw [flat_piece _ _ _ _ hp _ h₀ h₁,hd,hk]
  rw [show start panelA edgeA0 = (⟨20,200,-1,-50,true⟩ : V) from rfl,
      show finish panelA edgeA0 = (⟨40,200,1,51,true⟩ : V) from rfl]
  apply Prod.ext
  · norm_num [mix] <;> ring
  · apply Prod.ext
    · norm_num [mix] <;> ring
    · norm_num [pieceA0] <;> ring

theorem flat_lower (t : ℝ) (ht : 0≤t) (ht' : t≤1) : flatten gridA (path edgeA1 t)=(30,100-10*t,5/12-23*t/24) := by
  have hp : pieceA1.ok gridA (start panelA edgeA1) (finish panelA edgeA1) := by decide +kernel
  have hd : gridA.diffQ (atQ (start panelA edgeA1) (finish panelA edgeA1) pieceA1.lo) = (5/12 : ℚ) := by decide +kernel
  have hk : slopeQ gridA (start panelA edgeA1) (finish panelA edgeA1) pieceA1 = (-23/24 : ℚ) := by decide +kernel
  have h₀ : (pieceA1.lo : ℝ) ≤ t := by norm_num [pieceA1]; exact ht
  have h₁ : t ≤ (pieceA1.hi : ℝ) := by norm_num [pieceA1]; exact ht'
  unfold path
  rw [flat_piece _ _ _ _ hp _ h₀ h₁,hd,hk]
  rw [show start panelA edgeA1 = (⟨30,100,0,0,false⟩ : V) from rfl,
      show finish panelA edgeA1 = (⟨30,90,0,0,false⟩ : V) from rfl]
  apply Prod.ext
  · norm_num [mix] <;> ring
  · apply Prod.ext
    · norm_num [mix] <;> ring
    · norm_num [pieceA1] <;> ring

theorem flat_horiz (t : ℝ) (ht : 0≤t) (ht' : t≤1) : flatten gridA (path horiz t)=(40-10*t,100,2-19*t/12) := by
  have hp : pieceH.ok gridA (start panelA horiz) (finish panelA horiz) := by decide +kernel
  have hd : gridA.diffQ (atQ (start panelA horiz) (finish panelA horiz) pieceH.lo) = (2 : ℚ) := by decide +kernel
  have hk : slopeQ gridA (start panelA horiz) (finish panelA horiz) pieceH = (-19/12 : ℚ) := by decide +kernel
  have h₀ : (pieceH.lo : ℝ) ≤ t := by norm_num [pieceH]; exact ht
  have h₁ : t ≤ (pieceH.hi : ℝ) := by norm_num [pieceH]; exact ht'
  unfold path
  rw [flat_piece _ _ _ _ hp _ h₀ h₁,hd,hk]
  rw [show start panelA horiz = (⟨40,100,1,52,false⟩ : V) from rfl,
      show finish panelA horiz = (⟨30,100,0,0,false⟩ : V) from rfl]
  apply Prod.ext
  · norm_num [mix] <;> ring
  · apply Prod.ext
    · norm_num [mix] <;> ring
    · norm_num [pieceH] <;> ring

theorem arc_path (i : J) (e : E panelA) (a b : ℝ)
    (hf : ∀ t : Time,lift sourcePoint sourceZ i t=flatten gridA (path e (lerp a b t.val))) :
    arcRange i=path e '' Icc (min a b) (max a b) := by
  have hv (t : Time) : sourceArc i t=path e (lerp a b t.val) := by
    unfold sourceArc
    rw [hf,Homeomorph.symm_apply_apply]
  ext p
  constructor
  · rintro ⟨t,rfl⟩; exact ⟨_,lerp_bounds a b t,(hv t).symm⟩
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨t,ht⟩ := mix_exists a b s hs.1 hs.2
    exact ⟨t,by rw [hv]; change lerp a b t.val=s at ht; rw [ht]⟩

-- All checks below concern the complete affine segments.
theorem upper_left : arcRange 0=path edgeA0 '' Icc (0) (39/80) := by
  rw [arc_path 0 edgeA0 (0) (39/80)]
  · rw [min_eq_left (by norm_num : (0:ℝ)≤39/80),max_eq_right (by norm_num : (0:ℝ)≤39/80)]
  · intro t
    have ht := lerp_bounds (0:ℝ) (39/80:ℝ) t
    rw [min_eq_left (by norm_num : (0:ℝ)≤39/80),max_eq_right (by norm_num : (0:ℝ)≤39/80)] at ht
    rw [flat_upper _ (by linarith [ht.1]) (by linarith [ht.2])]
    unfold lift xy z
    rw [source_point,source_point]
    change (lerp (20:ℝ) (119/4:ℝ) t.val,lerp (200:ℝ) (200:ℝ) t.val,lerp (-2:ℝ) (-1/20:ℝ) t.val) = _
    simp only [lerp]
    apply Prod.ext <;> ring

theorem upper_right : arcRange 5=path edgeA0 '' Icc (41/80) (1) := by
  rw [arc_path 5 edgeA0 (1) (41/80)]
  · rw [min_eq_right (by norm_num : (41/80:ℝ)≤1),max_eq_left (by norm_num : (41/80:ℝ)≤1)]
  · intro t
    have ht := lerp_bounds (1:ℝ) (41/80:ℝ) t
    rw [min_eq_right (by norm_num : (41/80:ℝ)≤1),max_eq_left (by norm_num : (41/80:ℝ)≤1)] at ht
    rw [flat_upper _ (by linarith [ht.1]) (by linarith [ht.2])]
    unfold lift xy z
    rw [source_point,source_point]
    change (lerp (40:ℝ) (121/4:ℝ) t.val,lerp (200:ℝ) (200:ℝ) t.val,lerp (2:ℝ) (1/20:ℝ) t.val) = _
    simp only [lerp]
    apply Prod.ext <;> ring

theorem lower_left : arcRange 4=path edgeA1 '' Icc (56/115) (1) := by
  rw [arc_path 4 edgeA1 (56/115) (1)]
  · rw [min_eq_left (by norm_num : (56/115:ℝ)≤1),max_eq_right (by norm_num : (56/115:ℝ)≤1)]
  · intro t
    have ht := lerp_bounds (56/115:ℝ) (1:ℝ) t
    rw [min_eq_left (by norm_num : (56/115:ℝ)≤1),max_eq_right (by norm_num : (56/115:ℝ)≤1)] at ht
    rw [flat_lower _ (by linarith [ht.1]) (by linarith [ht.2])]
    unfold lift xy z
    rw [source_point,source_point]
    change (lerp (30:ℝ) (30:ℝ) t.val,lerp (2188/23:ℝ) (90:ℝ) t.val,lerp (-1/20:ℝ) (-13/24:ℝ) t.val) = _
    simp only [lerp]
    apply Prod.ext <;> ring

theorem lower_right : arcRange 10=path edgeA1 '' Icc (0) (44/115) := by
  rw [arc_path 10 edgeA1 (44/115) (0)]
  · rw [min_eq_right (by norm_num : (0:ℝ)≤44/115),max_eq_left (by norm_num : (0:ℝ)≤44/115)]
  · intro t
    have ht := lerp_bounds (44/115:ℝ) (0:ℝ) t
    rw [min_eq_right (by norm_num : (0:ℝ)≤44/115),max_eq_left (by norm_num : (0:ℝ)≤44/115)] at ht
    rw [flat_lower _ (by linarith [ht.1]) (by linarith [ht.2])]
    unfold lift xy z
    rw [source_point,source_point]
    change (lerp (30:ℝ) (30:ℝ) t.val,lerp (2212/23:ℝ) (100:ℝ) t.val,lerp (1/20:ℝ) (5/12:ℝ) t.val) = _
    simp only [lerp]
    apply Prod.ext <;> ring

theorem lower_horiz : arcRange 11=path horiz '' Icc (0) (1) := by
  rw [arc_path 11 horiz (1) (0)]
  · rw [min_eq_right (by norm_num : (0:ℝ)≤1),max_eq_left (by norm_num : (0:ℝ)≤1)]
  · intro t
    have ht := lerp_bounds (1:ℝ) (0:ℝ) t
    rw [min_eq_right (by norm_num : (0:ℝ)≤1),max_eq_left (by norm_num : (0:ℝ)≤1)] at ht
    rw [flat_horiz _ (by linarith [ht.1]) (by linarith [ht.2])]
    unfold lift xy z
    rw [source_point,source_point]
    change (lerp (30:ℝ) (40:ℝ) t.val,lerp (100:ℝ) (100:ℝ) t.val,lerp (5/12:ℝ) (2:ℝ) t.val) = _
    simp only [lerp]
    apply Prod.ext <;> ring


theorem upper_cut : upperCut=path edgeA0 '' Ioo (39/80) (41/80) := by
  ext p
  constructor
  · rintro ⟨v,hv,rfl⟩
    let s := BlueSourceBand.height v
    have h : -(1/20:ℝ)<s ∧ s<1/20 := by
      change 0<v.val ∧ v.val<1 at hv
      unfold s BlueSourceBand.height
      constructor <;> linarith [hv.1,hv.2]
    refine ⟨1/2+s/4,⟨by linarith [h.1],by linarith [h.2]⟩,?_⟩
    apply (flatten gridA).injective
    rw [flat_upper _ (by linarith [h.1]) (by linarith [h.2])]
    change _=flatten gridA ((flatten gridA).symm (30+5*s,200,s))
    rw [Homeomorph.apply_symm_apply]
    apply Prod.ext <;> ring
  · rintro ⟨t,ht,rfl⟩
    let s := 4*t-2
    have h : -(1/20:ℝ)<s ∧ s<1/20 := by unfold s; constructor <;> linarith [ht.1,ht.2]
    let v : Time := ⟨10*s+1/2,by linarith [h.1],by linarith [h.2]⟩
    refine ⟨v,⟨by change 0<10*s+1/2; linarith [h.1],by change 10*s+1/2<1; linarith [h.2]⟩,?_⟩
    apply (flatten gridA).injective
    unfold upperRaw
    rw [Homeomorph.apply_symm_apply,flat_upper _ (by linarith [ht.1]) (by linarith [ht.2])]
    have he : BlueSourceBand.height v=s := by unfold BlueSourceBand.height v; dsimp; ring
    rw [he]
    unfold s
    apply Prod.ext <;> ring

theorem lower_cut : lowerCut=path edgeA1 '' Icc (44/115) (56/115) := by
  ext p
  constructor
  · rintro ⟨v,_,rfl⟩
    let s := BlueSourceBand.height v
    have h := abs_le.mp (height_small v)
    change -(1/20:ℝ)≤s ∧ s≤1/20 at h
    refine ⟨10/23-24*s/23,⟨by linarith [h.2],by linarith [h.1]⟩,?_⟩
    apply (flatten gridA).injective
    rw [flat_lower _ (by linarith [h.2]) (by linarith [h.1])]
    change _=flatten gridA ((flatten gridA).symm (30,lowerY s,s))
    rw [Homeomorph.apply_symm_apply]
    unfold lowerY
    apply Prod.ext <;> ring
  · rintro ⟨t,ht,rfl⟩
    let s := 5/12-23*t/24
    have h : -(1/20:ℝ)≤s ∧ s≤1/20 := by unfold s; constructor <;> linarith [ht.1,ht.2]
    let v : Time := ⟨10*s+1/2,by linarith [h.1],by linarith [h.2]⟩
    refine ⟨v,mem_univ _,?_⟩
    apply (flatten gridA).injective
    unfold lowerRaw
    rw [Homeomorph.apply_symm_apply,flat_lower _ (by linarith [ht.1]) (by linarith [ht.2])]
    have he : BlueSourceBand.height v=s := by unfold BlueSourceBand.height v; dsimp; ring
    rw [he]
    unfold s lowerY
    apply Prod.ext <;> ring

#print axioms flat_upper
#print axioms flat_lower
#print axioms flat_horiz
#print axioms arc_path
#print axioms upper_left
#print axioms upper_right
#print axioms lower_left
#print axioms lower_right
#print axioms lower_horiz
#print axioms upper_cut
#print axioms lower_cut
end KnotGeometry.BlueLocalRetainedArcs
