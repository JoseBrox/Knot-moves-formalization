import KnotGeometry.BlueRecenteredBand

/-! Reparametrize the exact recentered radial band to the full central
band of the affine chart, including the formerly deleted upper radius.
This preserves the actual longitude parameters and extends each leg
all the way to its original upper core endpoint. -/
noncomputable section
namespace KnotGeometry.BlueFullRadialLeg
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open BlueActualDetour BlueRadialAdmissible BlueEnlargedUpper BlueRoundCoordinates
open BlueFilledCollar BlueRadialBand BlueUpperParallelTransport BlueRecenteredBand
open BlueSeamAffine BlueParallelBand GraphDisks CollarStraightening StraightenedRegions PanelDisks
open scoped Topology
set_option maxHeartbeats 1500000

/-- The central band formula does not require the lower bound on the
radial coordinate needed by the full three-dimensional sector. -/
theorem central_upper (ρ : ℝ) (hρ : 0<ρ) (r : ℝ) (v : Time)
    (hr : 0≤r) (hr' : r≤1) :
    physical ρ hρ (r,v.val,0)=
      (20+20*timeValue ρ v,200-r,-1+2*timeValue ρ v) := by
  let p : R3 := (20+20*timeValue ρ v,200-r,-1+2*timeValue ρ v)
  have hf : flatten gridA p=forward ρ (r,v.val,0) := by
    change (p.1,p.2.1,gridA.diffR p)=_
    have ht := timeValue_bounds ρ v
    apply Prod.ext
    · change 20+20*timeValue ρ v=xValue ρ r v.val 0
      rw [planar_x,time_marked,weight_upper _ hr']
      simp [mix]
    · apply Prod.ext
      · rfl
      · change -1+2*timeValue ρ v-heightR gridA.terms (20+20*timeValue ρ v,200-r)=hValue ρ r v.val 0
        rw [graph_value _ _ ⟨ht.1.le,ht.2.le⟩ ⟨hr,hr'⟩,planar_h,weight_upper _ hr',time_marked]
        unfold mix
        ring
  have ha : ay (ax (flatten gridA p))=ax (flatten gridA p) := by
    let s := ax (flatten gridA p)
    change ay (s.1,s.2.1,s.2.2)=(s.1,s.2.1,s.2.2)
    have hy : s.2.1=200-r := rfl
    unfold ay
    apply yStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num)
    exact Or.inr (Or.inl (by rw [hy]; linarith))
  change chartA.symm (ax (forward ρ (r,v.val,0)))=p
  apply chartA.injective
  rw [chartA.apply_symm_apply]
  change ax (forward ρ (r,v.val,0))=ay (ax (flatten gridA p))
  rw [ha,hf]

variable (E : Admissible)

def fullLeg (v : Time) (r : ℝ) : Sphere3 :=
  blueSphere (physical E.D.ρ E.D.positive (r,v.val,0))

theorem fullLeg_radial (v : Time) (s : ℝ) (hs : 0≤s) (hs' : s≤1) :
    (bigUpper E.A).tube () (radialDisk s hs hs',longitude E.D v)=fullLeg E v (2*E.D.ρ*s) := by
  have hr : 0≤2*E.D.ρ*s := mul_nonneg (by linarith [E.D.positive]) hs
  have hr' : 2*E.D.ρ*s≤1 := by
    have h := mul_le_mul_of_nonneg_left hs' (show 0≤2*E.D.ρ by linarith [E.D.positive])
    linarith [E.small]
  rw [fullLeg,central_upper _ _ _ _ hr hr',big_fixed]
  unfold BlueActualDetour.longitude BlueParallelBand.longitude MiterTube.tube
  rw [Homeomorph.symm_apply_apply,BlueParallelBand.section_coords]
  have h : (radialDisk s hs hs').val=s • (-1:ℂ) := rfl
  rw [h]
  congr 1
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · simp [Complex.smul_re] <;> ring
    · simp [Complex.smul_im,BlueParallelBand.topTime] <;> ring

/-- Change only the radial parameter, stretching the first quarter of
the enlarged tube to its full radius. -/
def stretch (r : ℝ) : ℝ := if r≤2*E.D.ρ then 4*r-6*E.D.ρ else r

theorem stretch_small (r : ℝ) (h : r≤2*E.D.ρ) : stretch E r=4*r-6*E.D.ρ := if_pos h

theorem stretch_large (r : ℝ) (h : 2*E.D.ρ<r) : stretch E r=r := if_neg (not_le_of_gt h)

theorem stretch_range (r : ℝ) (hr : 3*E.D.ρ/2≤r) (hr' : r≤finishQ) :
    stretch E r∈Icc 0 finishQ := by
  by_cases h : r≤2*E.D.ρ
  · rw [stretch_small E r h]
    exact ⟨by linarith,by linarith [E.small,finish_pos]⟩
  · rw [stretch_large E r (lt_of_not_ge h)]
    exact ⟨by linarith [E.D.positive],hr'⟩

theorem stretch_surjective (r : ℝ) (hr : r∈Icc 0 finishQ) :
    ∃ q∈Icc (3*E.D.ρ/2) finishQ, stretch E q=r := by
  by_cases h : r≤2*E.D.ρ
  · refine ⟨(r+6*E.D.ρ)/4,⟨by linarith [hr.1],by linarith [E.small,finish_pos]⟩,?_⟩
    rw [stretch_small E _ (by linarith)]
    ring
  · exact ⟨r,⟨by linarith [E.D.positive,lt_of_not_ge h],hr.2⟩,stretch_large E r (lt_of_not_ge h)⟩

theorem moved_band (p : BlueRadialAdmissible.Rect) (h : 3*E.D.ρ/2≤q E p) :
    move E.A (BlueRadialAdmissible.physicalBand E p)=fullLeg E p.2 (stretch E (q E p)) := by
  by_cases h' : q E p≤2*E.D.ρ
  · rw [recentered_band E p h h',fullLeg_radial E,stretch_small E _ h']
    congr 1
    unfold recenteredRadius
    have hp : E.D.ρ≠0 := E.D.positive.ne'
    field_simp [hp] <;> ring
  · rw [band_outside E p (lt_of_not_ge h'),stretch_large E _ (lt_of_not_ge h')]
    rfl

#print axioms central_upper
#print axioms fullLeg_radial
#print axioms stretch_range
#print axioms stretch_surjective
#print axioms moved_band
end KnotGeometry.BlueFullRadialLeg
