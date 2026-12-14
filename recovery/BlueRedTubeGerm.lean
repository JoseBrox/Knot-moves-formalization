import KnotGeometry.BlueSeparatedCore
import KnotGeometry.BlueStandardCancellation
import KnotGeometry.BlueMeridianCharacter

/-! Keep the complete red reference tube, not just its marked core,
through the physical standardization. The red polygon has x ≥ 50;
all miter displacements at radius ≤ 1 have magnitude ≤ 2 in x. -/
noncomputable section
namespace KnotGeometry.BlueRedTubeGerm
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open BlueActualDetour BlueRadialAdmissible BluePreferredSystem BlueNestedAssembly
open BlueStandardCancellation BlueStandardSurvivor BlueSeparatedCore BlueRoundCoordinates
open BlueBandSphereComparison BlueReferenceSystem IntrinsicFraming
open BlueDiskNeighborhood BlueSlideExterior BlueSurvivorFraming
open CoreTubeFilling GraphDisks PanelDisks StraightenedRegions CollarStraightening
set_option maxHeartbeats 1500000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

private theorem red_x_integer (i : Edge (BlueReferenceSystem.P 2).n) :
    50≤((BlueReferenceSystem.P 2).at i).x := by revert i; decide +kernel

theorem red_x (i : Edge (BlueReferenceSystem.P 2).n) (t : Time) :
    50≤(segment ((BlueReferenceSystem.P 2).at i) ((BlueReferenceSystem.P 2).at (next i)) t).1 := by
  change (50:ℝ)≤lerp _ _ _
  exact (le_min (by exact_mod_cast red_x_integer i) (by exact_mod_cast red_x_integer (next i))).trans (lerp_bounds _ _ t).1

private theorem normal_x_bound (D : MiterEdge.Data) (a : ℝ) (ha : |a|≤1) : |a*D.dx-D.dy|≤2 := by
  have hx : |D.dx|≤1 := abs_le_of_sq_le_sq (by nlinarith [D.unit,sq_nonneg D.dy]) zero_le_one
  have hy : |D.dy|≤1 := abs_le_of_sq_le_sq (by nlinarith [D.unit,sq_nonneg D.dx]) zero_le_one
  calc
    |a*D.dx-D.dy|≤|a*D.dx|+|D.dy| := abs_sub _ _
    _≤2 := by rw [abs_mul]; nlinarith [mul_le_mul ha hx (abs_nonneg _) zero_le_one]

theorem raw_red_halfspace (ρ : ℝ) (hρ : 0<ρ) (hs : ρ≤1) (t : Torus) :
    40<(MiterTube.tube (frames 2) ρ t).1 := by
  obtain ⟨i,u,_,he⟩ := halfOpen ((domainHomeo (BlueReferenceSystem.P 2).n).symm t.2)
  unfold MiterTube.tube
  rw [he]
  change 40<(segment ((BlueReferenceSystem.P 2).at i) ((BlueReferenceSystem.P 2).at (next i)) u).1+
    ρ*t.1.val.re*(MiterTube.normalSample (frames 2) (i,u)).1
  have h₀ := red_x i u
  let E := (frames 2).edge i
  have hn₀ := normal_x_bound E E.a E.abnd
  have hn₁ := normal_x_bound E E.b E.bbnd
  have hn : |(MiterTube.normalSample (frames 2) (i,u)).1|≤2 := by
    change |lerp (E.a*E.dx-E.dy) (E.b*E.dx-E.dy) u.val|≤2
    exact abs_le.mpr ⟨(le_min (abs_le.mp hn₀).1 (abs_le.mp hn₁).1).trans (lerp_bounds _ _ u).1,
      (lerp_bounds _ _ u).2.trans (max_le (abs_le.mp hn₀).2 (abs_le.mp hn₁).2)⟩
  have hz : |t.1.val.re|≤1 := (Complex.abs_re_le_norm _).trans (diskNorm _)
  have hp : |ρ*t.1.val.re*(MiterTube.normalSample (frames 2) (i,u)).1|≤2 := by
    rw [abs_mul,abs_mul,abs_of_pos hρ]
    exact (mul_le_mul (mul_le_mul hs hz (abs_nonneg _) zero_le_one) hn (abs_nonneg _) (by norm_num)).trans (by norm_num)
  linarith [(abs_le.mp hp).1]

theorem straight_off (p : R3) (hp : 40<p.1) :
    chartA p=flatten gridA p ∧ BlueSeparatedChart.chart p=chartA p := by
  rcases p with ⟨x,y,z⟩
  have hax : ax (x,y,gridA.diffR (x,y,z))=(x,y,gridA.diffR (x,y,z)) := by
    unfold ax
    exact xStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num) (Or.inr (Or.inl hp.le))
  have hay : ay (x,y,gridA.diffR (x,y,z))=(x,y,gridA.diffR (x,y,z)) := by
    unfold ay
    exact yStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num) (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
  constructor
  · change ay (ax (x,y,gridA.diffR (x,y,z)))=_
    rw [hax,hay]; rfl
  · change ay (BlueSeparatedChart.newAx (x,y,gridA.diffR (x,y,z)))=ay (ax (x,y,gridA.diffR (x,y,z)))
    rw [BlueSeparatedChart.newAx_off _ _ _ (Or.inr (Or.inl hp.le))]

variable (E : Admissible)

def raw (t : Torus) : R3 := MiterTube.tube (frames 2) E.D.ρ (adjust (E.D.n (.inr 2)) t)

theorem raw_halfspace (t : Torus) : 40<(raw E t).1 := raw_red_halfspace _ E.D.positive E.D.small _

theorem actual_red_value (t : Torus) : (actual E.D).tube (.inr 2) t=blueSphere (raw E t) := BlueMeridianCharacter.actual_value E.D 2 t

/-- The recentering, planarization, height normalization and separate
chart cancel exactly on every point of the complete red source tube. -/
theorem standard_red_fixed (t : Torus) :
    separateSphere (standardMotion E ((actual E.D).tube (.inr 2) t))=(actual E.D).tube (.inr 2) t := by
  have h := raw_halfspace E t
  have hs := straight_off _ h
  have hx : 40≤(chartA (raw E t)).1 := by rw [hs.1]; exact h.le
  change separateSphere (normSphere E (planeMove E (BlueUpperParallelTransport.move E.A ((actual E.D).tube (.inr 2) t))))=_
  rw [BlueUpperParallelTransport.fixed_other E.A 2 (by decide),actual_red_value,planeMove_value]
  have hp : BlueBandPlanarize.planarize E.D.ρ (chartA (raw E t))=chartA (raw E t) := BlueBandPlanarize.planarize_fixed _ _ _ _ (Or.inr (Or.inl hx))
  have hn : BlueBandHeightNormalization.normalize E.D.ρ (chartA (raw E t))=chartA (raw E t) := BlueBandHeightNormalization.normalize_fixed _ _ _ _ (Or.inr (Or.inl hx))
  rw [hp,normSphere_value,hn,← hs.2,separate_value]

variable {E : Admissible} {R : Restriction E}

theorem cleared_red_value (a : ℝ) (ha : 0<a) (ha' : a<1) (b : ℝ) (hb : 0<b) (hb' : b<1)
    (C : ClearSystem E R) (hC : C.L=FramedTubeRestrictionAt.restrictAt (FramedTubeRestrictionAt.restrictAt (restoredPair E R) BlueDiskNeighborhood.lowerIndex a ha ha') BlueDiskNeighborhood.redIndex b hb hb') (t : Torus) :
    C.L.tube BlueDiskNeighborhood.redIndex t=(actual E.D).tube (.inr 2) (coreMap b hb hb' t) := by
  rw [hC,FramedTubeRestrictionAt.chosen,FramedTubeRestrictionAt.other _ BlueDiskNeighborhood.lowerIndex _ _ _ BlueDiskNeighborhood.redIndex (by decide)]
  exact restored_red E R _

/-- Exact full-tube tracking of the red survivor after the real
cancellation. The red restriction is a radial restriction of the
original reference tube, with unchanged framed parametrization. -/
theorem exact_cancellation : ∃ (E : Admissible) (R : Restriction E) (C : ClearSystem E R)
    (b : ℝ) (hb : 0<b) (hb' : b<1),
    Nonempty (Filled (actual E.D) ≃ₜ Filled (standardized C)) ∧
    HasCoefficient (single (standardized C) (.inl ())) 0 ∧
    HasCoefficient (single (standardized C) (.inr ())) 1 ∧
    ∀ t : Torus,separateSphere ((standardized C).tube (.inr ()) t)=blueSphere (raw E (coreMap b hb hb' t)) := by
  obtain ⟨E,R,hl,hr⟩ := BlueSlideDisk.disk_clear_exists
  obtain ⟨a,ha,ha',b,hb,hb',C,hC⟩ := clear_system_exact E R hl hr
  have hred : HasCoefficient (single C.L BlueDiskNeighborhood.redIndex) 1 := by
    rw [hC,single_chosen,single_other _ BlueDiskNeighborhood.lowerIndex BlueDiskNeighborhood.redIndex (by decide)]
    exact CoreExteriorFraming.coefficient_restrict _ b hb hb' 1 (red_coefficient E R)
  have hlow : HasCoefficient (single C.L BlueDiskNeighborhood.lowerIndex) 0 := by
    rw [hC,single_other _ BlueDiskNeighborhood.redIndex BlueDiskNeighborhood.lowerIndex (by decide),single_chosen]
    exact CoreExteriorFraming.coefficient_restrict _ a ha ha' 0 (BlueMutualZero.lower_preferred E R)
  refine ⟨E,R,C,b,hb,hb',standard_filling C,standard_lower_coefficient C hlow,standard_red_coefficient C hred,?_⟩
  intro t
  change separateSphere (standardMotion E (C.L.tube BlueDiskNeighborhood.redIndex t))=_
  rw [cleared_red_value a ha ha' b hb hb' C hC,standard_red_fixed,actual_red_value]

#print axioms red_x
#print axioms raw_red_halfspace
#print axioms straight_off
#print axioms standard_red_fixed
#print axioms cleared_red_value
#print axioms exact_cancellation
end KnotGeometry.BlueRedTubeGerm
