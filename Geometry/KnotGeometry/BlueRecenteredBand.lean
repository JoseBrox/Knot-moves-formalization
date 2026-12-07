import KnotGeometry.BlueUpperParallelTransport
import KnotGeometry.BlueRadialAdmissible

/-! Exact image of the radialized A band under the upper-parallel
recentering. The portion between the parallel (radius 3/4) and the
outer boundary is moved to the entire marked radial segment; every
point beyond the boundary is fixed. This applies to both actual band
legs (v=0,1), and is independent of the integer framing correction. -/
noncomputable section
namespace KnotGeometry.BlueRecenteredBand
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open BlueActualDetour BlueRadialAdmissible BlueEnlargedUpper BlueRoundCoordinates
open BlueFilledCollar BlueRadialBand BlueUpperParallelTransport
open scoped Topology
set_option maxHeartbeats 1500000

variable (E : Admissible)

def q (p : BlueRadialAdmissible.Rect) := qAt E.D.ρ p.1

theorem band_outside (p : BlueRadialAdmissible.Rect) (hp : 2*E.D.ρ<q E p) :
    move E.A (BlueRadialAdmissible.physicalBand E p)=BlueRadialAdmissible.physicalBand E p := by
  apply fixed_exterior
  rintro ⟨t,_,he⟩
  exact (not_lt_of_ge (big_intersection E p t he.symm)) hp

theorem band_inside_coordinates (p : BlueRadialAdmissible.Rect) (hlo : E.D.ρ≤q E p) (hhi : q E p≤2*E.D.ρ) :
    BlueRadialAdmissible.physicalBand E p=(bigUpper E.A).tube ()
      (radialDisk (q E p/(2*E.D.ρ)) (by exact div_nonneg (le_trans E.D.positive.le hlo) (by linarith [E.D.positive]))
        ((div_le_one (by linarith [E.D.positive])).mpr hhi),longitude E.D p.2) := by
  have hpos : 0<2*E.D.ρ := by linarith [E.D.positive]
  have hhalf : 1/2≤q E p/(2*E.D.ρ) := (le_div_iff₀ hpos).mpr (by linarith)
  have h1 : q E p/(2*E.D.ρ)≤1 := (div_le_one hpos).mpr hhi
  rw [physical_radial E.A _ hhalf h1]
  unfold BlueRadialAdmissible.physicalBand
  rw [physical_value _ E.D.positive,BlueSeamAffine.physical_upper _ E.D.positive]
  · rw [BlueSeamAffine.time_marked]
    have he : 2*E.D.ρ*(q E p/(2*E.D.ρ))=q E p := by field_simp
    rw [he]
    simp [q]
  · change E.D.ρ/2≤q E p
    linarith [E.D.positive]
  · change q E p≤1
    linarith [E.small]
  · rw [BlueSeamAffine.time_marked]
    exact ⟨(BlueParallelBand.timeValue_bounds _ _).1.le,(BlueParallelBand.timeValue_bounds _ _).2.le⟩

/-- The normalized affine radius of the moved band point. -/
def recenteredRadius (p : BlueRadialAdmissible.Rect) : ℝ := 4*(q E p/(2*E.D.ρ))-3

theorem recentered_bounds (p : BlueRadialAdmissible.Rect) (hlo : 3*E.D.ρ/2≤q E p) (hhi : q E p≤2*E.D.ρ) :
    0≤recenteredRadius E p ∧ recenteredRadius E p≤1 := by
  have hpos : 0<2*E.D.ρ := by linarith [E.D.positive]
  have h₀ : 3/4≤q E p/(2*E.D.ρ) := (le_div_iff₀ hpos).mpr (by linarith)
  have h₁ : q E p/(2*E.D.ρ)≤1 := (div_le_one hpos).mpr hhi
  unfold recenteredRadius
  constructor <;> linarith

theorem recentered_band (p : BlueRadialAdmissible.Rect) (hlo : 3*E.D.ρ/2≤q E p) (hhi : q E p≤2*E.D.ρ) :
    move E.A (BlueRadialAdmissible.physicalBand E p) = (bigUpper E.A).tube ()
      (radialDisk (recenteredRadius E p) (recentered_bounds E p hlo hhi).1
        (recentered_bounds E p hlo hhi).2,longitude E.D p.2) := by
  have hb : E.D.ρ≤q E p := by linarith [E.D.positive]
  rw [band_inside_coordinates E p hb hhi]
  have h := radial_leg E.A (longitude E.D p.2) (recenteredRadius E p)
    (recentered_bounds E p hlo hhi).1 (recentered_bounds E p hlo hhi).2
  have he : scale+(1-scale)*recenteredRadius E p=q E p/(2*E.D.ρ) := by
    unfold recenteredRadius scale BlueRadialCollarChart.scale
    ring
  convert h using 3 <;> try rfl
  apply Prod.ext
  · apply Subtype.ext
    change (q E p/(2*E.D.ρ)) • (-1 : Circle).val = (scale+(1-scale)*recenteredRadius E p) • (-1 : Circle).val
    rw [he]
  · rfl

#print axioms band_outside
#print axioms band_inside_coordinates
#print axioms recentered_bounds
#print axioms recentered_band
end KnotGeometry.BlueRecenteredBand
