import KnotGeometry.BlueParallelBand
import KnotGeometry.ArcStretch
import KnotGeometry.RadialDiskChart
import KnotGeometry.DetourRectangle

/-! The meridian chart is determined by the actual normal longitude on
edge 44 of the upper component. The right edge of the meridian disk
is glued to the actual band, not to an arbitrary isotopic arc.
The resulting surface domain is an ordinary rectangle. -/
noncomputable section
namespace KnotGeometry.BlueMeridianChart
open Set PolygonCycle
open BlueParallelBand (P edge topTime timeValue rad rad_bounds timeValue_bounds longitude)
open scoped Topology
set_option maxHeartbeats 6000000

def a (ρ : ℝ) : ℝ := (44+timeValue ρ zeroTime)/46
def b (ρ : ℝ) : ℝ := (timeValue ρ oneTime-timeValue ρ zeroTime)/46

theorem affine_time (ρ : ℝ) (v : Time) :
    timeValue ρ v = timeValue ρ zeroTime+
      (timeValue ρ oneTime-timeValue ρ zeroTime)*v.val := by
  unfold timeValue BlueSourceBand.height
  simp only [zeroTime,oneTime]
  ring

theorem time_difference (ρ : ℝ) :
    timeValue ρ oneTime-timeValue ρ zeroTime=(1/10)/(4-rad ρ/120) := by
  unfold timeValue BlueSourceBand.height
  simp only [zeroTime,oneTime]
  ring

theorem b_pos (ρ : ℝ) : 0<b ρ := by
  unfold b
  rw [time_difference]
  have h : 0<4-rad ρ/120 := by linarith [(rad_bounds ρ).2]
  positivity

theorem b_lt (ρ : ℝ) : b ρ<1 := by
  have h₀ := (timeValue_bounds ρ zeroTime).1
  have h₁ := (timeValue_bounds ρ oneTime).2
  unfold b
  linarith

theorem longitude_affine (ρ : ℝ) (v : Time) :
    longitude (topTime ρ v)=Circle.exp (2*Real.pi*(a ρ+b ρ*v.val)) := by
  change AddCircle.homeomorphCircle (period_pos P.n).ne'
    (↑(timeCoord edge (topTime ρ v)):AddCircle (period P.n))=_
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
  have hn : P.n+1=46 := by decide +kernel
  have hp : period P.n=46 := by unfold period; exact_mod_cast hn
  rw [hp]
  congr 1
  change 2*Real.pi/46*(44+timeValue ρ v)=2*Real.pi*(a ρ+b ρ*v.val)
  rw [affine_time]
  unfold a b
  ring

def perimeter (ρ : ℝ) : SquarePhaseDegree.Perimeter ≃ₜ Circle :=
  ArcStretch.chart (b ρ) (b_pos ρ) (b_lt ρ) (a ρ)

theorem perimeter_right (ρ : ℝ) (v : Time) :
    perimeter ρ (SquarePhaseDegree.right v)=longitude (topTime ρ v) := by
  exact (ArcStretch.chart_right (b ρ) (b_pos ρ) (b_lt ρ) (a ρ) v).trans
    (longitude_affine ρ v).symm

def chart (ρ : ℝ) : DetourDisk.Rectangle ≃ₜ Disk :=
  RadialDiskChart.diskChart (perimeter ρ)

theorem chart_right (ρ : ℝ) (v : Time) :
    chart ρ (oneTime,v)=DetourDisk.diskEdge (fun v => longitude (topTime ρ v)) v := by
  rw [chart,RadialDiskChart.chart_right,perimeter_right]
  rfl

def rectangle (ρ : ℝ) :
    DetourDisk.Surface (fun v => longitude (topTime ρ v)) ≃ₜ DetourDisk.Rectangle :=
  DetourRectangle.rectangleHomeo _ (chart ρ) (chart_right ρ)

theorem rectangle_lower (ρ : ℝ) (v : Time) :
    rectangle ρ (Quot.mk _ (.inl (oneTime,v)))=(oneTime,v) :=
  DetourRectangle.rectangle_lower _ _ _ v

#print axioms affine_time
#print axioms time_difference
#print axioms b_pos
#print axioms b_lt
#print axioms longitude_affine
#print axioms perimeter_right
#print axioms chart_right
#print axioms rectangle
#print axioms rectangle_lower
end KnotGeometry.BlueMeridianChart
