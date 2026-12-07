import KnotGeometry.BlueSeparatedLegs
import KnotGeometry.BlueStandardCancellation

/-! Return the standardized survivor to physical coordinates through
an alternative chart which preserves the original retained strands.
The resulting complete legs have explicit piecewise-affine projections. -/
noncomputable section
namespace KnotGeometry.BlueSeparatedCore
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open GraphDisks PanelDisks SourcePassages StraightenedRegions CollarStraightening
open BlueSeparatedChart BlueSeparatedLegs BlueStandardBandCore BlueStandardSurvivor
open BlueRoundCoordinates BlueReferenceSystem BlueBandSphereComparison SphereAmbientExtension
open BlueActualDetour BlueRadialAdmissible BlueStandardCancellation BlueNestedAssembly BluePreferredSystem IntrinsicFraming
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

def original (i : Fin 3) : Set R3 := range (LinkReferenceTubes.core idx i)

theorem original_retained (i : Fin 3) : original i⊆other Figure2Realizations.panelA 2 := by
  rintro p ⟨w,rfl⟩
  exact ⟨⟨idx i,(domainHomeo (P i).n).symm w⟩,idx_not_blue i,rfl⟩

theorem original_chart (i : Fin 3) : chart '' original i=trace i := by
  ext p
  constructor
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨w,(chart_retained _ (original_retained i ⟨w,rfl⟩)).symm⟩
  · rintro ⟨w,rfl⟩
    exact ⟨_,⟨w,rfl⟩,chart_retained _ (original_retained i ⟨w,rfl⟩)⟩

def upperRaw (s : ℝ) : R3 := (flatten gridA).symm (30+5*s,200,s)
def lowerRaw (s : ℝ) : R3 := (flatten gridA).symm (30,lowerY s,s)

theorem upperRaw_chart (s : ℝ) (hs : |s|≤1/10) : chart (upperRaw s)=(30,200,s) := by
  unfold upperRaw
  rw [← flatA0 s (abs_le.mp hs).1 (abs_le.mp hs).2,Homeomorph.symm_apply_apply]
  let t : Time := ⟨paramA0 s,by constructor <;> unfold paramA0 <;> linarith [(abs_le.mp hs).1,(abs_le.mp hs).2]⟩
  change chart (linkMap Figure2Realizations.panelA (sampleLink _ edgeA0 t))=_
  rw [chart_retained _ ⟨sampleLink _ edgeA0 t,by change edgeA0.1.val ≠ 2; decide,rfl⟩]
  exact A0_straight s (abs_le.mp hs).1 (abs_le.mp hs).2

theorem lowerRaw_chart (s : ℝ) (hs : |s|≤1/10) : chart (lowerRaw s)=(30,2200/23,s) := by
  unfold lowerRaw lowerY
  rw [← flatA1 s (abs_le.mp hs).1 (abs_le.mp hs).2,Homeomorph.symm_apply_apply]
  let t : Time := ⟨paramA1 s,by constructor <;> unfold paramA1 <;> linarith [(abs_le.mp hs).1,(abs_le.mp hs).2]⟩
  change chart (linkMap Figure2Realizations.panelA (sampleLink _ edgeA1 t))=_
  rw [chart_retained _ ⟨sampleLink _ edgeA1 t,by change edgeA1.1.val ≠ 2; decide,rfl⟩]
  exact A1_straight s (abs_le.mp hs).1 (abs_le.mp hs).2

def upperCut : Set R3 := (fun v : Time => upperRaw (BlueSourceBand.height v)) '' interiorTime
def lowerCut : Set R3 := (fun v : Time => lowerRaw (BlueSourceBand.height v)) '' univ

theorem upperCut_chart : chart '' upperCut=cut 200 interiorTime := by
  unfold upperCut cut
  rw [Set.image_image]
  apply congrArg (fun f : Time → R3 => f '' interiorTime)
  funext v
  exact upperRaw_chart _ ((height_small v).trans (by norm_num))

theorem lowerCut_chart : chart '' lowerCut=cut (2200/23) univ := by
  unfold lowerCut cut
  rw [Set.image_image]
  apply congrArg (fun f : Time → R3 => f '' univ)
  funext v
  exact lowerRaw_chart _ ((height_small v).trans (by norm_num))

def physicalBlack : Set R3 := (original 0 \ upperCut) ∪ (leg zeroTime ∪ leg oneTime) ∪ (original 1 \ lowerCut)

theorem physicalBlack_chart : chart '' physicalBlack=standardBlack := by
  unfold physicalBlack standardBlack
  rw [Set.image_union,Set.image_union,Set.image_union,Set.image_diff chart.injective,Set.image_diff chart.injective,
    original_chart,original_chart,upperCut_chart,lowerCut_chart,BlueSeparatedLegs.leg_image,BlueSeparatedLegs.leg_image]

/-- Independent of the actual source radius, this sphere map restores
physical coordinates and fixes every original retained point. -/
def separateSphere : Sphere3 ≃ₜ Sphere3 := extend blueRounded blueChart chart.symm

theorem separate_value (p : R3) : separateSphere (flatSphere (chart p))=blueSphere p := by
  rw [show separateSphere (flatSphere (chart p))=blueSphere (chart.symm (chart p)) from extend_finite _ _ _ _]
  rw [Homeomorph.symm_apply_apply]

theorem separate_retained (p : R3) (hp : p∈other Figure2Realizations.panelA 2) : separateSphere (blueSphere p)=blueSphere p := by
  change separateSphere (flatSphere (chartA p))=blueSphere p
  rw [← chart_retained p hp,separate_value]

theorem separate_image (s : Set R3) : separateSphere '' (flatSphere '' (chart '' s))=blueSphere '' s := by
  rw [Set.image_image,Set.image_image]
  apply congrArg (fun f : R3 → Sphere3 => f '' s)
  funext p
  exact separate_value p

theorem separate_black : separateSphere '' (flatSphere '' standardBlack)=blueSphere '' physicalBlack := by
  rw [← physicalBlack_chart,separate_image]

theorem separate_red : separateSphere '' (flatSphere '' trace 2)=blueSphere '' original 2 := by
  rw [← original_chart,separate_image]

#print axioms original_chart
#print axioms upperRaw_chart
#print axioms lowerRaw_chart
#print axioms upperCut_chart
#print axioms lowerCut_chart
#print axioms physicalBlack_chart
#print axioms separate_retained
#print axioms separate_black
#print axioms separate_red
end KnotGeometry.BlueSeparatedCore
