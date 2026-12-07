import KnotGeometry.SphereAmbientExtension
import KnotGeometry.BlueRecenteredCore
import KnotGeometry.BlueBandPlanarize

/-! Lift the full-band planarization to the ambient sphere and assemble
it with the actual restored band-sum core. The two complementary core
arcs and the red core are preserved; the legs are the exact planar
height graphs in the rounded graph-disk coordinates. -/
noncomputable section
namespace KnotGeometry.BlueBandSphereComparison
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open BlueActualDetour BlueRadialAdmissible BlueRecenteredCore BlueSlideCore
open BlueSlideExterior BlueRoundCoordinates BlueFullRadialLeg BlueBandPlanarize
open BlueUpperParallelTransport BlueRadialBand BlueSeamAffine StraightenedRegions
open BlueReferenceSystem BluePreferredSystem Figure2Realizations
open SphereAmbientExtension PolygonSphereCharacter
open scoped Topology
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

variable (E : Admissible)

def flatSphere (p : R3) : Sphere3 := embed blueRounded p

def planeMove : Sphere3 ≃ₜ Sphere3 := extend blueChart blueRounded (chartA.trans (planarize E.D.ρ))

theorem planeMove_value (p : R3) :
    planeMove E (blueSphere p)=flatSphere (planarize E.D.ρ (chartA p)) :=
  extend_finite _ _ _ p

theorem planeMove_retained (p : R3) (hp : p∈other panelA 2) :
    planeMove E (blueSphere p)=blueSphere p := by
  rw [planeMove_value,planarize_retained E.D.ρ _ ⟨p,hp,rfl⟩]
  rfl

theorem actual_core (i : Fin 3) (w : Circle) :
    (actual E.D).tube (.inr i) (zeroDisk,w)=blueSphere (LinkReferenceTubes.core idx i w) := by
  unfold actual
  rw [normalized_core]
  change blueSphere (E.D.Q.tube i (zeroDisk,w))=_
  rw [E.D.reference,MiterTube.tube_core]
  rfl

theorem planeMove_core (i : Fin 3) (w : Circle) :
    planeMove E ((actual E.D).tube (.inr i) (zeroDisk,w))=(actual E.D).tube (.inr i) (zeroDisk,w) := by
  rw [actual_core]
  apply planeMove_retained
  exact ⟨⟨idx i,(domainHomeo (P i).n).symm w⟩,idx_not_blue i,rfl⟩

def planarLeg (v : Time) (q : ℝ) : Sphere3 := flatSphere (30,200-q,hValue E.D.ρ q v.val 0)

theorem planeMove_leg (v : Time) (q : ℝ) (hq : q∈Icc 0 finishQ) :
    planeMove E (fullLeg E v q)=planarLeg E v q := by
  unfold fullLeg
  rw [planeMove_value,planarize_physical _ _ _ _ hq.1 hq.2]
  rfl

theorem leg_image (v : Time) : planeMove E '' legPart E v=planarLeg E v '' Icc 0 finishQ := by
  unfold legPart
  rw [Set.image_image]
  ext x
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q,hq,(planeMove_leg E v q hq).symm⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q,hq,planeMove_leg E v q hq⟩

theorem upper_fixed : planeMove E '' upperPart E=upperPart E := by
  unfold upperPart
  rw [Set.image_image]
  have he : planeMove E ∘ (fun w : Circle => (upper E.D).tube () (zeroDisk,w)) =
      (fun w : Circle => (upper E.D).tube () (zeroDisk,w)) := by
    funext w
    exact planeMove_core E 0 w
  exact congrArg (fun f : Circle → Sphere3 => f '' _) he

theorem lower_fixed : planeMove E '' lowerPart E=lowerPart E := by
  unfold lowerPart
  rw [Set.image_image]
  have he : planeMove E ∘ (fun w : Circle => (actual E.D).tube (.inr 1) (zeroDisk,w)) =
      (fun w : Circle => (actual E.D).tube (.inr 1) (zeroDisk,w)) := by
    funext w
    exact planeMove_core E 1 w
  exact congrArg (fun f : Circle → Sphere3 => f '' _) he

def ambient : Sphere3 ≃ₜ Sphere3 := (move E.A).trans (planeMove E)

theorem planar_core (R : Restriction E) :
    ambient E '' range (restoredLower E R)=
      (upperPart E ∪ ((planarLeg E zeroTime '' Icc 0 finishQ) ∪
      (planarLeg E oneTime '' Icc 0 finishQ))) ∪ lowerPart E := by
  change (planeMove E ∘ move E.A) '' range (restoredLower E R)=_
  have h : (planeMove E ∘ move E.A) '' range (restoredLower E R) =
      planeMove E '' (move E.A '' range (restoredLower E R)) := (Set.image_image (planeMove E) (move E.A) (range (restoredLower E R))).symm
  rw [h,moved_core_union,Set.image_union,Set.image_union,Set.image_union,
    upper_fixed,lower_fixed,leg_image,leg_image]

theorem red_core_fixed (R : Restriction E) (w : Circle) :
    ambient E ((restoredSlide E R).tube (.inr (.inr ())) (zeroDisk,w))=
      (actual E.D).tube (.inr 2) (zeroDisk,w) := by
  rw [restored_red]
  change planeMove E (move E.A ((actual E.D).tube (.inr 2) (zeroDisk,w)))=_
  rw [fixed_other E.A 2 (by decide),planeMove_core]

#print axioms planeMove_value
#print axioms planeMove_retained
#print axioms actual_core
#print axioms planeMove_core
#print axioms planeMove_leg
#print axioms leg_image
#print axioms upper_fixed
#print axioms lower_fixed
#print axioms planar_core
#print axioms red_core_fixed
end KnotGeometry.BlueBandSphereComparison
