import KnotGeometry.BlueActualDetour
import KnotGeometry.BlueMeridianChart
import KnotGeometry.DetourArc
import KnotGeometry.ClosedSeam

/-! The actual A detour rectangle and its relative arc motion in the
ordinary preferred-upper filling. The lower attaching arc moves across
the actual band and attached filling meridian, avoiding the entire
retained blue and red tubes. At positive time the interior misses the
whole original lower core. This is a relative isotopy of arcs; an
ambient bicollar and framing transport are still needed for a handle
slide of the full framed link. -/
noncomputable section
namespace KnotGeometry.BlueDetourArc
open Set PolygonCycle FramedTubes FramingCoordinates
open BlueActualDetour BluePreferredSystem
open BlueRoundCoordinates PolygonRealization
open scoped Topology
set_option maxHeartbeats 6000000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

variable (D : Data)

def coordinates : DetourDisk.Surface (longitude D) ≃ₜ Rect :=
  BlueMeridianChart.rectangle D.ρ

def disk : Rect → Filled (upper D) := detour D ∘ (coordinates D).symm

theorem disk_continuous : Continuous (disk D) :=
  (detour_continuous D).comp (coordinates D).symm.continuous

theorem disk_injective : Function.Injective (disk D) :=
  (detour_injective D).comp (coordinates D).symm.injective

theorem disk_closedEmbedding : Topology.IsClosedEmbedding (disk D) := by
  letI : T2Space (Filled (upper D)) := ClosedSeam.filling_hausdorff (upper D)
  exact (disk_continuous D).isClosedEmbedding (disk_injective D)

theorem disk_range : range (disk D)=range (detour D) := by
  unfold disk
  rw [Set.range_comp,(coordinates D).symm.surjective.range_eq,Set.image_univ]

def lowerLongitude (v : Time) : Circle :=
  domainHomeo (BlueReferenceSystem.P 1).n
    (sample BlueBandAvoidance.lowerEdge (BlueSourceBand.lowerTime v))

theorem lower_band_value (v : Time) :
    physicalBand D (oneTime,v)=(actual D).tube (.inr 1) (zeroDisk,lowerLongitude v) := by
  rw [lower_core_value,lowerLongitude,Homeomorph.symm_apply_apply]
  change blueSphere (BlueParallelBand.band D.ρ (oneTime,v))=_
  rw [BlueParallelBand.lower_side,BlueSourceBand.band_lower]
  rfl

theorem disk_lower (v : Time) :
    disk D (oneTime,v)=retainedClass D (.inr 1) (by decide) (zeroDisk,lowerLongitude v) := by
  have he : (coordinates D).symm (oneTime,v)=Quot.mk _ (.inl (oneTime,v)) := by
    apply (coordinates D).injective
    rw [Homeomorph.apply_symm_apply]
    exact (BlueMeridianChart.rectangle_lower D.ρ v).symm
  change detour D ((coordinates D).symm (oneTime,v))=_
  rw [he]
  change DetourDisk.outsideClass (upper D) (longitude D) (-1) (detourBand D) (oneTime,v)=_
  apply congrArg (fun x : Exterior (upper D) =>
    Quot.mk (KnotGeometry.Seam (upper D).surgeryAttach pieceInclusion) (.inl x))
  apply Subtype.ext
  exact lower_band_value D v

theorem disk_avoids_blue (p : Rect) (t : Torus) :
    disk D p≠retainedClass D (.inl ()) (by decide) t := by
  intro h
  have hm : retainedClass D (.inl ()) (by decide) t∈range (disk D) := ⟨p,h⟩
  rw [disk_range] at hm
  exact detour_avoids_blue D t hm

theorem disk_avoids_red (p : Rect) (t : Torus) :
    disk D p≠retainedClass D (.inr 2) (by decide) t := by
  intro h
  have hm : retainedClass D (.inr 2) (by decide) t∈range (disk D) := ⟨p,h⟩
  rw [disk_range] at hm
  exact detour_avoids_red D t hm

theorem disk_lower_exact (p : Rect) (w : Circle)
    (h : disk D p=retainedClass D (.inr 1) (by decide) (zeroDisk,w)) :
    p.1=oneTime := by
  have hm : retainedClass D (.inr 1) (by decide) (zeroDisk,w)∈range (disk D) := ⟨p,h⟩
  rw [disk_range] at hm
  obtain ⟨v,hv⟩ := (detour_lower_core D w).mp hm
  change w=lowerLongitude v at hv
  rw [hv,← disk_lower] at h
  exact congrArg Prod.fst (disk_injective D h)

def arcMotion (s t : Time) : Filled (upper D) :=
  disk D (DetourArc.motion s t)

theorem arcMotion_joint : Continuous (fun p : Time × Time => arcMotion D p.1 p.2) :=
  (disk_continuous D).comp DetourArc.motion_joint

theorem arcMotion_injective (s : Time) : Function.Injective (arcMotion D s) :=
  (disk_injective D).comp (DetourArc.motion_injective s)

theorem arcMotion_start (t : Time) :
    arcMotion D zeroTime t=retainedClass D (.inr 1) (by decide) (zeroDisk,lowerLongitude t) := by
  unfold arcMotion
  rw [DetourArc.motion_start,disk_lower]

theorem arcMotion_end (t : Time) : arcMotion D oneTime t=disk D (DetourArc.alternate t) := by
  unfold arcMotion
  rw [DetourArc.motion_end]

theorem arcMotion_zero (s : Time) : arcMotion D s zeroTime=arcMotion D zeroTime zeroTime := by
  unfold arcMotion
  rw [DetourArc.motion_zero,DetourArc.motion_start]

theorem arcMotion_one (s : Time) : arcMotion D s oneTime=arcMotion D zeroTime oneTime := by
  unfold arcMotion
  rw [DetourArc.motion_one,DetourArc.motion_start]

theorem arcMotion_avoids_blue (s t : Time) (u : Torus) :
    arcMotion D s t≠retainedClass D (.inl ()) (by decide) u :=
  disk_avoids_blue D _ u

theorem arcMotion_avoids_red (s t : Time) (u : Torus) :
    arcMotion D s t≠retainedClass D (.inr 2) (by decide) u :=
  disk_avoids_red D _ u

theorem arcMotion_avoids_lower (s t : Time) (hs : 0<s.val) (ht : 0<t.val ∧ t.val<1)
    (w : Circle) : arcMotion D s t≠retainedClass D (.inr 1) (by decide) (zeroDisk,w) := by
  intro h
  have he := disk_lower_exact D _ w h
  have he' : (DetourArc.motion s t).1.val=1 := congrArg Subtype.val he
  exact (ne_of_lt (DetourArc.motion_interior s t hs ht)) he'

/-- The actual, intrinsically normalized A source admits the above
relative disk and arc motion. This nonemptiness is not a framed
ambient slide or an identification with panel B. -/
theorem actual_detour_exists :
    ∃ D : Data, Topology.IsClosedEmbedding (disk D) ∧
      Continuous (fun p : Time × Time => arcMotion D p.1 p.2) ∧
      (∀ s,Function.Injective (arcMotion D s)) ∧
      (∀ s t u,arcMotion D s t≠retainedClass D (.inl ()) (by decide) u) ∧
      (∀ s t u,arcMotion D s t≠retainedClass D (.inr 2) (by decide) u) := by
  obtain ⟨D⟩ := data_exists
  exact ⟨D,disk_closedEmbedding D,arcMotion_joint D,arcMotion_injective D,
    arcMotion_avoids_blue D,arcMotion_avoids_red D⟩

#print axioms disk_closedEmbedding
#print axioms disk_range
#print axioms lower_band_value
#print axioms disk_lower
#print axioms disk_avoids_blue
#print axioms disk_avoids_red
#print axioms disk_lower_exact
#print axioms arcMotion_joint
#print axioms arcMotion_injective
#print axioms arcMotion_start
#print axioms arcMotion_end
#print axioms arcMotion_zero
#print axioms arcMotion_one
#print axioms arcMotion_avoids_lower
#print axioms actual_detour_exists
end KnotGeometry.BlueDetourArc
