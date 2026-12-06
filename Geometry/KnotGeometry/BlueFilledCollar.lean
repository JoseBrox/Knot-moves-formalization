import KnotGeometry.FilledTubeCollar
import KnotGeometry.BlueEnlargedUpper
import KnotGeometry.BlueDetourArc

/-! Exact annular coordinates in an actual filled tube, then specialize
to the preferred upper tube of A. The entire attached meridian disk
lies in the interior of a genuine enlarged closed solid torus, disjoint
from every retained closed tube. The annular formula is on the physical
source, not on an abstract replacement. -/
noncomputable section
namespace KnotGeometry.FilledCollarCoordinates
open Set FramedTubes LocalTubeCancellation CoreTubeFilling FilledTubeCollar
open scoped Topology
set_option maxHeartbeats 6000000

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (Q : FramedTubes X Unit) (r : ℝ) (hr : 0<r) (hr' : r<1)

def annularPoint (x : CoreTubeFilling.E r hr hr') : Exterior (source Q r hr hr') :=
  ⟨Q.tube () x.val,by
    intro h
    obtain ⟨z,hz,he⟩ := (nested_removed_iff Q (coreTube r hr hr') (inside r hr hr') _).mp h
    exact x.property ((Q.injective_tube () he) ▸ hz)⟩

theorem model_annular (x : CoreTubeFilling.E r hr hr') :
    model Q r hr hr' (Quot.mk _ (.inl (annularPoint Q r hr hr' x)))=
      right Q (angularExchange r hr hr' x).val := by
  have he : emptyExterior Q r hr hr' (annularPoint Q r hr hr' x)=
      innerMap Q (coreTube r hr hr') (inside r hr hr') ∅ (fun _ => by simp) x := by
    apply Subtype.ext
    exact DisjointPairFilling.cutEq_val _ _
  have hh : (exteriorJoin Q (coreTube r hr hr') (inside r hr hr') ∅
      (fun _ => by simp) isOpen_empty).symm
      (emptyExterior Q r hr hr' (annularPoint Q r hr hr' x))=
        Quot.mk _ (.inr x) := by
    apply (exteriorJoin Q (coreTube r hr hr') (inside r hr hr') ∅
      (fun _ => by simp) isOpen_empty).injective
    rw [Homeomorph.apply_symm_apply,exteriorJoin_inner]
    exact he
  change (changeGluingBoth (outerAttach Q (∅ : Set X) (fun _ => by simp))
    (innerBoundary (coreTube r hr hr') (inside r hr hr'))
    (outerAttach Q (∅ : Set X) (fun _ => by simp)) swappedAttach
    (Homeomorph.refl (Outer Q (∅ : Set X))) (coreFilled r hr hr')
    (Equiv.refl Boundary) (fun _ => rfl) (outer_seam r hr hr'))
      (NestedGluing.assoc (outerAttach Q (∅ : Set X) (fun _ => by simp))
        (innerAttach (coreTube r hr hr') (inside r hr hr'))
        (coreTube r hr hr').surgeryAttach pieceInclusion
        (Quot.mk _ (.inl ((exteriorJoin Q (coreTube r hr hr') (inside r hr hr') ∅
          (fun _ => by simp) isOpen_empty).symm
          (emptyExterior Q r hr hr' (annularPoint Q r hr hr' x))))))=_
  rw [hh]
  rfl

theorem collar_annular (x : CoreTubeFilling.E r hr hr') :
    (collar Q r hr hr').tube () (angularExchange r hr hr' x).val =
      Quot.mk _ (.inl (annularPoint Q r hr hr' x)) := by
  apply (model Q r hr hr').injective
  rw [model_collar,model_annular]

theorem collar_avoids (x : Exterior Q) (hx : ∀ t,Q.tube () t≠x.val) (u : Torus) :
    (collar Q r hr hr').tube () u≠Quot.mk _ (.inl (exteriorPoint Q r hr hr' x)) := by
  intro h
  have he := congrArg (model Q r hr hr') h
  rw [model_collar,model_exterior] at he
  obtain ⟨b,hb,_⟩ := DetourDisk.cross_exact
    (outerAttach Q (∅ : Set X) (fun _ => by simp)) swappedAttach
    (left_attach_injective Q) right_attach_injective he.symm
  exact hx (fillingInclusion b) (congrArg Subtype.val hb)

variable {P : FramedTubes X Unit} (h : source Q r hr hr'=P)

def collarAt : FramedTubes (Filled P) Unit := by
  subst P
  exact collar Q r hr hr'

def exteriorAt (x : Exterior Q) : Exterior P := by
  subst P
  exact exteriorPoint Q r hr hr' x

theorem exteriorAt_val (x : Exterior Q) : (exteriorAt Q r hr hr' h x).val=x.val := by
  subst P
  rfl

def annularAt (x : CoreTubeFilling.E r hr hr') : Exterior P := by
  subst P
  exact annularPoint Q r hr hr' x

theorem annularAt_val (x : CoreTubeFilling.E r hr hr') :
    (annularAt Q r hr hr' h x).val=Q.tube () x.val := by
  subst P
  rfl

theorem collarAt_filler (t : Torus) :
    (collarAt Q r hr hr' h).tube () (coreMap r hr hr' t)=
      Quot.mk _ (.inr (⟨(),t⟩ : Piece Unit)) := by
  subst P
  exact collar_filler Q r hr hr' t

theorem collarAt_annular (x : CoreTubeFilling.E r hr hr') :
    (collarAt Q r hr hr' h).tube () (angularExchange r hr hr' x).val=
      Quot.mk _ (.inl (annularAt Q r hr hr' h x)) := by
  subst P
  exact collar_annular Q r hr hr' x

theorem collarAt_avoids (x : Exterior Q) (hx : ∀ t,Q.tube () t≠x.val) (u : Torus) :
    (collarAt Q r hr hr' h).tube () u≠Quot.mk _ (.inl (exteriorAt Q r hr hr' h x)) := by
  subst P
  exact collar_avoids Q r hr hr' x hx u

#print axioms model_annular
#print axioms collar_annular
#print axioms collar_avoids
#print axioms exteriorAt_val
#print axioms annularAt_val
#print axioms collarAt_filler
#print axioms collarAt_annular
#print axioms collarAt_avoids

end KnotGeometry.FilledCollarCoordinates

namespace KnotGeometry.BlueFilledCollar
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open BlueEnlargedUpper BlueActualDetour BluePreferredSystem
open BlueRoundCoordinates BlueReferenceSystem
open FilledCollarCoordinates CoreTubeFilling
open scoped Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

variable (A : Enlarged)

theorem source_eq : FilledTubeCollar.source (bigUpper A) (1/2) (by norm_num) (by norm_num)
    =upper A.D := nested_eq A

def actualCollar : FramedTubes (Filled (upper A.D)) Unit :=
  collarAt (bigUpper A) (1/2) (by norm_num) (by norm_num) (source_eq A)

theorem actualCollar_filler (t : Torus) :
    (actualCollar A).tube () (halfMap t)=Quot.mk _ (.inr (⟨(),t⟩ : Piece Unit)) :=
  collarAt_filler (bigUpper A) (1/2) (by norm_num) (by norm_num) (source_eq A) t

theorem actualCollar_closedEmbedding : Topology.IsClosedEmbedding ((actualCollar A).tube ()) := by
  letI : T2Space (Filled (upper A.D)) := ClosedSeam.filling_hausdorff (upper A.D)
  exact ((actualCollar A).continuous_tube ()).isClosedEmbedding ((actualCollar A).injective_tube ())

def meridianNeighborhood : Set (Filled (upper A.D)) := (actualCollar A).tube () '' tubeInterior

theorem meridianNeighborhood_open : IsOpen (meridianNeighborhood A) :=
  (actualCollar A).interior_open ()

theorem meridian_inside (z : Disk) :
    DetourDisk.diskClass (upper A.D) (-1) z∈meridianNeighborhood A := by
  refine ⟨halfMap (z,-1),?_,actualCollar_filler A (z,-1)⟩
  exact big_inside () (z,-1)

theorem big_avoids (i : Components) (hi : i≠(.inr 0 : Components)) (t u : Torus) :
    (bigUpper A).tube () t≠(actual A.D).tube i u := by
  cases i with
  | inl i =>
    cases i
    exact big_avoids_blue A t u
  | inr i =>
    exact big_avoids_other A i (fun h => hi (congrArg Sum.inr h)) t u

def bigExterior (i : Components) (hi : i≠(.inr 0 : Components)) (t : Torus) :
    Exterior (bigUpper A) :=
  ⟨(actual A.D).tube i t,by
    intro h
    obtain ⟨j,u,_,he⟩ := (mem_removed _ _).mp h
    cases j
    exact big_avoids A i hi u t he⟩

theorem retained_exterior_eq (i : Components) (hi : i≠(.inr 0 : Components)) (t : Torus) :
    exteriorAt (bigUpper A) (1/2) (by norm_num) (by norm_num) (source_eq A)
      (bigExterior A i hi t)=retainedExterior A.D i hi t := by
  apply Subtype.ext
  exact exteriorAt_val (bigUpper A) (1/2) (by norm_num) (by norm_num) (source_eq A)
    (bigExterior A i hi t)

theorem actualCollar_avoids (i : Components) (hi : i≠(.inr 0 : Components)) (t u : Torus) :
    (actualCollar A).tube () u≠retainedClass A.D i hi t := by
  have h := collarAt_avoids (bigUpper A) (1/2) (by norm_num) (by norm_num) (source_eq A)
    (bigExterior A i hi t) (fun v => big_avoids A i hi v t) u
  rw [retained_exterior_eq A i hi t] at h
  exact h

theorem actualCollar_seam (v : Time) :
    (actualCollar A).tube () (halfMap (asDisk (longitude A.D v),-1))=
      DetourDisk.outsideClass (upper A.D) (longitude A.D) (-1) (detourBand A.D) (zeroTime,v) := by
  rw [actualCollar_filler]
  exact (DetourDisk.shared_side (upper A.D) (longitude A.D) (-1) (detourBand A.D) v).symm

def radialDisk (a : ℝ) (ha : 0≤a) (ha' : a≤1) : Disk :=
  diskOf (a • (-1 : Circle).val) (by
    rw [norm_smul,Real.norm_of_nonneg ha,circleNorm,mul_one]
    exact ha')

theorem radialDisk_norm (a : ℝ) (ha : 0≤a) (ha' : a≤1) :
    ‖(radialDisk a ha ha').val‖=a := by
  change ‖a • (-1 : Circle).val‖=a
  rw [norm_smul,Real.norm_of_nonneg ha,circleNorm,mul_one]

def radialExterior (a : ℝ) (ha : 1/2≤a) (ha' : a≤1) (w : Circle) :
    CoreTubeFilling.E (1/2) (by norm_num) (by norm_num) :=
  ⟨(radialDisk a (by linarith) ha',w),by
    rw [core_removed]
    change ¬ ‖(radialDisk a (by linarith) ha').val‖<1/2
    rw [radialDisk_norm]
    exact not_lt_of_ge ha⟩

theorem radial_coordinates (a : ℝ) (ha : 1/2≤a) (ha' : a≤1) (w : Circle) :
    let x := radialExterior a ha ha' w
    (angularExchange (1/2) (by norm_num) (by norm_num) x).val.1.val=a • w.val ∧
    (angularExchange (1/2) (by norm_num) (by norm_num) x).val.2=(-1 : Circle) := by
  dsimp only
  constructor
  · rw [(exchange_coordinates (1/2) (by norm_num) (by norm_num) _).1]
    change ‖(radialDisk a (by linarith) ha').val‖ • w.val=a • w.val
    rw [radialDisk_norm]
  · rw [(exchange_coordinates (1/2) (by norm_num) (by norm_num) _).2]
    unfold exteriorUnit
    exact unit_scaled_circle a (by linarith) (-1) _

theorem actualCollar_annular (x : CoreTubeFilling.E (1/2) (by norm_num) (by norm_num)) :
    (actualCollar A).tube () (angularExchange (1/2) (by norm_num) (by norm_num) x).val =
      Quot.mk _ (.inl (annularAt (bigUpper A) (1/2) (by norm_num) (by norm_num) (source_eq A) x)) :=
  collarAt_annular (bigUpper A) (1/2) (by norm_num) (by norm_num) (source_eq A) x

theorem big_fixed (z : Disk) (v : Time) :
    (bigUpper A).tube () (z,longitude A.D v)=
      blueSphere (MiterTube.tube BlueParallelBand.frames (2*A.D.ρ) (z,longitude A.D v)) := by
  change (normalized (system A.D.R A.big A.cap_big) A.D.n).tube (.inr 0) _=_
  unfold longitude
  rw [BlueParallelBand.longitude_value,normalized_fixed _ _ _ _
    (BlueParallelBand.longitudeArc_bounds _).1 (Or.inl (BlueParallelBand.longitudeArc_bounds _).2)]
  change blueSphere (A.big.tube 0 _)=_
  rw [A.reference_big]
  rfl

theorem physical_radial (a : ℝ) (ha : 1/2≤a) (ha' : a≤1) (v : Time) :
    (bigUpper A).tube () (radialDisk a (by linarith) ha',longitude A.D v)=
      blueSphere (20+20*BlueParallelBand.timeValue A.D.ρ v,
        200-2*A.D.ρ*a,-1+2*BlueParallelBand.timeValue A.D.ρ v) := by
  rw [big_fixed]
  unfold longitude BlueParallelBand.longitude MiterTube.tube
  rw [Homeomorph.symm_apply_apply,BlueParallelBand.section_coords]
  have h : (radialDisk a (by linarith) ha').val = a • (-1 : ℂ) := rfl
  rw [h]
  congr 1
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · simp [Complex.smul_re] <;> ring
    · simp [Complex.smul_im,BlueParallelBand.topTime] <;> ring

#print axioms source_eq
#print axioms actualCollar
#print axioms actualCollar_filler
#print axioms actualCollar_closedEmbedding
#print axioms meridianNeighborhood_open
#print axioms meridian_inside
#print axioms actualCollar_avoids
#print axioms actualCollar_seam
#print axioms radial_coordinates
#print axioms actualCollar_annular
#print axioms physical_radial
end KnotGeometry.BlueFilledCollar
