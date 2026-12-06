import KnotGeometry.BlueBandAvoidance
import KnotGeometry.BluePreferredSystem
import KnotGeometry.DetourDisk

/-! Assemble the actual intrinsic A system and the band–meridian
surface at the same sufficiently small radius. No unrelated reference
tube or numerical framing is substituted. The lower attaching arc
is kept as a marked subset of the actual lower core. -/
noncomputable section
namespace KnotGeometry.BlueActualDetour
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open IntrinsicFraming BlueReferenceSystem BluePreferredSystem
open BlueRoundCoordinates SphericalRedTube Figure2Realizations
open MiterTube (tube)
open scoped Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

abbrev Rect := BlueSourceBand.BandParameter

theorem raw_coefficients (R : Radii) (ρ : ℝ) (Q : FramedTubes R3 (Fin 3))
    (hρ : 0<ρ) (hq : ∀ i t,Q.tube i t=MiterTube.tube (frames i) ρ t)
    (hQ : ∀ i t,‖(blueSphere (Q.tube i t)).val.1‖<R.r) :
    ∀ i : Components,∃ k : ℤ,HasCoefficient (single (system R Q hQ) i) k := by
  let L := system R Q hQ
  intro i
  cases i with
  | inl i =>
    cases i
    refine ⟨0,?_⟩
    have he : single L (.inl ())=productTube R := by
      apply tubes_eq_of_map
      rfl
    rw [he]
    exact BlueZeroFilling.zero_preferred R
  | inr i =>
    have he : Q.tube i=tube (frames i) ρ := funext (hq i)
    have hi : Function.Injective (tube (frames i) ρ) := by
      rw [← he]
      exact Q.injective_tube i
    have ho : IsOpen (tube (frames i) ρ '' tubeInterior) := by
      rw [← he]
      exact Q.interior_open i
    have hf : HorizontalMeridian.Flat (frames i) (testEdge i) := by
      obtain ⟨a,b,c⟩ := horizontal_real i
      exact ⟨a,b,c⟩
    have hp := LinkReferenceTubes.polygon_injective idx panelA_realized.good i
    obtain ⟨k,hk⟩ := PolygonPreferredFraming.reference_coefficient blueChart (frames i)
      ρ hi ho (testEdge i) hf hp hρ
    refine ⟨k,?_⟩
    have ht : single L (.inr i)=PolygonPreferredFraming.referenceTube blueChart
        (frames i) ρ hi ho := by
      apply tubes_eq_of_map
      funext u t
      change blueSphere (Q.tube i t)=blueSphere (tube (frames i) ρ t)
      rw [he]
    rwa [ht]

theorem coefficients_at (R : Radii) (ρ : ℝ) (Q : FramedTubes R3 (Fin 3))
    (hρ : 0<ρ) (hq : ∀ i t,Q.tube i t=MiterTube.tube (frames i) ρ t)
    (hQ : ∀ i t,‖(blueSphere (Q.tube i t)).val.1‖<R.r) :
    ∃ n : Components → ℤ, ∀ i,HasCoefficient
      (single (normalized (system R Q hQ) n) i) (coefficients i) := by
  classical
  choose k hk using raw_coefficients R ρ Q hρ hq hQ
  let n : Components → ℤ := fun i => coefficients i-k i
  refine ⟨n,?_⟩
  intro i
  have h := normalized_coefficient (system R Q hQ) n i (k i) (hk i)
  have he : k i+n i=coefficients i := by dsimp [n]; omega
  rwa [he] at h

structure Data where
  R : Radii
  ρ : ℝ
  Q : FramedTubes R3 (Fin 3)
  positive : 0<ρ
  small : ρ≤1
  reference : ∀ i t,Q.tube i t=MiterTube.tube (frames i) ρ t
  cap : ∀ i t,‖(blueSphere (Q.tube i t)).val.1‖<R.r
  band_cap : ∀ p : Rect,‖(blueSphere (BlueParallelBand.band ρ p)).val.1‖<R.r
  upper_avoid : ∀ j : Edge BlueParallelBand.P.n,j≠BlueParallelBand.edge → ∀ p z t,
    BlueParallelBand.band ρ p≠MiterTube.spatial BlueParallelBand.frames ρ z (sample j t)
  lower_avoid : ∀ j : Edge (BlueReferenceSystem.P 1).n,j≠BlueBandAvoidance.lowerEdge → ∀ p z t,
    BlueParallelBand.band ρ p≠MiterTube.spatial (frames 1) ρ z (sample j t)
  red_avoid : ∀ p t,BlueParallelBand.band ρ p≠MiterTube.tube (frames 2) ρ t
  n : Components → ℤ
  coefficient : ∀ i,HasCoefficient (single (normalized (system R Q cap) n) i) (coefficients i)

theorem data_exists : Nonempty Data := by
  classical
  obtain ⟨R,hR,hBand⟩ := BlueBandAvoidance.cap_with_band
  obtain ⟨d,hd,hd',havoid⟩ := BlueBandAvoidance.all_edge_bounds
  obtain ⟨b,hb,hbnd⟩ := BlueBandAvoidance.band_cap_bound R hBand
  obtain ⟨e,he,hs⟩ := LinkReferenceTubes.system_radius idx idx_injective
    panelA_realized.good goodFrames
  let O : Set R3 := {p | ‖(blueSphere p).val.1‖<R.r}
  have ho : IsOpen O := isOpen_lt ((continuous_fst.comp
    (continuous_subtype_val.comp blueSphere_continuous)).norm) continuous_const
  choose f hf hfit using LinkReferenceTubes.open_bound idx goodFrames O ho hR
  obtain ⟨a,ha,haa⟩ := LinkReferenceTubes.finite_radius f hf
  let ρ := min d (min b (min e a))
  have hρ : 0<ρ := lt_min hd (lt_min hb (lt_min he ha))
  have hρd : ρ≤d := min_le_left _ _
  have hρb : ρ≤b := (min_le_right _ _).trans (min_le_left _ _)
  have hρe : ρ≤e := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρa : ρ≤a := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hindividual,hpair⟩ := hs ρ hρ hρe
  let Q : FramedTubes R3 (Fin 3) :=
    {tube := fun i => LinkReferenceTubes.eval idx goodFrames i ρ
     continuous_tube := fun i => MiterTube.tube_continuous _ _
     injective_tube := fun i => (hindividual i).1
     component_of_eq := fun {i j t u} h => hpair i j t u h
     interior_open := fun i => (hindividual i).2}
  have hq : ∀ i t,Q.tube i t=MiterTube.tube (frames i) ρ t := fun _ _ => rfl
  have hQ : ∀ i t,‖(blueSphere (Q.tube i t)).val.1‖<R.r :=
    fun i t => hfit i ρ hρ (hρa.trans (haa i)) t
  obtain ⟨n,hn⟩ := coefficients_at R ρ Q hρ hq hQ
  obtain ⟨hu,hl,hr⟩ := havoid ρ hρ hρd
  exact ⟨⟨R,ρ,Q,hρ,hρd.trans hd',hq,hQ,hbnd ρ hρ hρb,hu,hl,hr,n,hn⟩⟩

variable (D : Data)

def reference : FramedTubes Sphere3 Components := system D.R D.Q D.cap
def actual : FramedTubes Sphere3 Components := normalized (reference D) D.n

def upper : FramedTubes Sphere3 Unit := single (actual D) (.inr 0)
def longitude (v : Time) : Circle := BlueParallelBand.longitude (BlueParallelBand.topTime D.ρ v)

theorem upper_coefficient : HasCoefficient (upper D) 0 :=
  D.coefficient (.inr 0)

theorem upper_fixed (z : Disk) (v : Time) :
    (upper D).tube () (z,longitude D v)=
      (reference D).tube (.inr 0) (z,longitude D v) := by
  unfold longitude
  rw [BlueParallelBand.longitude_value]
  exact normalized_fixed (reference D) D.n (.inr 0) _
    (BlueParallelBand.longitudeArc_bounds _).1
    (Or.inl (BlueParallelBand.longitudeArc_bounds _).2) z

def physicalBand (p : Rect) : Sphere3 := blueSphere (BlueParallelBand.band D.ρ p)

theorem band_upper (v : Time) :
    physicalBand D (zeroTime,v)=(upper D).tube () (asDisk (-1),longitude D v) := by
  rw [upper_fixed]
  change blueSphere (BlueParallelBand.band D.ρ (zeroTime,v))=
    blueSphere (D.Q.tube 0 (asDisk (-1),longitude D v))
  rw [D.reference]
  exact congrArg blueSphere (BlueParallelBand.upper_tube D.ρ
    ⟨D.positive.le,D.small⟩ v)

theorem upper_exact (p : Rect) (t : Torus)
    (h : physicalBand D p=(upper D).tube () t) :
    p.1=zeroTime ∧ t=(asDisk (-1),longitude D p.2) := by
  let t' := adjust (D.n (.inr 0)) t
  have he : BlueParallelBand.band D.ρ p=MiterTube.tube BlueParallelBand.frames D.ρ t' := by
    apply blueSphere_injective
    change physicalBand D p=blueSphere (MiterTube.tube BlueParallelBand.frames D.ρ t')
    rw [h]
    change blueSphere (D.Q.tube 0 t')=_
    rw [D.reference]
    rfl
  have hi : Function.Injective (MiterTube.tube BlueParallelBand.frames D.ρ) := by
    have hh : D.Q.tube 0=MiterTube.tube BlueParallelBand.frames D.ρ :=
      funext (D.reference 0)
    rw [← hh]
    exact D.Q.injective_tube 0
  have hp := (BlueBandAvoidance.upper_closed_exact D.ρ ⟨D.positive,D.small⟩
    D.upper_avoid hi p t' he).1
  refine ⟨hp,(upper D).injective_tube () ?_⟩
  rw [← h,← band_upper]
  exact congrArg (physicalBand D) (Prod.ext hp rfl)

theorem slice_continuous {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (F : A × B → C) (hF : Continuous F) (a : A) :
    Continuous (fun b => F (a,b)) :=
  hF.comp (continuous_const.prodMk continuous_id)

theorem physicalBand_continuous : Continuous (physicalBand D) := by
  have hb : Continuous (fun p : Rect => BlueParallelBand.band D.ρ p) :=
    slice_continuous (fun x : ℝ × Rect => BlueParallelBand.band x.1 x.2)
      BlueParallelBand.band_continuous_joint D.ρ
  exact blueSphere_continuous.comp hb

def detourBand : DetourDisk.Band (upper D) (longitude D) (-1) where
  map := physicalBand D
  continuous_map := physicalBand_continuous D
  injective_map := by
    intro p q h
    apply BlueParallelBand.band_injective D.ρ
    exact blueSphere_injective h
  tube_exact := upper_exact D
  upper := band_upper D

def detour : DetourDisk.Surface (longitude D) → Filled (upper D) :=
  DetourDisk.actualSurface (upper D) (longitude D) (-1) (detourBand D)

theorem detour_continuous : Continuous (detour D) :=
  DetourDisk.actualSurface_continuous _ _ _ _
theorem detour_injective : Function.Injective (detour D) :=
  DetourDisk.actualSurface_injective _ _ _ _

theorem band_avoids_blue (p : Rect) (t : Torus) :
    physicalBand D p≠(actual D).tube (.inl ()) t := by
  intro h
  have hh : (actual D).tube (.inl ()) t=(productTube D.R).tube ()
      (adjust (D.n (.inl ())) t) := rfl
  have he := blue_closed_first_ge D.R (adjust (D.n (.inl ())) t)
  rw [← hh,← h] at he
  exact (not_le_of_gt (D.band_cap p)) he

theorem band_avoids_red (p : Rect) (t : Torus) :
    physicalBand D p≠(actual D).tube (.inr 2) t := by
  intro h
  have he := blueSphere_injective h
  change BlueParallelBand.band D.ρ p=D.Q.tube 2 (adjust (D.n (.inr 2)) t) at he
  rw [D.reference] at he
  exact D.red_avoid p _ he

def retainedExterior (i : Components) (hi : i≠(.inr 0 : Components)) (t : Torus) :
    Exterior (upper D) :=
  ⟨(actual D).tube i t,by
    intro h
    obtain ⟨j,u,hu,he⟩ := (mem_removed _ _).mp h
    cases j
    change (actual D).tube (.inr 0) u=(actual D).tube i t at he
    exact hi ((actual D).component_of_eq he).symm⟩

theorem retained_closed_avoid (i : Components) (hi : i≠(.inr 0 : Components))
    (t u : Torus) :
    (upper D).tube () u≠(retainedExterior D i hi t).val := by
  intro h
  change (actual D).tube (.inr 0) u=(actual D).tube i t at h
  exact hi ((actual D).component_of_eq h).symm

def retainedClass (i : Components) (hi : i≠(.inr 0 : Components)) (t : Torus) :
    Filled (upper D) :=
  Quot.mk _ (.inl (retainedExterior D i hi t))

theorem detour_avoids_blue (t : Torus) :
    retainedClass D (.inl ()) (by decide) t∉range (detour D) := by
  intro h
  have he := (DetourDisk.exterior_intersection (upper D) (longitude D) (-1) (detourBand D)
    (retainedExterior D (.inl ()) (by decide) t)
    (fun u => retained_closed_avoid D _ _ t u)).mp h
  obtain ⟨p,hp⟩ := he
  exact band_avoids_blue D p t hp

theorem detour_avoids_red (t : Torus) :
    retainedClass D (.inr 2) (by decide) t∉range (detour D) := by
  intro h
  have he := (DetourDisk.exterior_intersection (upper D) (longitude D) (-1) (detourBand D)
    (retainedExterior D (.inr 2) (by decide) t)
    (fun u => retained_closed_avoid D _ _ t u)).mp h
  obtain ⟨p,hp⟩ := he
  exact band_avoids_red D p t hp

theorem lower_core_value (w : Circle) :
    (actual D).tube (.inr 1) (zeroDisk,w)=
      blueSphere (polygonMap (BlueReferenceSystem.P 1)
        ((domainHomeo (BlueReferenceSystem.P 1).n).symm w)) := by
  unfold actual
  rw [normalized_core]
  change blueSphere (D.Q.tube 1 (zeroDisk,w))=_
  rw [D.reference,MiterTube.tube_core]

/-- Exactly the actual attaching interval of the lower component is
on the detour surface. There is no unintended meeting inside the
attached filling disk or on either of the other retained components. -/
theorem detour_lower_core (w : Circle) :
    retainedClass D (.inr 1) (by decide) (zeroDisk,w)∈range (detour D) ↔
      ∃ v : Time,w=domainHomeo (BlueReferenceSystem.P 1).n
        (sample BlueBandAvoidance.lowerEdge (BlueSourceBand.lowerTime v)) := by
  rw [show retainedClass D (.inr 1) (by decide) (zeroDisk,w)=
      Quot.mk (KnotGeometry.Seam (upper D).surgeryAttach pieceInclusion)
        (.inl (retainedExterior D (.inr 1) (by decide) (zeroDisk,w))) from rfl]
  change _ ∈ range (DetourDisk.actualSurface (upper D) (longitude D) (-1) (detourBand D)) ↔ _
  rw [DetourDisk.exterior_intersection _ _ _ _
    (retainedExterior D (.inr 1) (by decide) (zeroDisk,w))
    (fun u => retained_closed_avoid D _ _ _ u)]
  constructor
  · rintro ⟨p,hp⟩
    change physicalBand D p=(actual D).tube (.inr 1) (zeroDisk,w) at hp
    rw [lower_core_value] at hp
    obtain ⟨_,hq⟩ := BlueBandAvoidance.lower_core_exact D.ρ ⟨D.positive,D.small⟩
      p _ (blueSphere_injective hp)
    refine ⟨p.2,?_⟩
    rw [← hq,Homeomorph.apply_symm_apply]
  · rintro ⟨v,rfl⟩
    refine ⟨(oneTime,v),?_⟩
    change physicalBand D (oneTime,v)=(actual D).tube (.inr 1) (zeroDisk,_)
    rw [lower_core_value,Homeomorph.symm_apply_apply]
    apply congrArg blueSphere
    rw [BlueParallelBand.lower_side,BlueSourceBand.band_lower]
    rfl

#print axioms raw_coefficients
#print axioms coefficients_at
#print axioms data_exists
#print axioms upper_coefficient
#print axioms upper_fixed
#print axioms band_upper
#print axioms upper_exact
#print axioms detourBand
#print axioms detour_continuous
#print axioms detour_injective
#print axioms detour_avoids_blue
#print axioms detour_avoids_red
#print axioms detour_lower_core
end KnotGeometry.BlueActualDetour
