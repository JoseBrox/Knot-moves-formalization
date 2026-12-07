import KnotGeometry.BlueSlideDisk
import KnotGeometry.FramedTubeRestrictionAt

/-! Simultaneous clearance of the actual blue meridian disk by the
whole transported lower and red framed tubes, not merely their cores.
Radial restriction preserves all core parametrizations and the exact
framed filling, leaving the upper and blue tubes unchanged. -/
noncomputable section
namespace KnotGeometry.BlueDiskNeighborhood
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open GraphDisks PanelDisks Figure2Realizations
open BlueActualDetour BlueRadialAdmissible BlueSlideExterior BlueSlideCore BlueSlideDisk
open BlueRoundCoordinates BlueReferenceSystem BluePreferredSystem
open FramedTubeRestrictionAt ExteriorTubePullback
open scoped Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

abbrev Ind := Unit ⊕ (Unit ⊕ BlueSlideExterior.Other)
def upperIndex : Ind := .inl ()
def lowerIndex : Ind := .inr (.inl ())
def blueIndex : Ind := .inr (.inr (.inl ()))
def redIndex : Ind := .inr (.inr (.inr ()))

theorem upper_value (E : Admissible) (R : Restriction E) (t : Torus) :
    (restoredPair E R).tube upperIndex t=(upper E.D).tube () t := rfl

theorem upper_core_value (E : Admissible) (w : Circle) :
    (upper E.D).tube () (zeroDisk,w)=
      blueSphere (polygonMap (BlueReferenceSystem.P 0) ((domainHomeo _).symm w)) := by
  change (actual E.D).tube (.inr 0) (zeroDisk,w)=_
  unfold actual
  rw [normalized_core]
  change blueSphere (E.D.Q.tube 0 (zeroDisk,w))=_
  rw [E.D.reference,MiterTube.tube_core]

theorem upper_disk (E : Admissible) (w : Circle) :
    (upper E.D).tube () (zeroDisk,w)∈blueDisk ↔
      w=BlueParallelBand.longitude middleTime := by
  rw [upper_core_value,in_blueDisk]
  constructor
  · intro h
    obtain ⟨j,t,_,ht⟩ := halfOpen ((domainHomeo (BlueReferenceSystem.P 0).n).symm w)
    rw [ht] at h
    obtain ⟨hj,hv⟩ := upper_sample_disk j t h
    subst j
    have he : t=middleTime := Subtype.ext hv
    unfold BlueParallelBand.longitude
    rw [← he,← ht,Homeomorph.apply_symm_apply]
  · intro h
    rw [h]
    unfold BlueParallelBand.longitude
    rw [Homeomorph.symm_apply_apply]
    apply (panelA_intersections ⟨idx 0,BlueParallelBand.edge⟩ (idx_not_blue 0) middleTime).mpr
    change ∃ r∈expectedA 0 BlueParallelBand.edge.val,middleTime.val=(r:ℝ)
    refine ⟨1/2,?_,?_⟩
    · norm_num [expectedA,BlueParallelBand.edge]
    · norm_num [middleTime]

theorem disk_closed : IsClosed blueDisk := blueDisk_compact.isClosed

/-- The tube system after two genuine radial restrictions. Its upper
and blue parametrizations, and every core parametrization, are the
ones of the actual restored band-sum presentation. -/
structure ClearSystem (E : Admissible) (R : Restriction E) where
  L : FramedTubes Sphere3 Ind
  lower_clear : ∀ t : Torus,L.tube lowerIndex t∉blueDisk
  red_clear : ∀ t : Torus,L.tube redIndex t∉blueDisk
  upper_exact : ∀ t : Torus,L.tube upperIndex t=(upper E.D).tube () t
  blue_exact : ∀ t : Torus,L.tube blueIndex t=(actual E.D).tube (.inl ()) t
  core_exact : ∀ j (w : Circle),L.tube j (zeroDisk,w)=(restoredPair E R).tube j (zeroDisk,w)
  filling : Filled (actual E.D) ≃ₜ Filled L

theorem clear_system (E : Admissible) (R : Restriction E)
    (hl : ∀ w,restoredLower E R w∉blueDisk)
    (hd : ∀ w,(restoredSlide E R).tube (.inr (.inr ())) (zeroDisk,w)∉blueDisk) :
    Nonempty (ClearSystem E R) := by
  let P := restoredPair E R
  obtain ⟨a,ha,ha',hA⟩ := restrict_core (P.tube lowerIndex) (P.continuous_tube lowerIndex)
    blueDiskᶜ disk_closed.isOpen_compl hl
  let Q := restrictAt P lowerIndex a ha ha'
  have hQ (w : Circle) : Q.tube redIndex (zeroDisk,w)∈blueDiskᶜ := by
    change (restrictAt P lowerIndex a ha ha').tube redIndex (zeroDisk,w)∉blueDisk
    rw [core]
    exact hd w
  obtain ⟨b,hb,hb',hB⟩ := restrict_core (Q.tube redIndex) (Q.continuous_tube redIndex)
    blueDiskᶜ disk_closed.isOpen_compl hQ
  let L := restrictAt Q redIndex b hb hb'
  refine ⟨⟨L,?_,?_,?_,?_,?_,?_⟩⟩
  · intro t
    change (restrictAt Q redIndex b hb hb').tube lowerIndex t∉blueDisk
    rw [other _ _ _ _ _ _ (by decide : lowerIndex≠redIndex)]
    change (restrictAt P lowerIndex a ha ha').tube lowerIndex t∉blueDisk
    rw [chosen]
    exact hA t
  · intro t
    change (restrictAt Q redIndex b hb hb').tube redIndex t∉blueDisk
    rw [chosen]
    exact hB t
  · intro t
    change (restrictAt Q redIndex b hb hb').tube upperIndex t=_
    rw [other _ _ _ _ _ _ (by decide : upperIndex≠redIndex)]
    change (restrictAt P lowerIndex a ha ha').tube upperIndex t=_
    rw [other _ _ _ _ _ _ (by decide : upperIndex≠lowerIndex)]
    rfl
  · intro t
    change (restrictAt Q redIndex b hb hb').tube blueIndex t=_
    rw [other _ _ _ _ _ _ (by decide : blueIndex≠redIndex)]
    change (restrictAt P lowerIndex a ha ha').tube blueIndex t=_
    rw [other _ _ _ _ _ _ (by decide : blueIndex≠lowerIndex)]
    exact restored_blue E R t
  · intro j w
    change (restrictAt Q redIndex b hb hb').tube j (zeroDisk,w)=_
    rw [core]
    exact core P lowerIndex a ha ha' j w
  · exact (actualBandSumFilling E R).trans
      ((filling P lowerIndex a ha ha').symm.trans (filling Q redIndex b hb hb').symm)

theorem clear_exists : ∃ (E : Admissible) (R : Restriction E), Nonempty (ClearSystem E R) := by
  obtain ⟨E,R,hl,hr⟩ := disk_clear_exists
  exact ⟨E,R,clear_system E R hl hr⟩

theorem clear_upper_puncture (E : Admissible) (R : Restriction E) (C : ClearSystem E R) (w : Circle) :
    C.L.tube upperIndex (zeroDisk,w)∈blueDisk ↔ w=BlueParallelBand.longitude middleTime := by
  rw [C.upper_exact,upper_disk]

#print axioms upper_core_value
#print axioms upper_disk
#print axioms disk_closed
#print axioms clear_system
#print axioms clear_exists
#print axioms clear_upper_puncture
end KnotGeometry.BlueDiskNeighborhood
