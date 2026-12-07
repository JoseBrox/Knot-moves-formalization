import KnotGeometry.BlueActualCancellation
import KnotGeometry.ZeroSurgerySlideFraming

/-! Retain the actual radial restrictions used for disk clearance,
so intrinsic framing can be transported through cancellation. -/
noncomputable section
namespace KnotGeometry.BlueSurvivorFraming
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open GraphDisks PanelDisks Figure2Realizations
open BlueActualDetour BlueRadialAdmissible BlueSlideExterior BlueSlideCore BlueSlideDisk
open BlueReferenceSystem BluePreferredSystem BlueDiskNeighborhood
open FramedTubeRestrictionAt ExteriorTubePullback IntrinsicFraming IntrinsicLongitude GlobalFraming
open CoreTubeFilling
open scoped Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

theorem clear_system_exact (E : Admissible) (R : Restriction E)
    (hl : ∀ w,restoredLower E R w∉blueDisk)
    (hd : ∀ w,(restoredSlide E R).tube (.inr (.inr ())) (zeroDisk,w)∉blueDisk) :
    ∃ (a : ℝ) (ha : 0<a) (ha' : a<1) (b : ℝ) (hb : 0<b) (hb' : b<1)
      (C : ClearSystem E R), C.L=restrictAt (restrictAt (restoredPair E R) lowerIndex a ha ha') redIndex b hb hb' := by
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
  refine ⟨a,ha,ha',b,hb,hb',⟨L,?_,?_,?_,?_,?_,?_⟩,rfl⟩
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

variable {X I : Type*} [DecidableEq I] [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem single_chosen (L : FramedTubes X I) (i : I) (r : ℝ) (hr : 0<r) (hr' : r<1) :
    BluePreferredSystem.single (restrictAt L i r hr hr') i =
      FilledTubeCollar.source (BluePreferredSystem.single L i) r hr hr' := by
  apply tubes_eq_of_map
  funext u t
  cases u
  exact chosen L i r hr hr' t

theorem single_other (L : FramedTubes X I) (i j : I) (h : j≠i) (r : ℝ) (hr : 0<r) (hr' : r<1) :
    BluePreferredSystem.single (restrictAt L i r hr hr') j = BluePreferredSystem.single L j := by
  apply tubes_eq_of_map
  funext u t
  cases u
  exact other L i r hr hr' j h t

variable (E : Admissible) (R : Restriction E)

def oldLower := BluePreferredSystem.single (actual E.D) (.inr 1)
def newLower := BluePreferredSystem.single (restoredPair E R) lowerIndex

theorem old_disjoint (i : Unit) (x y : Torus) : (upper E.D).tube () x≠(oldLower E).tube i y := by
  intro h
  exact (by decide : (.inr 0 : Components)≠.inr 1) ((actual E.D).component_of_eq h)

theorem new_disjoint (i : Unit) (x y : Torus) : (upper E.D).tube () x≠(newLower E R).tube i y := by
  intro h
  exact (by decide : upperIndex≠lowerIndex) ((restoredPair E R).component_of_eq (show (restoredPair E R).tube upperIndex x=(restoredPair E R).tube lowerIndex y from h))

theorem red_coefficient : HasCoefficient (BluePreferredSystem.single (restoredPair E R) redIndex) 1 := by
  have he : BluePreferredSystem.single (restoredPair E R) redIndex=BluePreferredSystem.single (actual E.D) (.inr 2) := by
    apply tubes_eq_of_map
    funext u t
    cases u
    exact restored_red E R t
  rw [he]
  exact E.D.coefficient (.inr 2)

theorem lower_transport (t : Torus) :
    (StagedTubeSystem.retained (upper E.D) (newLower E R) (new_disjoint E R)).tube () t =
      BlueTwoStageMotion.slide E oneTime
        ((StagedTubeSystem.retained (upper E.D) (oldLower E) (old_disjoint E)).tube ()
          (coreMap R.r R.pos R.small t)) := by
  have h := ExteriorTubePullback.retained_pull (upper E.D) (reduced E R) (reduced_safe E R) (.inl ()) t
  exact h

/-- The two specific initial cross-longitude inputs for zero-framed slide transport. -/
def MutualZero : Prop :=
  ∃ (F : Exterior (oldLower E) → Circle) (G : Exterior (upper E.D) → Circle),
    Continuous F ∧ Continuous G ∧
    Nonempty (BoundaryCharacter (F ∘ peripheral (oldLower E)) 1 0) ∧
    Nonempty (BoundaryCharacter (F ∘ ZeroSurgeryFraming.upperInLower (upper E.D) (oldLower E) (old_disjoint E) ∘ fillingInclusion) 0 0) ∧
    Nonempty (BoundaryCharacter (G ∘ peripheral (upper E.D)) 1 0) ∧
    Nonempty (BoundaryCharacter (G ∘ ZeroSurgeryFraming.lowerInUpper (upper E.D) (oldLower E) (old_disjoint E) ∘ fillingInclusion) 0 0)

theorem lower_coefficient (h : MutualZero E) : HasCoefficient (newLower E R) 0 := by
  obtain ⟨F,G,hF,hG,⟨c⟩,⟨d⟩,⟨u⟩,⟨v⟩⟩ := h
  exact ZeroSurgerySlideFraming.slide_coefficient (upper E.D) (oldLower E) (old_disjoint E)
    (newLower E R) (new_disjoint E R) (BlueTwoStageMotion.slide E)
    (BlueTwoStageMotion.slide_joint E) (BlueTwoStageMotion.slide_start E)
    R.r R.pos R.small (lower_transport E R) 0 F hF c d G hG u v

/-- A genuinely cleared cancellation presentation with the intrinsic
red coefficient fixed and only the two actual cross-degrees needed
for the lower coefficient. -/
theorem cancellation_framing_exists : ∃ (E : Admissible) (R : Restriction E) (C : ClearSystem E R),
    Nonempty (Filled (actual E.D) ≃ₜ Filled (BlueActualCancellation.survivors C)) ∧
    HasCoefficient (BluePreferredSystem.single C.L redIndex) 1 ∧
    (MutualZero E → HasCoefficient (BluePreferredSystem.single C.L lowerIndex) 0) := by
  obtain ⟨E,R,hl,hr⟩ := disk_clear_exists
  obtain ⟨a,ha,ha',b,hb,hb',C,hC⟩ := clear_system_exact E R hl hr
  refine ⟨E,R,C,BlueActualCancellation.cancellation C,?_,?_⟩
  · rw [hC,single_chosen,single_other _ lowerIndex redIndex (by decide)]
    exact CoreExteriorFraming.coefficient_restrict _ b hb hb' 1 (red_coefficient E R)
  · intro h
    rw [hC,single_other _ redIndex lowerIndex (by decide),single_chosen]
    exact CoreExteriorFraming.coefficient_restrict _ a ha ha' 0 (lower_coefficient E R h)

#print axioms clear_system_exact
#print axioms single_chosen
#print axioms single_other
#print axioms red_coefficient
#print axioms lower_transport
#print axioms lower_coefficient
#print axioms cancellation_framing_exists
end KnotGeometry.BlueSurvivorFraming
