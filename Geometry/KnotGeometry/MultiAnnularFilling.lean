import KnotGeometry.MultiTubeComparison
import KnotGeometry.RadialGraphCollar

/-! Simultaneous concentric restriction and independent nested-tube
comparison for a finite system. The marked collars remain genuine
geometric hypotheses. -/
noncomputable section
namespace KnotGeometry.MultiAnnularFilling
open Set FramedTubes FramingCoordinates CoreTubeFilling
open PeripheralBoundaryExtension AnnularPeripheralComparison
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {X I : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
variable [Fintype I] [DecidableEq I]
variable (Q : FramedTubes X I) (r : I → ℝ) (hr : ∀ i,0<r i) (hr' : ∀ i,r i<1)

abbrev one (Q : FramedTubes X I) (i : I) := FramedTubeRestrictionAt.single Q i

/-- Concentric restriction on any subset of the component labels. -/
def restricted (S : Finset I) : FramedTubes X I where
  tube i := if i∈S then Q.tube i ∘ coreMap (r i) (hr i) (hr' i) else Q.tube i
  continuous_tube := by
    intro i; split
    · exact (Q.continuous_tube i).comp (coreMap_continuous _ _ _)
    · exact Q.continuous_tube i
  injective_tube := by
    intro i; split
    · exact (Q.injective_tube i).comp (coreMap_injective _ _ _)
    · exact Q.injective_tube i
  component_of_eq := by
    intro i j t u h
    split at h <;> split at h <;> exact Q.component_of_eq h
  interior_open := by
    intro i; split
    · change IsOpen ((Q.tube i ∘ coreMap (r i) (hr i) (hr' i)) '' tubeInterior)
      exact (FilledTubeCollar.source (one Q i) (r i) (hr i) (hr' i)).interior_open ()
    · exact Q.interior_open i

theorem restricted_chosen (S : Finset I) (i : I) (hi : i∈S) (t : Torus) :
    (restricted Q r hr hr' S).tube i t=Q.tube i (coreMap (r i) (hr i) (hr' i) t) := by simp [restricted,hi]

theorem restricted_other (S : Finset I) (i : I) (hi : i∉S) (t : Torus) :
    (restricted Q r hr hr' S).tube i t=Q.tube i t := by simp [restricted,hi]

private theorem empty_eq : restricted Q r hr hr' ∅=Q := by
  apply FramedTubeRestriction.eq_of_tubes
  funext i t; simp [restricted]

private theorem insert_eq (S : Finset I) (i : I) (hi : i∉S) :
    restricted Q r hr hr' (insert i S)=FramedTubeRestrictionAt.restrictAt (restricted Q r hr hr' S) i (r i) (hr i) (hr' i) := by
  apply FramedTubeRestriction.eq_of_tubes
  funext j t
  by_cases hj : j=i
  · subst j
    rw [FramedTubeRestrictionAt.chosen,restricted_other _ _ _ _ _ _ hi,restricted_chosen _ _ _ _ _ _ (Finset.mem_insert_self _ _)]
  · rw [FramedTubeRestrictionAt.other _ _ _ _ _ _ hj]
    by_cases h : j∈S
    · rw [restricted_chosen _ _ _ _ _ _ (Finset.mem_insert_of_mem h),restricted_chosen _ _ _ _ _ _ h]
    · have h' : j∉insert i S := by simp [hj,h]
      rw [restricted_other _ _ _ _ _ _ h',restricted_other _ _ _ _ _ _ h]

/-- The actual filling is unchanged by any finite collection of radial
restrictions, with the original component labels. -/
theorem restricted_filling (S : Finset I) : Nonempty (Filled (restricted Q r hr hr' S) ≃ₜ Filled Q) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨FramedTubeRestriction.filledEq (empty_eq Q r hr hr')⟩
  | @insert i S hi ih =>
    obtain ⟨H⟩ := ih
    exact ⟨(FramedTubeRestriction.filledEq (insert_eq Q r hr hr' S i hi)).trans
      ((FramedTubeRestrictionAt.filling (restricted Q r hr hr' S) i (r i) (hr i) (hr' i)).trans H)⟩

variable (L : FramedTubes X I)

/-- The geometric witness is an actual marked annulus for each nested
component, together with the actual inner tube coordinates. -/
structure LocalCollar (i : I) where
  inner : FramedTubes Torus Unit
  inside : ∀ j t,inner.tube j t∈tubeInterior
  exact_tube : ∀ t,L.tube i t=Q.tube i (inner.tube () t)
  collar : MarkedCollar inner inside (r i) (hr i) (hr' i)

variable (C : ∀ i,LocalCollar Q r hr hr' L i)

def localMotion (i : I) : Torus ≃ₜ Torus :=
  AnnularAmbientExtension.localAmbient (C i).inner (C i).inside (r i) (hr i) (hr' i) (C i).collar

theorem localBoundary (i : I) (b : Boundary) : localMotion Q r hr hr' L C i (fillingInclusion b)=fillingInclusion b :=
  AnnularAmbientExtension.local_outer _ _ _ _ _ _ b

def ambient : X ≃ₜ X := MultiTubeComparison.ambient Q (localMotion Q r hr hr' L C) (localBoundary Q r hr hr' L C)

theorem ambient_fixed (x : X) (hx : x∉Q.removed) : ambient Q r hr hr' L C x=x := MultiTubeComparison.ambient_outside _ _ _ _ hx

theorem ambient_inner (i : I) (t : Torus) : ambient Q r hr hr' L C (L.tube i t)=
    (restricted Q r hr hr' Finset.univ).tube i (extension (C i).collar.isotopy t) := by
  rw [(C i).exact_tube,restricted_chosen _ _ _ _ _ _ (Finset.mem_univ _)]
  unfold ambient
  rw [MultiTubeComparison.ambient_tube]
  change Q.tube i (AnnularAmbientExtension.localAmbient _ _ _ _ _ (C i).collar ((C i).inner.tube () t))=_
  rw [AnnularAmbientExtension.local_inner]
  rfl

/-- The actual simultaneous exterior comparison, preserving all points
outside the original outer system. -/
def exterior : Exterior L ≃ₜ Exterior (restricted Q r hr hr' Finset.univ) :=
  MultiTubeComparison.exterior L _ (ambient Q r hr hr' L C)
    (fun i => extension (C i).collar.isotopy) (fun i => (C i).collar.boundary)
    (ambient_inner Q r hr hr' L C) (fun i => extension_boundary (C i).collar.isotopy)

include C in
/-- All independent nested fillings are equivalent to the original
simultaneous filling; no extra comparison of the other components. -/
theorem actual_filling : Nonempty (Filled L ≃ₜ Filled Q) := by
  let H := MultiTubeComparison.filling L (restricted Q r hr hr' Finset.univ) (ambient Q r hr hr' L C)
    (fun i => extension (C i).collar.isotopy) (fun i => (C i).collar.boundary)
    (ambient_inner Q r hr hr' L C) (fun i => extension_boundary (C i).collar.isotopy)
    (fun i => extension (swappedIsotopy (C i).collar.isotopy))
    (fun i => extension_boundary (swappedIsotopy (C i).collar.isotopy))
  obtain ⟨G⟩ := restricted_filling Q r hr hr' Finset.univ
  exact ⟨H.trans G⟩

#print axioms restricted_filling
#print axioms ambient_inner
#print axioms ambient_fixed
#print axioms exterior
#print axioms actual_filling
end KnotGeometry.MultiAnnularFilling
