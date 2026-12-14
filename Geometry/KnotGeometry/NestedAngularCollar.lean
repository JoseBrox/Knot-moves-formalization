import KnotGeometry.MultiAnnularFilling
import KnotGeometry.CommonCoreAngularDegrees
import KnotGeometry.SkewPeripheralIsotopy

/-! Read the marked annular product directly from the actual nested-tube
transition, provided its angular projection is a homeomorphism with a
diagonal isotopy. The radial function and both seams are then derived,
not separate geometric assumptions. -/
noncomputable section
namespace KnotGeometry.NestedAngularCollar
open Set FramedTubes FramingCoordinates CoreTubeFilling CoreExteriorFraming
open SolidTorusExtension
open GlobalFraming
set_option linter.unusedSectionVars false
open NestedPeripheralComparison CommonCoreAngularDegrees RadialGraphCollar PeripheralBoundaryExtension
set_option maxHeartbeats 6000000

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
variable (L Q : FramedTubes X Unit) (hc : coreSet L=coreSet Q)
variable (r : ℝ) (hr : 0<r) (hr' : r<1)
variable (hf : ∀ t,Q.tube () (coreMap r hr hr' t)∈L.removed)

theorem coord_inside (t : Torus) : nestedCoord L Q r hr hr' hf t∈tubeInterior := by
  obtain ⟨i,u,hu,he⟩ := (mem_removed L _).mp (hf t)
  cases i
  have h : u=nestedCoord L Q r hr hr' hf t := (L.injective_tube ()) (he.trans (nestedCoord_value L Q r hr hr' hf t).symm)
  exact h ▸ hu

def pullback : FramedTubes Torus Unit where
  tube _ := nestedCoord L Q r hr hr' hf
  continuous_tube _ := nestedCoord_continuous L Q r hr hr' hf
  injective_tube _ := by
    intro t u he
    apply coreMap_injective r hr hr'
    apply Q.injective_tube ()
    rw [← nestedCoord_value L Q r hr hr' hf t,← nestedCoord_value L Q r hr hr' hf u,he]
  component_of_eq := by intro i j _ _ _; cases i; cases j; rfl
  interior_open _ := by
    have he : nestedCoord L Q r hr hr' hf '' tubeInterior=(L.tube ()) ⁻¹' ((Q.tube () ∘ coreMap r hr hr') '' tubeInterior) := by
      ext t
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨u,hu,(nestedCoord_value L Q r hr hr' hf u).symm⟩
      · rintro ⟨u,hu,h⟩
        exact ⟨u,hu,(L.injective_tube ()) ((nestedCoord_value L Q r hr hr' hf u).trans h)⟩
    rw [he]
    exact ((FilledTubeCollar.source Q r hr hr').interior_open ()).preimage (L.continuous_tube ())

include hc in
theorem pullback_core (w : Circle) : (zeroDisk,w)∈(pullback L Q r hr hr' hf).removed := by
  obtain ⟨v,hv⟩ := (coreChange L Q hc).surjective w
  refine (mem_removed _ _).mpr ⟨(),(zeroDisk,v),by norm_num [zeroDisk,diskOf],?_⟩
  change nestedCoord L Q r hr hr' hf (zeroDisk,v)=(zeroDisk,w)
  rw [nestedCoord_core L Q hc,hv]

def B := transition L Q hc r hr hr' hf

theorem boundary_coord (b : Boundary) : coord L (inner L Q hc r hr hr' hf b)=nestedCoord L Q r hr hr' hf (fillingInclusion b) := rfl

variable (hB : Function.Bijective (B L Q hc r hr hr' hf))

def angular : Boundary ≃ₜ Boundary := (Equiv.ofBijective _ hB).toHomeomorphOfContinuousClosed
  (transition_continuous L Q hc r hr hr' hf) (transition_continuous L Q hc r hr hr' hf).isClosedMap

def radialFunction (b : Boundary) : RadialGraphCollar.I := RadialGraphCollar.radius (nestedCoord L Q r hr hr' hf (fillingInclusion ((angular L Q hc r hr hr' hf hB).symm b)))

theorem radialFunction_cont : Continuous (radialFunction L Q hc r hr hr' hf hB) := by
  apply Continuous.subtype_mk
  exact ((continuous_subtype_val.comp continuous_fst).comp ((nestedCoord_continuous L Q r hr hr' hf).comp
    (fillingInclusion_continuous.comp (angular L Q hc r hr hr' hf hB).symm.continuous))).norm

theorem radialFunction_pos (b : Boundary) : 0<(radialFunction L Q hc r hr hr' hf hB b).val := by
  change 0<‖(nestedCoord L Q r hr hr' hf (fillingInclusion ((angular L Q hc r hr hr' hf hB).symm b))).1.val‖
  rw [← boundary_coord L Q hc r hr hr' hf]
  exact norm_pos_iff.mpr (coord_ne L _)

theorem radialFunction_lt (b : Boundary) : (radialFunction L Q hc r hr hr' hf hB b).val<1 :=
  coord_inside L Q r hr hr' hf _

theorem actual_boundary (b : Boundary) : (pullback L Q r hr hr' hf).tube () (fillingInclusion b)=
    ray (radialFunction L Q hc r hr hr' hf hB (angular L Q hc r hr hr' hf hB b)) (angular L Q hc r hr hr' hf hB b) := by
  unfold radialFunction
  rw [Homeomorph.symm_apply_apply]
  change nestedCoord L Q r hr hr' hf (fillingInclusion b)=ray (RadialGraphCollar.radius (nestedCoord L Q r hr hr' hf (fillingInclusion b))) (B L Q hc r hr hr' hf b)
  rw [← boundary_coord L Q hc r hr hr' hf]
  exact (ray_recover _ (coord_ne L _)).symm

def collar (D : DiagonalIsotopy (angular L Q hc r hr hr' hf hB)) :
    AnnularPeripheralComparison.MarkedCollar (pullback L Q r hr hr' hf) (fun _ => coord_inside L Q r hr hr' hf) r hr hr' :=
  markedCollar _ _ (pullback_core L Q hc r hr hr' hf) _ (radialFunction_cont L Q hc r hr hr' hf hB)
    (radialFunction_pos L Q hc r hr hr' hf hB) (radialFunction_lt L Q hc r hr hr' hf hB) _
    (actual_boundary L Q hc r hr hr' hf hB) r hr hr' D

#print axioms pullback
#print axioms pullback_core
#print axioms actual_boundary
#print axioms collar
end KnotGeometry.NestedAngularCollar
