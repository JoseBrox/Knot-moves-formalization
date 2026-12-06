import KnotGeometry.LocalTubeCancellation

/-! Specialize relative local cancellation to the actual meridian-pair
tube system. The surgery on the nested pair in a compact ambient
manifold is equivalent to the original ambient space (and to any
retained disjoint cut), fixing the marked exterior. The theorem does
not assert that a particular band-slid source pair has these coordinates. -/
noncomputable section
namespace KnotGeometry.EmbeddedMeridianCancellation
open Set FramedTubes LocalTubeCancellation RelativeMeridianCancellation
open CoreTubeFilling CoreMeridianTube DisjointPairFilling

variable {r : ℝ} {hr : 0<r} {hr' : r<1} (A : Model r hr hr')

theorem source_inside (i : DisjointPairFilling.Components) (t : Torus) :
    (source A).tube i t∈tubeInterior := by
  cases i with
  | inl i =>
    cases i
    change ‖((coreTube r hr hr').tube () t).1.val‖<1
    exact (core_radius_le r hr hr' t).trans_lt hr'
  | inr i =>
    cases i
    change ‖((meridianTube r hr hr' (parallel A) A.outside).tube () t).1.val‖<1
    rw [meridian_radius]
    exact A.inside t

theorem boundary_eq (b : Boundary) :
    innerBoundary (source A) (source_inside A) b=outer A b := by
  unfold innerBoundary outer
  congr 1

theorem cancels_boundary (b : Boundary) :
    cancellation A (innerBoundary (source A) (source_inside A) b)=fillingInclusion b := by
  rw [boundary_eq]
  exact cancellation_outer A b

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (Q : FramedTubes X Unit)
variable (U : Set X) (hU : ∀ t,Q.tube () t∉U) (ho : IsOpen U)

def cancelInTube :
    SourceFilling Q (source A) (source_inside A) U hU ≃ₜ Cut U :=
  cancelLocal Q (source A) (source_inside A) U hU ho (cancellation A) (cancels_boundary A)

theorem cancelInTube_outer (x : Outer Q U) :
    cancelInTube A Q U hU ho
      (Quot.mk _ (.inl (outerMap Q (source A) (source_inside A) U x)))=
        CutRestore.exteriorValue Q U x :=
  cancelLocal_outer Q (source A) (source_inside A) U hU ho
    (cancellation A) (cancels_boundary A) x

section NoOtherCuts

def emptyCutHomeo (Y : Type*) [TopologicalSpace Y] :
    Cut (∅ : Set Y) ≃ₜ Y := by
  refine ⟨⟨Subtype.val,fun y => ⟨y,Set.not_mem_empty y⟩,?_,?_⟩,
    continuous_subtype_val,?_⟩
  · intro y
    exact Subtype.ext rfl
  · intro y
    rfl
  · exact continuous_id.subtype_mk _

def emptyExterior :
    Exterior (nestedTube Q (source A) (source_inside A)) ≃ₜ
      Both Q (source A) (source_inside A) (∅ : Set X) :=
  cutEq (Set.union_empty _).symm

theorem emptyExterior_seam (b : Port DisjointPairFilling.Components) :
    emptyExterior A Q ((nestedTube Q (source A) (source_inside A)).surgeryAttach b)=
      sourceAttach Q (source A) (source_inside A) ∅ (fun _ => by simp) b := by
  apply Subtype.ext
  exact cutEq_val _ _

/-- Here the source is exactly the independently defined ordinary
simultaneous surgery quotient of the actual composed tube maps. -/
def actualNestedFilling :
    Filled (nestedTube Q (source A) (source_inside A)) ≃ₜ X :=
  (changeGluingBetween
    (nestedTube Q (source A) (source_inside A)).surgeryAttach
    (sourceAttach Q (source A) (source_inside A) ∅ (fun _ => by simp))
    pieceInclusion (emptyExterior A Q) (emptyExterior_seam A Q)).trans
    ((cancelInTube A Q ∅ (fun _ => by simp) isOpen_empty).trans (emptyCutHomeo X))

def exteriorPoint (x : Exterior Q) :
    Exterior (nestedTube Q (source A) (source_inside A)) :=
  ⟨x.val,fun h => x.property (nested_removed_subset Q (source A) (source_inside A) h)⟩

theorem actualNestedFilling_exterior (x : Exterior Q) :
    actualNestedFilling A Q (Quot.mk _ (.inl (exteriorPoint A Q x)))=x.val := by
  let y : Outer Q (∅ : Set X) := ⟨x.val,by simpa using x.property⟩
  have he : emptyExterior A Q (exteriorPoint A Q x)=
      outerMap Q (source A) (source_inside A) ∅ y := by
    apply Subtype.ext
    exact cutEq_val _ _
  change emptyCutHomeo X (cancelInTube A Q ∅ (fun _ => by simp) isOpen_empty
    (Quot.mk _ (.inl (emptyExterior A Q (exteriorPoint A Q x)))))=x.val
  rw [he,cancelInTube_outer] <;> rfl

end NoOtherCuts
end KnotGeometry.EmbeddedMeridianCancellation

#print axioms KnotGeometry.EmbeddedMeridianCancellation.source_inside
#print axioms KnotGeometry.EmbeddedMeridianCancellation.boundary_eq
#print axioms KnotGeometry.EmbeddedMeridianCancellation.cancels_boundary
#print axioms KnotGeometry.EmbeddedMeridianCancellation.cancelInTube
#print axioms KnotGeometry.EmbeddedMeridianCancellation.cancelInTube_outer
#print axioms KnotGeometry.EmbeddedMeridianCancellation.emptyExterior_seam
#print axioms KnotGeometry.EmbeddedMeridianCancellation.actualNestedFilling
#print axioms KnotGeometry.EmbeddedMeridianCancellation.actualNestedFilling_exterior
