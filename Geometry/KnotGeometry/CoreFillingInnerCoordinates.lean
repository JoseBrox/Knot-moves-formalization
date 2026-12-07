import KnotGeometry.FilledTubeCollar

/-! The other half of the relative enlarged-filler chart: on every
point of the original inner annulus (not just the seam or the filler),
the actual first surgery is exactly the angular exchange. -/
noncomputable section
namespace KnotGeometry.CoreFillingInnerCoordinates
open Set FramedTubes LocalTubeCancellation CoreTubeFilling FilledTubeCollar
open scoped Topology
set_option maxHeartbeats 1500000

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (Q : FramedTubes X Unit) (r : ℝ) (hr : 0<r) (hr' : r<1)

def innerPoint (x : E r hr hr') : Exterior (source Q r hr hr') :=
  ⟨Q.tube () x.val,fun hp => by
    obtain ⟨z,hz,he⟩ := (nested_removed_iff Q (coreTube r hr hr') (inside r hr hr') _).mp hp
    exact x.property ((Q.injective_tube () he) ▸ hz)⟩

theorem model_inner (x : E r hr hr') :
    model Q r hr hr' (Quot.mk _ (.inl (innerPoint Q r hr hr' x)))=
      right Q (angularExchange r hr hr' x).val := by
  have he : emptyExterior Q r hr hr' (innerPoint Q r hr hr' x)=
      innerMap Q (coreTube r hr hr') (inside r hr hr') ∅ (fun _ => by simp) x := by
    apply Subtype.ext
    exact DisjointPairFilling.cutEq_val _ _
  have hh : (exteriorJoin Q (coreTube r hr hr') (inside r hr hr') ∅
      (fun _ => by simp) isOpen_empty).symm
      (emptyExterior Q r hr hr' (innerPoint Q r hr hr' x))=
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
          (emptyExterior Q r hr hr' (innerPoint Q r hr hr' x))))))=_
  rw [hh]
  rfl

#print axioms innerPoint
#print axioms model_inner
end KnotGeometry.CoreFillingInnerCoordinates
