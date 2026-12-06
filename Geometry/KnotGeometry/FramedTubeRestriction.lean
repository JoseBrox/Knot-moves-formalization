import KnotGeometry.FilledTubeCollar
import KnotGeometry.StagedTubeSystem

/-! Radial restriction does not change framed filling. The proof uses
the actual annular angular exchange between the inner and outer tube
and the exact outer-boundary maps. Other disjoint parametrized tubes
are retained pointwise after filling the restricted component. -/
noncomputable section
namespace KnotGeometry.FramedTubeRestriction
open Set FramedTubes FilledTubeCollar LocalTubeCancellation CoreTubeFilling
open scoped Topology
set_option maxHeartbeats 6000000

variable {X I : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (Q : FramedTubes X Unit)
variable (r : ℝ) (hr : 0<r) (hr' : r<1)

def ports : Boundary ≃ Port Unit where
  toFun b := ((),swap b)
  invFun b := swap b.2
  left_inv := by rintro ⟨a,b⟩; rfl
  right_inv := by rintro ⟨⟨⟩,a,b⟩; rfl

def outerExterior : Outer Q (∅ : Set X) ≃ₜ Exterior Q :=
  DisjointPairFilling.cutEq (Set.union_empty _)

theorem outerExterior_value (x : Outer Q (∅ : Set X)) :
    (outerExterior Q x).val=x.val := DisjointPairFilling.cutEq_val _ _

theorem outerExterior_seam (b : Boundary) :
    outerExterior Q (outerAttach Q (∅ : Set X) (fun _ => by simp) b)=
      Q.surgeryAttach (ports b) := by
  apply Subtype.ext
  rw [outerExterior_value]
  rfl

def modelFilling : Model Q ≃ₜ Filled Q :=
  changeGluingBoth (outerAttach Q (∅ : Set X) (fun _ => by simp)) swappedAttach
    Q.surgeryAttach pieceInclusion (outerExterior Q) FramedUnknot.pieceHomeo.symm
    ports (outerExterior_seam Q) (fun _ => rfl)

theorem modelFilling_left (x : Exterior Q) :
    modelFilling Q (left Q (outerPoint Q x))=Quot.mk _ (.inl x) := by
  have he : outerExterior Q (outerPoint Q x)=x := Subtype.ext (outerExterior_value Q _)
  change Quot.mk (Seam Q.surgeryAttach pieceInclusion) (.inl (outerExterior Q (outerPoint Q x)))=_
  rw [he]

def restrictedFilling : Filled (source Q r hr hr') ≃ₜ Filled Q :=
  (model Q r hr hr').trans (modelFilling Q)

theorem restrictedFilling_exterior (x : Exterior Q) :
    restrictedFilling Q r hr hr' (Quot.mk _ (.inl (exteriorPoint Q r hr hr' x)))=
      Quot.mk _ (.inl x) := by
  change modelFilling Q (model Q r hr hr' (Quot.mk _ (.inl (exteriorPoint Q r hr hr' x))))=_
  rw [model_exterior,modelFilling_left]

variable (M : FramedTubes X I)
variable (hd : ∀ i t u,Q.tube () t≠M.tube i u)

include hd in
theorem restricted_disjoint (i : I) (t u : Torus) :
    (source Q r hr hr').tube () t≠M.tube i u := hd i (coreMap r hr hr' t) u

theorem retainedTransport (i : I) (t : Torus) :
    restrictedFilling Q r hr hr'
      ((StagedTubeSystem.retained (source Q r hr hr') M (restricted_disjoint Q r hr hr' M hd)).tube i t)=
      (StagedTubeSystem.retained Q M hd).tube i t := by
  have he : StagedTubeSystem.liftTube (source Q r hr hr') M
      (restricted_disjoint Q r hr hr' M hd) i t=
      exteriorPoint Q r hr hr' (StagedTubeSystem.liftTube Q M hd i t) := Subtype.ext rfl
  rw [StagedTubeSystem.retained_value,StagedTubeSystem.retained_value,he]
  exact restrictedFilling_exterior Q r hr hr' _

theorem eq_of_tubes {Y J : Type*} [TopologicalSpace Y] {L N : FramedTubes Y J}
    (h : L.tube=N.tube) : L=N := by
  cases L
  cases N
  cases h
  rfl

def filledEq {Y J : Type*} [TopologicalSpace Y] {L N : FramedTubes Y J}
    (h : L=N) : Filled L ≃ₜ Filled N := by
  subst N
  exact Homeomorph.refl _

theorem retainedTransport_eq :
    (StagedTubeSystem.retained (source Q r hr hr') M (restricted_disjoint Q r hr hr' M hd)).push
        (restrictedFilling Q r hr hr')=StagedTubeSystem.retained Q M hd := by
  apply eq_of_tubes
  funext i t
  exact retainedTransport Q r hr hr' M hd i t

/-- The actual two-stage filling, restricting one tube and retaining all
other components, is equivalent to filling the original system. -/
def restrictWithOthers :
    Filled (StagedTubeSystem.pair (source Q r hr hr') M (restricted_disjoint Q r hr hr' M hd)) ≃ₜ
      Filled (StagedTubeSystem.pair Q M hd) :=
  (StagedTubeSystem.actualStaged (source Q r hr hr') M (restricted_disjoint Q r hr hr' M hd)).trans
    (((StagedTubeSystem.retained (source Q r hr hr') M (restricted_disjoint Q r hr hr' M hd)).filledPush
      (restrictedFilling Q r hr hr')).trans
      ((filledEq (retainedTransport_eq Q r hr hr' M hd)).trans (StagedTubeSystem.actualStaged Q M hd).symm))

#print axioms outerExterior_seam
#print axioms modelFilling
#print axioms restrictedFilling_exterior
#print axioms retainedTransport
#print axioms retainedTransport_eq
#print axioms restrictWithOthers
end KnotGeometry.FramedTubeRestriction
