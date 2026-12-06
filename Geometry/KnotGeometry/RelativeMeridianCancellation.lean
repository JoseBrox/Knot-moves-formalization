import KnotGeometry.CoreMeridianCancellation
import KnotGeometry.ParallelAnnulus

/-! A realizable local core/meridian cancellation model with a full
outer boundary marking. The cancellation equivalence extends over
any unchanged complementary piece with its actual attaching map.
The source-specific blue band slide and identification with this
model remain additional obligations. -/
noncomputable section
namespace KnotGeometry.RelativeMeridianCancellation
open Set FramedTubes CoreTubeFilling CoreMeridianTube FramingCoordinates
open CoreMeridianCancellation DisjointPairFilling ParallelAnnulus

structure Model (r : ℝ) (hr : 0<r) (hr' : r<1) where
  s : ℝ
  pos : 0<s
  lt_one : s<1
  H : Disk ≃ₜ Disk
  boundary_fixed : ∀ w : Circle,H (asDisk w)=asDisk w
  outside : ∀ x : Torus,r<‖((parallelTube s pos lt_one H).tube () x).1.val‖
  inside : ∀ x : Torus,‖((parallelTube s pos lt_one H).tube () x).1.val‖<1

theorem model_exists (r : ℝ) (hr : 0<r) (hr' : r<1) :
    Nonempty (Model r hr hr') := by
  obtain ⟨s,hs,hs',H,hH,ho,hi⟩ := annulus_exists r hr hr'
  exact ⟨⟨s,hs,hs',H,hH,ho,hi⟩⟩

variable {r : ℝ} {hr : 0<r} {hr' : r<1} (A : Model r hr hr')

def parallel : FramedTubes Torus Unit := parallelTube A.s A.pos A.lt_one A.H

def meridian : FramedTubes Torus Unit :=
  meridianTube r hr hr' (parallel A) A.outside

def source : FramedTubes Torus Components :=
  pair (coreTube r hr hr') (meridian A)
    (core_disjoint_meridian r hr hr' (parallel A) A.outside)

def outer (b : Boundary) : Filled (source A) :=
  Quot.mk _ (.inl (outerSource r hr hr' (parallel A) A.outside A.inside b))

def cancellation : Filled (source A) ≃ₜ Torus :=
  relativeCancel r hr hr' A.s A.pos A.lt_one A.H A.outside

theorem cancellation_outer (b : Boundary) :
    cancellation A (outer A b)=fillingInclusion b :=
  relativeCancel_outer r hr hr' A.s A.pos A.lt_one A.H A.boundary_fixed A.outside A.inside b

/-- The actual second embedded core is a meridian circle of fixed
positive radius in the original torus. Its longitude is independent
of the circle parameter. -/
theorem meridian_circle :
    ∃ (a : ℝ) (v : Circle), r<a ∧ a<1 ∧
      ∀ w : Circle, ((meridian A).tube () (zeroDisk,w)).1.val=a • w.val ∧
        ((meridian A).tube () (zeroDisk,w)).2=v := by
  let z := A.H.symm zeroDisk
  let v := exteriorUnit r hr hr' (parallelE r hr hr' (parallel A) A.outside (zeroDisk,1))
  have hz : ∀ w : Circle,(parallel A).tube () (zeroDisk,w)=(z,w) :=
    parallel_core A.s A.pos A.lt_one A.H
  have ho := A.outside (zeroDisk,1)
  have hi := A.inside (zeroDisk,1)
  change r<‖((parallel A).tube () (zeroDisk,1)).1.val‖ at ho
  change ‖((parallel A).tube () (zeroDisk,1)).1.val‖<1 at hi
  rw [hz] at ho hi
  exact ⟨‖z.val‖,v,ho,hi,meridian_core_coordinates r hr hr' (parallel A) A.outside z hz⟩

section Context
variable {X : Type*} [TopologicalSpace X] (e : Boundary → X)

def withContext : Glued e (outer A) ≃ₜ Glued e fillingInclusion :=
  changeGluingBoth _ _ _ _ (Homeomorph.refl X) (cancellation A) (Equiv.refl Boundary)
    (fun _ => rfl) (cancellation_outer A)

theorem context_exterior (x : X) :
    withContext A e (Quot.mk _ (.inl x))=Quot.mk _ (.inl x) := rfl
end Context

#print axioms model_exists
#print axioms source
#print axioms cancellation
#print axioms cancellation_outer
#print axioms meridian_circle
#print axioms withContext
#print axioms context_exterior
end KnotGeometry.RelativeMeridianCancellation
