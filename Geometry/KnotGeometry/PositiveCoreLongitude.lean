import KnotGeometry.CommonCoreAngularDegrees

/-! Read the positive longitude degree from a genuine oriented core
comparison with a continuous phase. It propagates to every nested
peripheral restriction, without any annular-product assumption. -/
noncomputable section
namespace KnotGeometry.PositiveCoreLongitude
open Set FramedTubes FramingCoordinates CoreExteriorFraming NestedPeripheralComparison
open GlobalFraming CommonCoreAngularDegrees

variable {X : Type*} [TopologicalSpace X] [T2Space X]
variable (L Q : FramedTubes X Unit) (hcore : coreSet L=coreSet Q)
variable (r : ℝ) (hr : 0<r) (hr' : r<1)
variable (hfit : ∀ x : Torus,Q.tube () (CoreTubeFilling.coreMap r hr hr' x)∈L.removed)

theorem positive (a : Circle → ℝ) (ha : Continuous a)
    (he : ∀ w, L.tube () (zeroDisk,w*unitExp (a w))=Q.tube () (zeroDisk,w)) :
    Nonempty (BoundaryCharacter (fun b => (transition L Q hcore r hr hr' hfit b).2) 0 1) := by
  have hchange (w : Circle) : coreChange L Q hcore w=w*unitExp (a w) :=
    congrArg Prod.snd (L.injective_tube () ((coreChange_value L Q hcore w).trans (he w).symm))
  let F (x : Torus) := (nestedCoord L Q r hr hr' hfit x).2
  have hF : Continuous F := continuous_snd.comp (nestedCoord_continuous L Q r hr hr' hfit)
  obtain ⟨c,hc,hc'⟩ := TubeBoundaryCharacter.tube_core_correction F hF
  refine ⟨⟨fun b => a b.2+c (fillingInclusion b),
    (ha.comp continuous_snd).add (hc.comp fillingInclusion_continuous),?_⟩⟩
  intro b
  rw [transition_snd]
  change F (fillingInclusion b)=b.1^(0:ℤ)*b.2^(1:ℤ)*unitExp (a b.2+c (fillingInclusion b))
  rw [hc',zpow_zero,one_mul,zpow_one,unitExp_add,← mul_assoc]
  change (nestedCoord L Q r hr hr' hfit (zeroDisk,b.2)).2*unitExp (c (fillingInclusion b))=_
  rw [nestedCoord_core L Q hcore,hchange]

#print axioms positive
end KnotGeometry.PositiveCoreLongitude
