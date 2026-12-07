import KnotGeometry.FramedTubeLongitudePhase
import KnotGeometry.FramedTubeRestriction

/-! Relative filling of a product parallel tube. The constant phase is
absorbed by the new meridional disk; a radial restriction of the
actual section is allowed. Only a disk homeomorphism extending the
specified restricted section is needed, not any surgery assumption. -/
noncomputable section
namespace KnotGeometry.ProductParallelFilling
open Set FramedTubes FramingCoordinates CoreTubeFilling
open scoped Topology
set_option maxHeartbeats 1500000

variable (P : FramedTubes Torus Unit) (f : Disk → Disk) (c : Circle)
variable (hP : ∀ z w,P.tube () (z,w)=(f z,c*w))
variable (a : ℝ) (ha : 0<a) (ha' : a<1)
variable (s : ℝ) (hs : 0<s) (hs' : s<1)
variable (H : Disk ≃ₜ Disk)
variable (hH : ∀ w : Circle,H (asDisk w)=asDisk w)
variable (hsection : ∀ z,H (scaledDisk s hs hs' z)=f (scaledDisk a ha ha' z))

abbrev normalized := FramedTubeLongitudePhase.normalize c P
abbrev restricted := FilledTubeCollar.source (normalized P c) a ha ha'

include hP in
theorem normalized_value (z : Disk) (w : Circle) :
    (normalized P c).tube () (z,w)=(f z,w) := by
  change P.tube () (z,c⁻¹*w)=_
  rw [hP]
  simp [← mul_assoc]

include hP hsection in
theorem restricted_eq : restricted P c a ha ha'=parallelTube s hs hs' H.symm := by
  apply FramedTubeRestriction.eq_of_tubes
  funext i t
  cases i
  rcases t with ⟨z,w⟩
  change (normalized P c).tube () (scaledDisk a ha ha' z,w)=(H (scaledDisk s hs hs' z),w)
  rw [normalized_value P f c hP,hsection]

/-- Transporting a proof of equality of parametrized tubes preserves
all exterior representatives. -/
theorem eq_exterior {X I : Type*} [TopologicalSpace X] {L M : FramedTubes X I} (e : L=M) (x : Exterior L) :
    ∃ y : Exterior M,y.val=x.val ∧
      FramedTubeRestriction.filledEq e (Quot.mk _ (.inl x))=Quot.mk _ (.inl y) := by
  subst M
  exact ⟨x,rfl,rfl⟩

def filling : Filled P ≃ₜ Torus :=
  (FramedTubeLongitudePhase.filling c P).trans
    ((FramedTubeRestriction.restrictedFilling (normalized P c) a ha ha').symm.trans
      ((FramedTubeRestriction.filledEq (restricted_eq P f c hP a ha ha' s hs hs' H hsection)).trans
        (parallelFilled s hs hs' H.symm)))

include hH in
theorem filling_boundary (b : Boundary) (x : Exterior P) (hx : x.val=fillingInclusion b) :
    filling P f c hP a ha ha' s hs hs' H hsection (Quot.mk _ (.inl x))=fillingInclusion (swap b) := by
  let x₀ := FramedTubeLongitudePhase.exterior c P x
  let x₁ := FilledTubeCollar.exteriorPoint (normalized P c) a ha ha' x₀
  have h₀ : x₀.val=x.val := DisjointPairFilling.cutEq_val _ _
  have he : (FramedTubeRestriction.restrictedFilling (normalized P c) a ha ha').symm
      (Quot.mk _ (.inl x₀))=Quot.mk _ (.inl x₁) := by
    apply (FramedTubeRestriction.restrictedFilling (normalized P c) a ha ha').injective
    rw [Homeomorph.apply_symm_apply,FramedTubeRestriction.restrictedFilling_exterior]
  obtain ⟨y,hy,hyclass⟩ := eq_exterior (restricted_eq P f c hP a ha ha' s hs hs' H hsection) x₁
  have hsymm (w : Circle) : H.symm (asDisk w)=asDisk w := by
    apply H.injective
    rw [Homeomorph.apply_symm_apply,hH]
  obtain ⟨z,hz,hclass⟩ := parallelOuter_point s hs hs' H.symm hsymm b
  have hval : y.val=z.val := hy.trans (h₀.trans (hx.trans hz.symm))
  change parallelFilled s hs hs' H.symm (FramedTubeRestriction.filledEq (restricted_eq P f c hP a ha ha' s hs hs' H hsection)
    ((FramedTubeRestriction.restrictedFilling (normalized P c) a ha ha').symm
      (FramedTubeLongitudePhase.filling c P (Quot.mk _ (.inl x)))))=_
  rw [FramedTubeLongitudePhase.filling_exterior,show FramedTubeLongitudePhase.exterior c P x=x₀ from rfl,he,hyclass,show y=z from Subtype.ext hval,← hclass,parallelFilled_outer]

#print axioms normalized_value
#print axioms restricted_eq
#print axioms eq_exterior
#print axioms filling
#print axioms filling_boundary
end KnotGeometry.ProductParallelFilling
