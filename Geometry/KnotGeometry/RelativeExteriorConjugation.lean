import KnotGeometry.LocalizedSurgeryTwist

/-!
A boundary-fixed continuous family of disk homeomorphisms gives a
genuine solid-torus coordinate change. Conjugating a surgery map by
such a change leaves its attaching-map equation unchanged, and fixes
the entire complementary region on which the original fibrewise map
is the identity. No isotopy extension theorem is assumed here.
-/
noncomputable section
namespace KnotGeometry.RelativeExteriorConjugation
open Set LocalizedSurgeryTwist

def fibreEquiv (D : Circle → Disk ≃ₜ Disk) : Torus ≃ Torus where
  toFun x := (D x.2 x.1,x.2)
  invFun x := ((D x.2).symm x.1,x.2)
  left_inv x := Prod.ext ((D x.2).symm_apply_apply x.1) rfl
  right_inv x := Prod.ext ((D x.2).apply_symm_apply x.1) rfl

/-- Compactness of the solid torus supplies joint continuity of the
inverse. Pointwise continuity of the family is not sufficient. -/
def fibreHomeo (D : Circle → Disk ≃ₜ Disk)
    (hD : Continuous (fun x : Torus => D x.2 x.1)) : Torus ≃ₜ Torus :=
  (fibreEquiv D).toHomeomorphOfContinuousClosed (hD.prodMk continuous_snd)
    (hD.prodMk continuous_snd).isClosedMap

theorem fibre_coordinates (D : Circle → Disk ≃ₜ Disk)
    (hD : Continuous (fun x : Torus => D x.2 x.1)) (x : Torus) :
    fibreHomeo D hD x = (D x.2 x.1,x.2) := rfl

theorem fibre_boundary (D : Circle → Disk ≃ₜ Disk)
    (hD : Continuous (fun x : Torus => D x.2 x.1))
    (h : ∀ w v, D w (asDisk v)=asDisk v) (v w : Circle) :
    fibreHomeo D hD (asDisk v,w)=(asDisk v,w) := by
  rw [fibre_coordinates,h]

def conjugate (H F : Torus ≃ₜ Torus) : Torus ≃ₜ Torus :=
  (H.trans F).trans H.symm

theorem conjugate_coordinate (H F : Torus ≃ₜ Torus) (x : Torus) :
    H (conjugate H F x)=F (H x) := H.apply_symm_apply _

theorem boundary_inverse (H : Torus ≃ₜ Torus)
    (hH : ∀ v w : Circle, H (asDisk v,w)=(asDisk v,w))
    (v w : Circle) : H.symm (asDisk v,w)=(asDisk v,w) := by
  apply H.injective
  rw [H.apply_symm_apply,hH]

theorem conjugate_seam (H F : Torus ≃ₜ Torus) (a : Circle → ℝ)
    (hH : ∀ v w : Circle, H (asDisk v,w)=(asDisk v,w))
    (hF : ∀ b : Boundary, F (plusOne b)=meridional (seamChange a b))
    (b : Boundary) :
    conjugate H F (plusOne b)=meridional (seamChange a b) := by
  have hp : H (plusOne b)=plusOne b := by
    rcases b with ⟨v,u⟩
    rw [GlobalFraming.plus_as_meridional]
    exact hH _ _
  have hm : H.symm (meridional (seamChange a b))=meridional (seamChange a b) := by
    rcases seamChange a b with ⟨v,u⟩
    exact boundary_inverse H hH u v
  change H.symm (F (H (plusOne b)))=_
  rw [hp,hF b,hm]

/-- Every point of the complement of the chosen angular region is
fixed, not just the finitely many marked strands. -/
theorem conjugate_fixed_off (H F : Torus ≃ₜ Torus) (A : Set Circle)
    (hH : ∀ x : Torus, (H x).2=x.2)
    (hF : ∀ x : Torus, x.2∉A → F x=x)
    (x : Torus) (hx : x.2∉A) : conjugate H F x=x := by
  change H.symm (F (H x))=x
  have hn : (H x).2∉A := by rw [hH]; exact hx
  rw [hF _ hn,H.symm_apply_apply]

def targetCut (F : Torus ≃ₜ Torus) (a : Circle → ℝ)
    (hF : ∀ b : Boundary, F (plusOne b)=meridional (seamChange a b))
    (U : Set Torus) (hu : ∀ b, plusOne b∉U) (b : Boundary) :
    Cut (movedSet F U) :=
  ⟨meridional b,by
    change F.symm (meridional b)∉U
    have he := hF ((seamChange a).symm b)
    rw [(seamChange a).apply_symm_apply] at he
    rw [← he,F.symm_apply_apply]
    exact hu _⟩

/-- A relative representative of the exterior twist gives the same
actual surgery, with the additional attached pieces retained. -/
def relativePlusWithOthers {B V : Type*} [TopologicalSpace V]
    (F : Torus ≃ₜ Torus) (a : Circle → ℝ) (ha : Continuous a)
    (hF : ∀ b : Boundary, F (plusOne b)=meridional (seamChange a b))
    (U : Set Torus) (hu : ∀ b, plusOne b∉U)
    (e : B → Cut U) (j : B → V) :
    Glued (Sum.elim (plusCut U hu) e) (bothInclusions j) ≃ₜ
    Glued (Sum.elim (targetCut F a hF U hu)
      (fun b => cutHomeo F U (e b))) (bothInclusions j) := by
  refine changeGluingBoth _ _ _ _ (cutHomeo F U)
    ((newFillingMap a ha).sumCongr (Homeomorph.refl V))
    ((seamChange a).sumCongr (Equiv.refl B)) ?_ ?_
  · intro b
    cases b with
    | inl b => exact Subtype.ext (hF b)
    | inr b => rfl
  · intro b
    cases b with
    | inl b => exact congrArg Sum.inl (newFillingMap_seam a ha b)
    | inr b => rfl

#print axioms fibreHomeo
#print axioms fibre_coordinates
#print axioms fibre_boundary
#print axioms conjugate_coordinate
#print axioms boundary_inverse
#print axioms conjugate_seam
#print axioms conjugate_fixed_off
#print axioms relativePlusWithOthers
end KnotGeometry.RelativeExteriorConjugation
