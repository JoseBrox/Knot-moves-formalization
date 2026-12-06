import KnotGeometry.SourceCheckerMatch

/-! Transport the actual black complement character through the
specific supported red replacement, including its nontrivial seam
reparametrization. The argument does not replace the supported
representative with the uniform rotation. -/
noncomputable section
namespace KnotGeometry.RelativeFramingTransport
open Set GlobalFraming LocalizedSurgeryTwist RelativeExteriorConjugation
open FramingCoordinates SourceCheckerMatch

variable (T : Torus ≃ₜ Torus) (a : Circle → ℝ)
variable (ha : Continuous a)
variable (ht : ∀ b : Boundary,T (plusOne b)=meridional (seamChange a b))
variable (U : Set Torus) (hu : ∀ b,meridional b∉U)

abbrev RelativeComplement :=
  Glued (targetCut T a ht U (plusAvoid U hu)) fillingInclusion

/-- This is the actual cut exterior map and the actual filling-piece
rotation, not a homology comparison. -/
def relativeFilling : PlusComplement U hu ≃ₜ RelativeComplement T a ht U hu :=
  changeGluingBoth _ _ _ _ (cutHomeo T U) (newFillingMap a ha) (seamChange a)
    (fun b => Subtype.ext (ht b)) (newFillingMap_seam a ha)

def relativeBoundary (K : Boundary → Cut U) (b : Boundary) :
    RelativeComplement T a ht U hu :=
  Quot.mk _ (.inl (cutHomeo T U (K b)))

theorem relativeFilling_exterior (x : Cut U) :
    relativeFilling T a ha ht U hu (Quot.mk _ (.inl x)) =
      Quot.mk _ (.inl (cutHomeo T U x)) := rfl

include ha in
theorem relative_transport (F : Cut U → Circle) (hF : Continuous F)
    (K : Boundary → Cut U) (f k : ℤ)
    (red : BoundaryCharacter (F ∘ oldRedCut U hu) 0 k)
    (black : BoundaryCharacter (F ∘ K) 1 f)
    (redOnBlack : BoundaryCharacter (redAngle ∘ K) 0 k) :
    ∃ G : RelativeComplement T a ht U hu → Circle,Continuous G ∧
      Nonempty (BoundaryCharacter (G ∘ relativeBoundary T a ht U hu K) 1 (f-k*k)) := by
  obtain ⟨g,hg,he⟩ := extend_zero_meridian (corrected_red hu F k red)
  let c : PlusComplement U hu → Circle :=
    gluedCharacter _ _ (corrected F k) g (fun b => (he b).symm)
  have hc : Continuous c := gluedCharacter_continuous _ _ _ _ _
    (corrected_continuous F k hF) hg
  let H := relativeFilling T a ha ht U hu
  let G := c ∘ H.symm
  refine ⟨G,hc.comp H.symm.continuous,?_⟩
  have heq : G ∘ relativeBoundary T a ht U hu K = corrected F k ∘ K := by
    funext x
    change c (H.symm (H (Quot.mk _ (.inl (K x))))) = corrected F k (K x)
    rw [H.symm_apply_apply]
    rfl
  rw [heq]
  exact ⟨corrected_black F K f k black redOnBlack⟩

/-- Apply the transport to the already constructed actual supported
checker replacement. Its complement contains the transported black
tube with the new character exponent -1, provided the actual source
characters have the stated normalized exponents. -/
theorem checker_transport (N : Match) (U : Set Torus)
    (h : ∀ b,meridional b∉U)
    (F : Cut U → Circle) (hF : Continuous F) (K : Boundary → Cut U)
    (red : BoundaryCharacter (F ∘ oldRedCut U h) 0 (-1))
    (black : BoundaryCharacter (F ∘ K) 1 0)
    (redOnBlack : BoundaryCharacter (redAngle ∘ K) 0 (-1)) :
    ∃ G : RelativeComplement (replacement N) N.M.correction (replacement_seam N) U h → Circle,
      Continuous G ∧ Nonempty (BoundaryCharacter
        (G ∘ relativeBoundary (replacement N) N.M.correction (replacement_seam N) U h K) 1 (-1)) := by
  simpa using relative_transport (replacement N) N.M.correction N.M.correction_continuous
    (replacement_seam N) U h F hF K 0 (-1) red black redOnBlack

#print axioms relativeFilling
#print axioms relativeFilling_exterior
#print axioms relative_transport
#print axioms checker_transport
end KnotGeometry.RelativeFramingTransport
