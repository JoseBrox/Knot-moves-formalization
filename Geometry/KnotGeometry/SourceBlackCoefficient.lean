import KnotGeometry.ActualSourceFraming
import KnotGeometry.IntrinsicFraming

/-! The normalized surviving black tube is a preferred tube in the
whole original sphere, not merely in the complement cut along the
red tube. The global normalized character is independently defined
on the entire black exterior and is compared with its restriction
to the actual red exterior coordinates. -/
noncomputable section
namespace KnotGeometry.SourceBlackCoefficient
open Set FramedTubes FramingCoordinates FramingOrientation
open GlobalFraming BoundaryDegree IntrinsicLongitude IntrinsicFraming
open ActualSourceFraming BlackSourceTube RedExteriorIdentification
open SphericalRedTube PolygonCycle CompactBlackCharacter
open GraphMeridian (BlackDomain)

variable {R : Radii} (D : Data R)

def rawTube : FramedTubes Sphere3 Unit where
  tube := fun _ => sourceTube D.ρ
  continuous_tube := fun _ => sourceTube_continuous D.ρ
  injective_tube := fun _ => sourceSphere_injective.comp D.inj
  component_of_eq := fun _ => Subsingleton.elim _ _
  interior_open := fun _ => D.open_interior

def sourceBlack (l : ℤ) : FramedTubes Sphere3 Unit :=
  reverseTubes (reframe (rawTube D) (fun _ => -l))

theorem sourceBlack_removed (l : ℤ) :
    (sourceBlack D l).removed=(rawTube D).removed := by
  rw [sourceBlack,reverse_removed,reframe_removed]

theorem sourceBlack_core (l : ℤ) (w : Circle) :
    (sourceBlack D l).tube () (zeroDisk,w)=blackSphere ((domainHomeo _).symm w) := by
  rw [sourceBlack,reverse_tube_core,reframe_core]
  exact sourceTube_core D.ρ w

theorem sourceBlack_boundary (l : ℤ) (b : Boundary) :
    (sourceBlack D l).tube () (fillingInclusion b)=
      sourceTube D.ρ (fillingInclusion (angularReframe (-l) (reverseAngular b))) := by
  change sourceTube D.ρ (rotation (-l) (meridianReverse (fillingInclusion b)))=_
  rw [reverseAngular_boundary,angularReframe_boundary]

def wholeComp (l : ℤ) (p : Exterior (sourceBlack D l)) : SComp :=
  ⟨p.val,by
    rintro ⟨q,hq⟩
    apply p.property
    apply (mem_removed _ _).mpr
    refine ⟨(),(zeroDisk,domainHomeo _ q),?_,?_⟩
    · change ‖(0:ℂ)‖<1
      norm_num
    · rw [sourceBlack_core,Homeomorph.symm_apply_apply]
      exact hq⟩

theorem wholeComp_continuous (l : ℤ) : Continuous (wholeComp D l) :=
  continuous_subtype_val.subtype_mk _

def wholeCharacter (l : ℤ) : Exterior (sourceBlack D l) → Circle :=
  fun p => (extended (wholeComp D l p))⁻¹

theorem wholeCharacter_continuous (l : ℤ) : Continuous (wholeCharacter D l) :=
  (extended_continuous.comp (wholeComp_continuous D l)).inv

theorem whole_boundary (l : ℤ) :
    wholeCharacter D l ∘ peripheral (sourceBlack D l)=
      normalizedCharacter D ∘ normalizedBoundary D l := by
  funext b
  change (extended (wholeComp D l (peripheral (sourceBlack D l) b)))⁻¹ =
    (extended (cutComp D (normalizedBoundary D l b)))⁻¹
  apply congrArg (fun x : Circle => x⁻¹)
  apply congrArg extended
  apply Subtype.ext
  change (sourceBlack D l).tube () (fillingInclusion b)=
    ((plusExterior R).symm (T D (fillingInclusion (angularReframe (-l) (reverseAngular b))))).val
  rw [sourceBlack_boundary]
  unfold T exteriorTube
  rw [Homeomorph.symm_apply_apply]

theorem source_coefficient_zero (l : ℤ)
    (h : Nonempty (BoundaryCharacter (normalizedCharacter D ∘ normalizedBoundary D l) 1 0)) :
    HasCoefficient (sourceBlack D l) 0 := by
  refine ⟨wholeCharacter D l,wholeCharacter_continuous D l,?_⟩
  rw [whole_boundary]
  exact h

theorem source_preferred_exists :
    ∃ l : ℤ, HasCoefficient (sourceBlack D l) 0 := by
  obtain ⟨l,h⟩ := normalized_black D
  exact ⟨l,source_coefficient_zero D l h⟩

theorem source_intrinsic_zero (l : ℤ)
    (h : Nonempty (BoundaryCharacter (normalizedCharacter D ∘ normalizedBoundary D l) 1 0))
    (f : ℤ) (hf : HasCoefficient (sourceBlack D l) f) : f=0 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  letI : CompactSpace Sphere3 := ⟨hc⟩
  exact coefficient_unique (sourceBlack D l) (restoredHomeo (sourceBlack D l))
    f 0 hf (source_coefficient_zero D l h)

#print axioms rawTube
#print axioms sourceBlack_removed
#print axioms sourceBlack_core
#print axioms sourceBlack_boundary
#print axioms wholeComp
#print axioms wholeCharacter_continuous
#print axioms whole_boundary
#print axioms source_coefficient_zero
#print axioms source_preferred_exists
#print axioms source_intrinsic_zero
end KnotGeometry.SourceBlackCoefficient
