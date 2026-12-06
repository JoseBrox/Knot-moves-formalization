import KnotGeometry.IntrinsicLongitude

/-! Numerical framing of actual one-component tubes. A normalized
meridional character detects the longitude independently of the
choice of character in a sphere exterior. Integer reframing preserves
the removed set and the core, changes the peripheral exponent by the
integer, and realizes the original surgery as the stated coefficient
on a preferred tube. No diagrammatic equality is used. -/
noncomputable section
namespace KnotGeometry.IntrinsicFraming
open Set FramedTubes FramingCoordinates BoundaryDegree GlobalFraming IntrinsicLongitude

variable {X : Type*} [TopologicalSpace X]

def cutCongr {A B : Set X} (h : A=B) : Cut A ≃ₜ Cut B := by
  subst B
  exact Homeomorph.refl _

theorem cutCongr_val {A B : Set X} (h : A=B) (x : Cut A) :
    (cutCongr h x).val=x.val := by
  subst B
  rfl

variable (L : FramedTubes X Unit)

def reframeExterior (n : ℤ) : Exterior (reframe L (fun _ => n)) ≃ₜ Exterior L :=
  cutCongr (reframe_removed L (fun _ => n))

theorem reframe_peripheral (n : ℤ) (b : Boundary) :
    reframeExterior L n (peripheral (reframe L (fun _ => n)) b)=
      peripheral L (angularReframe n b) := by
  apply Subtype.ext
  rw [reframeExterior,cutCongr_val]
  change L.tube () (rotation n (fillingInclusion b))=
    L.tube () (fillingInclusion (angularReframe n b))
  rw [angularReframe_boundary]

/-- The coefficient of an actual tube as measured by a continuous
meridional character on its entire exterior. -/
def HasCoefficient (f : ℤ) : Prop :=
  ∃ F : Exterior L → Circle, Continuous F ∧
    Nonempty (BoundaryCharacter (F ∘ peripheral L) 1 f)

theorem coefficient_unique (H : Restored L ≃ₜ Sphere3) (f g : ℤ)
    (hf : HasCoefficient L f) (hg : HasCoefficient L g) : f=g := by
  obtain ⟨F,hF,⟨c⟩⟩ := hf
  obtain ⟨G,hG,⟨d⟩⟩ := hg
  exact normalized_longitude_unique L H F G hF hG f g c d

theorem coefficient_reframe (f n : ℤ) (hf : HasCoefficient L f) :
    HasCoefficient (reframe L (fun _ => n)) (f+n) := by
  obtain ⟨F,hF,⟨c⟩⟩ := hf
  let G := F ∘ reframeExterior L n
  refine ⟨G,hF.comp (reframeExterior L n).continuous,?_⟩
  have he : G ∘ peripheral (reframe L (fun _ => n)) =
      (F ∘ peripheral L) ∘ angularReframe n := by
    funext b
    change F (reframeExterior L n (peripheral (reframe L (fun _ => n)) b))=
      F (peripheral L (angularReframe n b))
    rw [reframe_peripheral]
  rw [he]
  simpa only [mul_one] using (show Nonempty _ from ⟨reframeCharacter c n⟩)

def preferred (f : ℤ) : FramedTubes X Unit := reframe L (fun _ => -f)

theorem preferred_zero (f : ℤ) (hf : HasCoefficient L f) :
    HasCoefficient (preferred L f) 0 := by
  simpa only [preferred,add_neg_cancel] using coefficient_reframe L f (-f) hf

theorem preferred_core (f : ℤ) (w : Circle) :
    (preferred L f).tube () (zeroDisk,w)=L.tube () (zeroDisk,w) :=
  reframe_core L (fun _ => -f) () w

theorem preferred_removed (f : ℤ) :
    (preferred L f).removed=L.removed :=
  reframe_removed L (fun _ => -f)

theorem tubes_eq_of_map {P Q : FramedTubes X Unit} (h : P.tube=Q.tube) : P=Q := by
  cases P
  cases Q
  cases h
  rfl

/-- This is equality of parametrized tubes, not merely equality of
their cores or of their longitude degrees. Thus the actual gluing
map also agrees. -/
theorem reframe_preferred (f : ℤ) :
    reframe (preferred L f) (fun _ => f)=L := by
  apply tubes_eq_of_map
  funext i x
  change L.tube i (rotation (-f) (rotation f x))=L.tube i x
  rw [rotation_add,neg_add_cancel,rotation_zero]

def coefficientSurgery (f : ℤ) :
    Filled L ≃ₜ Filled (reframe (preferred L f) (fun _ => f)) := by
  rw [reframe_preferred]
  exact Homeomorph.refl _

theorem negative_one_preferred (hf : HasCoefficient L (-1)) :
    HasCoefficient (reframe L (fun _ => 1)) 0 ∧
    reframe (reframe L (fun _ => 1)) (fun _ => -1)=L := by
  constructor
  · simpa using coefficient_reframe L (-1) 1 hf
  · simpa only [preferred,neg_neg] using reframe_preferred L (-1)

#print axioms reframeExterior
#print axioms reframe_peripheral
#print axioms coefficient_unique
#print axioms coefficient_reframe
#print axioms preferred_zero
#print axioms preferred_core
#print axioms preferred_removed
#print axioms reframe_preferred
#print axioms coefficientSurgery
#print axioms negative_one_preferred
end KnotGeometry.IntrinsicFraming
