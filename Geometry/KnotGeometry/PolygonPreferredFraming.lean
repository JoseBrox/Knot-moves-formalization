import KnotGeometry.HorizontalMeridian
import KnotGeometry.PolygonSphereCharacter
import KnotGeometry.IntrinsicFraming

/-! Intrinsic framing of an actual embedded polygon tube in the compact
sphere, with an explicit meridional test. The whole exterior character
is independent of the chosen preferred framing. -/
noncomputable section
namespace KnotGeometry.PolygonPreferredFraming
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open MiterTube IntrinsicLongitude IntrinsicFraming GlobalFraming
open StereographicExterior PolygonSphereCharacter
open HorizontalMeridian (Flat boundaryPoint boundaryCharacter boundary_degrees)
open QuaternionCharacter (polygonCharacter)

variable {P : Polygon} (H : R3 ≃ₜ Space) (D : Frames P)
variable (ρ : ℝ) (hi : Function.Injective (tube D ρ))
variable (ho : IsOpen (tube D ρ '' tubeInterior))

def referenceTube : FramedTubes Sphere3 Unit where
  tube := fun _ t => embed H (tube D ρ t)
  continuous_tube := fun _ => (embed_continuous H).comp (tube_continuous D ρ)
  injective_tube := fun _ => (embed_injective H).comp hi
  component_of_eq := fun _ => Subsingleton.elim _ _
  interior_open := by
    intro i
    change IsOpen ((embed H ∘ tube D ρ) '' tubeInterior)
    rw [Set.image_comp]
    exact embed_openMap H _ ho

theorem reference_core (w : Circle) :
    (referenceTube H D ρ hi ho).tube () (zeroDisk,w)=core H P ((domainHomeo P.n).symm w) := by
  change embed H (tube D ρ (zeroDisk,w))=_
  rw [tube_core]
  rfl

def wholeComp (p : Exterior (referenceTube H D ρ hi ho)) : SComp H P :=
  ⟨p.val,by
    rintro ⟨q,hq⟩
    apply p.property
    apply (mem_removed _ _).mpr
    refine ⟨(),(zeroDisk,domainHomeo P.n q),?_,?_⟩
    · change ‖(0:ℂ)‖<1
      norm_num
    · rw [reference_core,Homeomorph.symm_apply_apply]
      exact hq⟩

theorem wholeComp_continuous : Continuous (wholeComp H D ρ hi ho) :=
  continuous_subtype_val.subtype_mk _

def wholeCharacter : Exterior (referenceTube H D ρ hi ho) → Circle :=
  extended H P ∘ wholeComp H D ρ hi ho

theorem wholeCharacter_continuous : Continuous (wholeCharacter H D ρ hi ho) :=
  (extended_continuous H P).comp (wholeComp_continuous H D ρ hi ho)

theorem whole_boundary :
    wholeCharacter H D ρ hi ho ∘ peripheral (referenceTube H D ρ hi ho)=
      boundaryCharacter D ρ hi := by
  funext b
  let p := boundaryPoint D ρ hi b
  have he : wholeComp H D ρ hi ho (peripheral (referenceTube H D ρ hi ho) b)=
      sourceComp H P p := Subtype.ext rfl
  change extended H P (wholeComp H D ρ hi ho (peripheral (referenceTube H D ρ hi ho) b))=
    polygonCharacter P p
  rw [he,extended_source]

theorem reference_coefficient (i : Edge P.n) (F : Flat D i)
    (hP : Function.Injective (polygonMap P)) (hρ : 0<ρ) :
    ∃ l : ℤ, HasCoefficient (referenceTube H D ρ hi ho) l := by
  obtain ⟨l,c⟩ := boundary_degrees D i F hP ρ hρ hi
  refine ⟨l,wholeCharacter H D ρ hi ho,wholeCharacter_continuous H D ρ hi ho,?_⟩
  rw [whole_boundary]
  exact c

theorem preferred_exists (i : Edge P.n) (F : Flat D i)
    (hP : Function.Injective (polygonMap P)) (hρ : 0<ρ) :
    ∃ l : ℤ, HasCoefficient (preferred (referenceTube H D ρ hi ho) l) 0 ∧
      (∀ w : Circle,(preferred (referenceTube H D ρ hi ho) l).tube () (zeroDisk,w)=
        core H P ((domainHomeo P.n).symm w)) := by
  obtain ⟨l,hl⟩ := reference_coefficient H D ρ hi ho i F hP hρ
  refine ⟨l,preferred_zero _ _ hl,?_⟩
  intro w
  rw [preferred_core,reference_core]

theorem prescribed_coefficient (i : Edge P.n) (F : Flat D i)
    (hP : Function.Injective (polygonMap P)) (hρ : 0<ρ) (n : ℤ) :
    ∃ l : ℤ, HasCoefficient (reframe (referenceTube H D ρ hi ho) (fun _ => n-l)) n ∧
      (∀ w : Circle,(reframe (referenceTube H D ρ hi ho) (fun _ => n-l)).tube () (zeroDisk,w)=
        core H P ((domainHomeo P.n).symm w)) := by
  obtain ⟨l,hl⟩ := reference_coefficient H D ρ hi ho i F hP hρ
  refine ⟨l,?_,?_⟩
  · have h := coefficient_reframe (referenceTube H D ρ hi ho) l (n-l) hl
    have he : l+(n-l)=n := by omega
    rwa [he] at h
  · intro w
    rw [reframe_core,reference_core]

#print axioms referenceTube
#print axioms reference_core
#print axioms wholeComp
#print axioms wholeCharacter_continuous
#print axioms whole_boundary
#print axioms reference_coefficient
#print axioms preferred_exists
#print axioms prescribed_coefficient
end KnotGeometry.PolygonPreferredFraming
