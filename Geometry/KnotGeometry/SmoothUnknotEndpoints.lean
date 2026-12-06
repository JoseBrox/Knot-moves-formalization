import KnotGeometry.MeridionalSphereInverse

/-! The two standard ±1 attaching maps used by the original surgery
definitions are exactly the angular attachments of the smooth
integer-filling theorem. Transport the independently constructed
filling atlas by equality of the attaching maps, not by the desired
sphere equivalence. -/
noncomputable section
namespace KnotGeometry.SmoothUnknotEndpoints
open scoped Manifold ContDiff
open FramingCoordinates TorusSeamAtlas ActualFillingCollar ActualFillingAtlas
open ActualFillingRotation CorrectedMeridionalSphere MeridionalSphereInverse
open StandardSphereCoordinates

local instance : Fact (Module.finrank ℝ ℂ = 1+1) := finrank_real_complex_fact'
local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨by simp [finrank_euclideanSpace_fin]⟩

theorem integer_attach (n : ℤ) (b : Boundary) :
    attach (rotatedAttachment h n) b=rotation n (meridional b) := by
  change fillingInclusion (boundaryRotation n (boundarySwap b))=
    rotation n (meridional b)
  rw [← rotation_on_boundary]
  rfl

theorem plus_attach_eq : attach (rotatedAttachment h 1)=plusOne :=
  funext (fun b => (plus_one_boundary b).symm)

theorem minus_attach_eq : attach (rotatedAttachment h (-1))=minusOne := by
  funext b
  rw [integer_attach,rotation_minus_one]
  rfl

def endpointCharted (e : Boundary → Torus) (n : ℤ)
    (he : e=attach (rotatedAttachment h n)) : ChartedSpace E (Filling e) := by
  subst e
  exact fillingCharted (rotatedAttachment h n)

theorem endpointManifold (e : Boundary → Torus) (n : ℤ)
    (he : e=attach (rotatedAttachment h n)) :
    letI : ChartedSpace E (Filling e) := endpointCharted e n he
    IsManifold 𝓘(ℝ,E) ∞ (Filling e) := by
  subst e
  exact filling_manifold (rotatedDiffeomorph boundarySwap n)

def endpointDiffeomorph (e : Boundary → Torus) (n : ℤ)
    (he : e=attach (rotatedAttachment h n)) :
    letI : ChartedSpace E (Filling e) := endpointCharted e n he
    Filling e ≃ₘ⟮𝓘(ℝ,E),𝓡 3⟯ StandardSphere := by
  subst e
  exact standardIntegerFilling n

def plusAtlas : ChartedSpace E (Filling plusOne) :=
  endpointCharted plusOne 1 plus_attach_eq.symm

def minusAtlas : ChartedSpace E (Filling minusOne) :=
  endpointCharted minusOne (-1) minus_attach_eq.symm

theorem plusManifold :
    letI := plusAtlas
    IsManifold 𝓘(ℝ,E) ∞ (Filling plusOne) :=
  endpointManifold plusOne 1 plus_attach_eq.symm

theorem minusManifold :
    letI := minusAtlas
    IsManifold 𝓘(ℝ,E) ∞ (Filling minusOne) :=
  endpointManifold minusOne (-1) minus_attach_eq.symm

def plusOneDiffeomorph :
    letI := plusAtlas
    Filling plusOne ≃ₘ⟮𝓘(ℝ,E),𝓡 3⟯ StandardSphere :=
  endpointDiffeomorph plusOne 1 plus_attach_eq.symm

def minusOneDiffeomorph :
    letI := minusAtlas
    Filling minusOne ≃ₘ⟮𝓘(ℝ,E),𝓡 3⟯ StandardSphere :=
  endpointDiffeomorph minusOne (-1) minus_attach_eq.symm

#print axioms integer_attach
#print axioms plus_attach_eq
#print axioms minus_attach_eq
#print axioms endpointCharted
#print axioms endpointManifold
#print axioms endpointDiffeomorph
#print axioms plusAtlas
#print axioms minusAtlas
#print axioms plusManifold
#print axioms minusManifold
#print axioms plusOneDiffeomorph
#print axioms minusOneDiffeomorph
end KnotGeometry.SmoothUnknotEndpoints
