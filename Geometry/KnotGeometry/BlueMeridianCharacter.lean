import KnotGeometry.ActualMixedDegrees
import KnotGeometry.BlueActualDetour
import KnotGeometry.CoreExteriorFraming

/-! Read any normalized actual A exterior character on the original
polygon core complement. On a fixed longitude the normalization is
only a constant rotation of the reference meridian, so the exact
physical meridian law follows from the radial core retraction. -/
noncomputable section
namespace KnotGeometry.BlueMeridianCharacter
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open StereographicExterior SolidTorusExtension CoreTubeFilling
open IntrinsicFraming IntrinsicLongitude GlobalFraming CoreExteriorFraming
open BlueActualDetour BlueReferenceSystem BluePreferredSystem BlueRoundCoordinates
open scoped Topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

variable (D : BlueActualDetour.Data) (i : Fin 3)

def L : FramedTubes Sphere3 Unit := single (actual D) (.inr i)
abbrev PolyComp := ↥((range (polygonMap (P i)))ᶜ)

theorem reference_value (t : Torus) : (reference D).tube (.inr i) t=blueSphere (MiterTube.tube (frames i) D.ρ t) := by
  change blueSphere (D.Q.tube i t)=_
  rw [D.reference]

theorem actual_value (t : Torus) : (L D i).tube () t=blueSphere (MiterTube.tube (frames i) D.ρ (adjust (D.n (.inr i)) t)) :=
  reference_value D i _

theorem core_value (w : Circle) : (L D i).tube () (zeroDisk,w)=blueSphere (polygonMap (P i) ((domainHomeo (P i).n).symm w)) := by
  change (normalized (reference D) D.n).tube (.inr i) (zeroDisk,w)=_
  rw [normalized_core,reference_value,MiterTube.tube_core]

def fromPolygon (x : PolyComp i) : Comp (L D i) :=
  ⟨blueSphere x.val,by
    rintro ⟨w,hw⟩
    change (L D i).tube () (zeroDisk,w)=blueSphere x.val at hw
    rw [core_value] at hw
    exact x.property ⟨_,blueSphere_injective hw⟩⟩

theorem fromPolygon_continuous : Continuous (fromPolygon D i) :=
  (blueSphere_continuous.comp continuous_subtype_val).subtype_mk _

variable (F : Exterior (L D i) → Circle)

def character : PolyComp i → Circle := F ∘ retract (L D i) ∘ fromPolygon D i

theorem character_continuous (hF : Continuous F) : Continuous (character D i F) :=
  hF.comp ((retract_continuous (L D i)).comp (fromPolygon_continuous D i))

/-- The adjustment is exactly a circle-valued normal phase. -/
def adjustment (n : ℤ) (w : Circle) : Circle := w^n*unitExp (RelativePreferredFraming.correction n 1 2 w)

theorem adjust_coords (n : ℤ) (x : Torus) :
    (adjust n x).1.val=(adjustment n x.2).val*x.1.val ∧ (adjust n x).2=x.2 := by
  constructor
  · change (x.2^n : Circle).val*((unitExp (RelativePreferredFraming.correction n 1 2 x.2)).val*x.1.val)=_
    rw [adjustment,Circle.coe_mul,mul_assoc]
  · rfl

theorem adjust_radial (n : ℤ) (r : ℝ) (hr : 0<r) (hr' : r<1) (u w : Circle) :
    adjust n (coreMap r hr hr' (asDisk ((adjustment n w)⁻¹*u),w))=coreMap r hr hr' (asDisk u,w) := by
  apply Prod.ext
  · apply Subtype.ext
    rw [(adjust_coords n _).1]
    change (adjustment n w).val*(r • (((adjustment n w)⁻¹*u).val))=r • u.val
    rw [Complex.real_smul,Complex.real_smul,Circle.coe_mul,Circle.coe_inv]
    have he : (adjustment n w).val*((adjustment n w).val)⁻¹=1 := mul_inv_cancel₀ (Circle.coe_ne_zero _)
    calc
      _ = (r:ℂ)*((adjustment n w).val*((adjustment n w).val)⁻¹)*u.val := by ring
      _ = _ := by rw [he,mul_one]
  · rfl

/-- The whole physical meridian law, with an explicit continuous real
correction for the fixed longitude phase. -/
theorem meridian_law (c : BoundaryCharacter (F ∘ peripheral (L D i)) 1 0) (w : Circle) :
    ∃ a : Circle → ℝ,Continuous a ∧ ∀ (r : ℝ) (hr : 0<r) (hr' : r<1) (u : Circle) (x : PolyComp i),
      x.val=MiterTube.tube (frames i) D.ρ (coreMap r hr hr' (asDisk u,w)) →
      character D i F x=u*unitExp (a u) := by
  let v := (adjustment (D.n (.inr i)) w)⁻¹
  let a : Circle → ℝ := fun u => Complex.arg (v:ℂ)+c.correction (v*u,w)
  have ha : Continuous a := continuous_const.add (c.continuous_correction.comp ((continuous_const.mul continuous_id).prodMk continuous_const))
  refine ⟨a,ha,?_⟩
  intro r hr hr' u x hx
  have he : fromPolygon D i x=scaledBoundary (L D i) r hr hr' (v*u,w) := by
    apply Subtype.ext
    change blueSphere x.val=(L D i).tube () (coreMap r hr hr' (asDisk (v*u),w))
    rw [actual_value]
    change blueSphere x.val=blueSphere (MiterTube.tube (frames i) D.ρ (adjust (D.n (.inr i)) (coreMap r hr hr' (asDisk ((adjustment (D.n (.inr i)) w)⁻¹*u),w))))
    rw [adjust_radial,hx]
  change F (retract (L D i) (fromPolygon D i x))=_
  rw [he,retract_scaled]
  have h := c.formula (v*u,w)
  change F (peripheral (L D i) (v*u,w))=(v*u)^(1:ℤ)*w^(0:ℤ)*unitExp (c.correction (v*u,w)) at h
  rw [h,zpow_one,zpow_zero,mul_one]
  change v*u*unitExp (c.correction (v*u,w))=u*unitExp (Complex.arg (v:ℂ)+c.correction (v*u,w))
  rw [unitExp_add,show unitExp (Complex.arg (v:ℂ))=v from Circle.exp_arg v]
  ac_rfl


#print axioms core_value
#print axioms fromPolygon_continuous
#print axioms character_continuous
#print axioms adjust_radial
#print axioms meridian_law
end KnotGeometry.BlueMeridianCharacter
