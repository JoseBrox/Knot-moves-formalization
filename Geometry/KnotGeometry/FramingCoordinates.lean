import KnotGeometry.SolidTorusExtension
import KnotGeometry.FramedFilling
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
Numerical twists of an actual chosen tube parametrization. The core
and deleted region do not change, but the attaching longitude changes
by the stated integer meridian twist. The result is relative to the
reference tube; identifying that reference with the preferred
longitude of a knot, and the change of linking after blow-down,
are separate topological obligations.
-/
noncomputable section

open scoped ContDiff
open ComplexConjugate Set

namespace KnotGeometry.FramingCoordinates

open SolidTorusExtension FramedTubes

def rotation (n : ℤ) : Torus ≃ₜ Torus :=
  phaseTorus (fun w : Circle => w^n) (continuous_id.zpow n)

theorem rotation_coordinates (n : ℤ) (x : Torus) :
    (rotation n x).1.val = ((x.2^n : Circle) : ℂ)*x.1.val ∧
    (rotation n x).2=x.2 := ⟨rfl,rfl⟩

theorem rotation_norm (n : ℤ) (x : Torus) :
    ‖(rotation n x).1.val‖=‖x.1.val‖ := by
  rw [(rotation_coordinates n x).1,norm_mul,circleNorm,one_mul]

theorem rotation_add (m n : ℤ) (x : Torus) :
    rotation m (rotation n x)=rotation (m+n) x := by
  apply Prod.ext
  · apply Subtype.ext
    change ((x.2^m : Circle):ℂ)*(((x.2^n : Circle):ℂ)*x.1.val) =
      ((x.2^(m+n) : Circle):ℂ)*x.1.val
    rw [← mul_assoc,← Circle.coe_mul,← zpow_add]
  · rfl

theorem rotation_zero (x : Torus) : rotation 0 x=x := by
  apply Prod.ext
  · apply Subtype.ext
    change ((x.2^(0:ℤ) : Circle):ℂ)*x.1.val=x.1.val
    simp
  · rfl

theorem rotation_minus_one (x : Torus) : rotation (-1) x=twist x := by
  apply Prod.ext
  · apply Subtype.ext
    change ((x.2^(-1:ℤ) : Circle):ℂ)*x.1.val=conj x.2.val*x.1.val
    rw [zpow_neg_one,Circle.coe_inv_eq_conj]
  · rfl

theorem rotation_interior (n : ℤ) : rotation n '' tubeInterior=tubeInterior := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change ‖(rotation n y).1.val‖<1
    rw [rotation_norm]
    exact hy
  · intro hx
    refine ⟨(rotation n).symm x,?_,(rotation n).apply_symm_apply x⟩
    change ‖((rotation n).symm x).1.val‖<1
    rw [← rotation_norm n ((rotation n).symm x),(rotation n).apply_symm_apply]
    exact hx

def zeroDisk : Disk := diskOf 0 (by norm_num)

theorem rotation_core (n : ℤ) (w : Circle) :
    rotation n (zeroDisk,w)=(zeroDisk,w) := by
  apply Prod.ext
  · apply Subtype.ext
    change ((w^n : Circle):ℂ)*0=0
    simp
  · rfl

variable {X ι : Type*} [TopologicalSpace X]

/-- Change the chosen tube framings by integral twists in their actual
    normal disks. The image of each tube stays unchanged. -/
def reframe (L : FramedTubes X ι) (n : ι → ℤ) : FramedTubes X ι where
  tube := fun i x => L.tube i (rotation (n i) x)
  continuous_tube := fun i => (L.continuous_tube i).comp (rotation (n i)).continuous
  injective_tube := fun i => (L.injective_tube i).comp (rotation (n i)).injective
  component_of_eq := fun h => L.component_of_eq h
  interior_open := by
    intro i
    change IsOpen ((L.tube i ∘ rotation (n i)) '' tubeInterior)
    rw [Set.image_comp,rotation_interior]
    exact L.interior_open i

theorem reframe_removed (L : FramedTubes X ι) (n : ι → ℤ) :
    (reframe L n).removed = L.removed := by
  ext x
  rw [FramedTubes.mem_removed, FramedTubes.mem_removed]
  constructor
  · rintro ⟨i,t,ht,he⟩
    refine ⟨i,rotation (n i) t,?_,he⟩
    change ‖(rotation (n i) t).1.val‖<1
    rw [rotation_norm]
    exact ht
  · rintro ⟨i,t,ht,he⟩
    refine ⟨i,(rotation (n i)).symm t,?_,?_⟩
    · change ‖((rotation (n i)).symm t).1.val‖<1
      rw [← rotation_norm (n i) ((rotation (n i)).symm t),(rotation (n i)).apply_symm_apply]
      exact ht
    · change L.tube i (rotation (n i) ((rotation (n i)).symm t))=x
      rw [(rotation (n i)).apply_symm_apply,he]

theorem reframe_core (L : FramedTubes X ι) (n : ι → ℤ) (i : ι) (w : Circle) :
    (reframe L n).tube i (zeroDisk,w) = L.tube i (zeroDisk,w) := by
  change L.tube i (rotation (n i) (zeroDisk,w))=_
  rw [rotation_core]

/-- The actual new attachment in the old tube coordinates: the new
    filling meridian v travels along the old framed longitude v and
    n(i) turns of the old meridian. -/
theorem reframe_attach (L : FramedTubes X ι) (n : ι → ℤ) (i : ι) (v u : Circle) :
    ((reframe L n).surgeryAttach (i,(v,u))).val =
      L.tube i (asDisk (v^(n i)*u),v) := by
  change L.tube i (rotation (n i) (asDisk u,v)) = _
  congr 1

/-- Polynomial ambient extension of the integer normal rotation,
    using conjugation for negative powers. -/
def polynomialFactor : ℤ → ℂ → ℂ
  | .ofNat k,w => w^k
  | .negSucc k,w => conj w^(k+1)

theorem circle_pow_value (w : Circle) (k : ℕ) :
    ((w^k : Circle):ℂ)=w.val^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pow_succ,ih,Circle.coe_mul]

theorem polynomialFactor_value (n : ℤ) (w : Circle) :
    polynomialFactor n w.val=((w^n : Circle):ℂ) := by
  cases n with
  | ofNat k =>
    simpa [polynomialFactor,zpow_natCast] using (circle_pow_value w k).symm
  | negSucc k =>
    change conj w.val^(k+1)=_
    rw [zpow_negSucc,Circle.coe_inv_eq_conj,circle_pow_value,map_pow]

theorem polynomialFactor_smooth (n : ℤ) : ContDiff ℝ ∞ (polynomialFactor n) := by
  cases n
  · exact contDiff_id.pow _
  · exact Complex.conjCLE.contDiff.pow _

def collarMap (n : ℤ) (x : ℂ × ℂ × ℝ) : ℂ × ℂ × ℝ :=
  (polynomialFactor n x.2.1*x.1,x.2.1,x.2.2)

theorem collarMap_smooth (n : ℤ) : ContDiff ℝ ∞ (collarMap n) :=
  (((polynomialFactor_smooth n).comp (contDiff_fst.comp contDiff_snd)).mul contDiff_fst).prodMk
    contDiff_snd

/-- On the genuine collar's unit angular coordinates the forward and
    inverse polynomial maps are exact inverses and fix the collar height. -/
theorem collar_inverse (n : ℤ) (u v : Circle) (s : ℝ) :
    collarMap (-n) (collarMap n (u.val,v.val,s)) = (u.val,v.val,s) := by
  change (polynomialFactor (-n) v.val*(polynomialFactor n v.val*u.val),v.val,s)=_
  rw [polynomialFactor_value,polynomialFactor_value,← mul_assoc,← Circle.coe_mul,
    ← zpow_add,neg_add_cancel,zpow_zero,Circle.coe_one,one_mul]

/-- Explicit loops with the stated meridian and longitude winding. -/
def slope (p q : ℤ) (t : ℝ) : Boundary :=
  (Circle.exp ((p : ℝ)*(2*Real.pi*t)),Circle.exp ((q : ℝ)*(2*Real.pi*t)))

theorem exp_zpow (a : ℝ) (n : ℤ) :
    Circle.exp ((n : ℝ)*a) = (Circle.exp a)^n := by
  have he := Circle.expHom.map_zsmul a n
  change Additive.ofMul (Circle.exp (n • a)) = Additive.ofMul ((Circle.exp a)^n) at he
  simpa only [zsmul_eq_mul] using he

/-- The actual angular map sends the (p,q) loop to (p+nq,q).
    This is equality of pointwise maps, not just integer arithmetic. -/
theorem rotation_slope (n p q : ℤ) (t : ℝ) :
    rotation n (fillingInclusion (slope p q t)) =
      fillingInclusion (slope (p+n*q) q t) := by
  apply Prod.ext
  · apply Subtype.ext
    change (((Circle.exp ((q:ℝ)*(2*Real.pi*t)))^n : Circle):ℂ)*
      (Circle.exp ((p:ℝ)*(2*Real.pi*t)) : ℂ) =
      (Circle.exp (((p+n*q:ℤ):ℝ)*(2*Real.pi*t)) : ℂ)
    rw [← Circle.coe_mul,← exp_zpow,← Circle.exp_add]
    congr 2
    push_cast
    ring
  · rfl

#print axioms rotation_add
#print axioms rotation_minus_one
#print axioms reframe
#print axioms reframe_removed
#print axioms reframe_core
#print axioms reframe_attach
#print axioms polynomialFactor_value
#print axioms collarMap_smooth
#print axioms collar_inverse
#print axioms rotation_slope

end KnotGeometry.FramingCoordinates
