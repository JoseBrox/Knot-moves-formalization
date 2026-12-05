import KnotGeometry.BoundaryDegree
import KnotGeometry.SphericalRedTube

/-! Explicit reversal of the disk meridian convention.

The polygon character is positive in the ordered coordinates (x,y,z).
The spherical red tube uses the complex meridian of the second factor.
The stereographic convention has the opposite ambient orientation;
one must reverse the black disk coordinate and invert the black
character together before using equal reciprocal exponents. This
module proves the actual tube and boundary-character changes. The
source-specific reciprocal degree and orientation comparison are
separate geometric obligations. -/
noncomputable section
namespace KnotGeometry.FramingOrientation
open Set FramingCoordinates FramedTubes GlobalFraming BoundaryDegree
open ComplexConjugate

def diskReverse : Disk ≃ₜ Disk where
  toFun := fun z => diskOf (conj z.val) (by rw [Complex.norm_conj]; exact diskNorm z)
  invFun := fun z => diskOf (conj z.val) (by rw [Complex.norm_conj]; exact diskNorm z)
  left_inv := by intro z; apply Subtype.ext; exact Complex.conj_conj z.val
  right_inv := by intro z; apply Subtype.ext; exact Complex.conj_conj z.val
  continuous_toFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _

def meridianReverse : Torus ≃ₜ Torus :=
  diskReverse.prodCongr (Homeomorph.refl Circle)

theorem reverse_core (v : Circle) : meridianReverse (zeroDisk,v)=(zeroDisk,v) := by
  apply Prod.ext
  · apply Subtype.ext
    change conj (0:ℂ)=0
    simp
  · rfl

theorem reverse_norm (x : Torus) :
    ‖(meridianReverse x).1.val‖=‖x.1.val‖ :=
  Complex.norm_conj _

theorem reverse_interior : meridianReverse '' tubeInterior=tubeInterior := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change ‖(meridianReverse y).1.val‖<1
    rw [reverse_norm]
    exact hy
  · intro hx
    refine ⟨meridianReverse.symm x,?_,meridianReverse.apply_symm_apply x⟩
    change ‖(meridianReverse.symm x).1.val‖<1
    rw [← reverse_norm (meridianReverse.symm x),meridianReverse.apply_symm_apply]
    exact hx

def reverseAngular : Boundary → Boundary := fun b => (b.1⁻¹,b.2)
theorem reverseAngular_continuous : Continuous reverseAngular :=
  (continuous_fst.inv).prodMk continuous_snd

theorem reverseAngular_boundary (b : Boundary) :
    meridianReverse (fillingInclusion b)=fillingInclusion (reverseAngular b) := by
  apply Prod.ext
  · apply Subtype.ext
    change conj b.1.val=((b.1⁻¹:Circle):ℂ)
    exact (Circle.coe_inv_eq_conj b.1).symm
  · rfl

def invertCharacter {F : Boundary → Circle} {a b : ℤ}
    (c : BoundaryCharacter F a b) :
    BoundaryCharacter (fun x => (F x)⁻¹) (-a) (-b) where
  correction := fun x => -c.correction x
  continuous_correction := c.continuous_correction.neg
  formula := by
    intro x
    rw [c.formula,show unitExp (-c.correction x)=(unitExp (c.correction x))⁻¹ by
      rw [show (-c.correction x)=((-1:ℤ):ℝ)*c.correction x by push_cast; ring,
        unitExp_zpow,zpow_neg_one]]
    rw [mul_inv_rev,mul_inv_rev,zpow_neg,zpow_neg]
    simp only [mul_comm, mul_left_comm, mul_assoc]

def reverseCharacter {F : Boundary → Circle} {a b : ℤ}
    (c : BoundaryCharacter F a b) :
    BoundaryCharacter (F ∘ reverseAngular) (-a) b where
  correction := c.correction ∘ reverseAngular
  continuous_correction := c.continuous_correction.comp reverseAngular_continuous
  formula := by
    intro x
    change F (reverseAngular x)=x.1^(-a)*x.2^b*unitExp (c.correction (reverseAngular x))
    rw [c.formula]
    change (x.1⁻¹)^a*x.2^b*unitExp (c.correction (reverseAngular x))=_
    rw [inv_zpow,← zpow_neg]

/-- Reversing the source disk coordinate and inverting its meridional
character preserves degree +1 and reverses the longitudinal degree. -/
def reverseBoth {F : Boundary → Circle} {a b : ℤ} (c : BoundaryCharacter F a b) :
    BoundaryCharacter (fun x => (F (reverseAngular x))⁻¹) a (-b) := by
  simpa only [neg_neg] using invertCharacter (reverseCharacter c)

theorem normalized_reverse {F : Boundary → Circle}
    (c : BoundaryCharacter F 1 0) :
    Nonempty (BoundaryCharacter (fun x => (F (reverseAngular x))⁻¹) 1 0) := by
  simpa only [neg_zero] using (show Nonempty _ from ⟨reverseBoth c⟩)

theorem other_character_reverse {F : Boundary → Circle} {k : ℤ}
    (c : BoundaryCharacter F 0 k) :
    Nonempty (BoundaryCharacter (F ∘ reverseAngular) 0 k) := by
  simpa only [neg_zero] using (show Nonempty _ from ⟨reverseCharacter c⟩)

variable {X ι : Type*} [TopologicalSpace X]

def reverseTubes (L : FramedTubes X ι) : FramedTubes X ι where
  tube := fun i x => L.tube i (meridianReverse x)
  continuous_tube := fun i => (L.continuous_tube i).comp meridianReverse.continuous
  injective_tube := fun i => (L.injective_tube i).comp meridianReverse.injective
  component_of_eq := fun h => L.component_of_eq h
  interior_open := by
    intro i
    change IsOpen ((L.tube i ∘ meridianReverse) '' tubeInterior)
    rw [Set.image_comp,reverse_interior]
    exact L.interior_open i

theorem reverse_removed (L : FramedTubes X ι) : (reverseTubes L).removed=L.removed := by
  ext x
  rw [mem_removed,mem_removed]
  constructor
  · rintro ⟨i,t,ht,he⟩
    refine ⟨i,meridianReverse t,?_,he⟩
    change ‖(meridianReverse t).1.val‖<1
    rw [reverse_norm]
    exact ht
  · rintro ⟨i,t,ht,he⟩
    refine ⟨i,meridianReverse.symm t,?_,?_⟩
    · change ‖(meridianReverse.symm t).1.val‖<1
      rw [← reverse_norm (meridianReverse.symm t),meridianReverse.apply_symm_apply]
      exact ht
    · change L.tube i (meridianReverse (meridianReverse.symm t))=x
      rw [meridianReverse.apply_symm_apply]
      exact he

theorem reverse_tube_core (L : FramedTubes X ι) (i : ι) (v : Circle) :
    (reverseTubes L).tube i (zeroDisk,v)=L.tube i (zeroDisk,v) := by
  change L.tube i (meridianReverse (zeroDisk,v))=_
  rw [reverse_core]

#print axioms diskReverse
#print axioms meridianReverse
#print axioms reverse_interior
#print axioms reverseAngular_boundary
#print axioms invertCharacter
#print axioms reverseCharacter
#print axioms reverseBoth
#print axioms normalized_reverse
#print axioms other_character_reverse
#print axioms reverse_removed
#print axioms reverse_tube_core
end KnotGeometry.FramingOrientation
