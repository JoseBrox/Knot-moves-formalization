import KnotGeometry.StereographicExterior
import KnotGeometry.FramedUnknot
import KnotGeometry.FramingCoordinates

/-!
The actual round coordinate unknot has a product normal tube in S³.
Its product longitude bounds a disk in the exterior. Reframing by +1
gives a genuine framed tube, and its surgery quotient is identified
with the already verified +1 filling.

The natural attaching coordinates are (v,v*u). The canonical filling
used in Surgery.lean has coordinates (v*u,v). We do not confuse the
two parametrizations: the explicitly extended change of coordinates
on the filling piece is (v,u) ↦ (v*u,u⁻¹).
-/
noncomputable section
namespace KnotGeometry.SphericalRedTube
open Set FramedTubes StereographicExterior FramingCoordinates

structure Radii where
  r : ℝ
  s : ℝ
  r_pos : 0<r
  r_lt : r<1
  s_pos : 0<s
  s_lt : s<1
  sum_sq : r^2+s^2=1

def radii (r : ℝ) (hr : 0<r) (hr' : r<1) : Radii := by
  have hn : 0<1-r^2 := by nlinarith [mul_pos (sub_pos.mpr hr') (show 0<1+r by linarith)]
  have hs : Real.sqrt (1-r^2)^2=1-r^2 := Real.sq_sqrt hn.le
  refine ⟨r,Real.sqrt (1-r^2),hr,hr',Real.sqrt_pos.2 hn,?_,by linarith⟩
  have hp := Real.sqrt_nonneg (1-r^2)
  by_contra h
  push_neg at h
  nlinarith [sq_pos_of_pos hr,mul_nonneg (sub_nonneg.mpr h)
    (show 0≤Real.sqrt (1-r^2)+1 by positivity)]

def swapSphere : Sphere3 ≃ₜ Sphere3 where
  toFun := fun p => ⟨(p.val.2,p.val.1),by simpa [sumSq,add_comm] using p.property⟩
  invFun := fun p => ⟨(p.val.2,p.val.1),by simpa [sumSq,add_comm] using p.property⟩
  left_inv := by intro p; exact Subtype.ext rfl
  right_inv := by intro p; exact Subtype.ext rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_snd.comp continuous_subtype_val).prodMk
      (continuous_fst.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_snd.comp continuous_subtype_val).prodMk
      (continuous_fst.comp continuous_subtype_val)

def tubeMap (R : Radii) (t : Torus) : Sphere3 :=
  swapSphere (capFrom R.s R.s_pos R.s_lt t).val

theorem tube_coordinates (R : Radii) (t : Torus) :
    (tubeMap R t).val = (normalRadius R.s t.1.val • t.2.val,R.s • t.1.val) := rfl

theorem tube_continuous (R : Radii) : Continuous (tubeMap R) :=
  swapSphere.continuous.comp (continuous_subtype_val.comp (capFrom_continuous R.s R.s_pos R.s_lt))

theorem tube_injective (R : Radii) : Function.Injective (tubeMap R) :=
  swapSphere.injective.comp (Subtype.val_injective.comp
    (StereographicExterior.exteriorHomeo R.s R.s_pos R.s_lt).symm.injective)

theorem tube_second_norm (R : Radii) (t : Torus) :
    ‖(tubeMap R t).val.2‖=R.s*‖t.1.val‖ := by
  rw [tube_coordinates,norm_smul,Real.norm_of_nonneg R.s_pos.le]

theorem tube_interior (R : Radii) :
    tubeMap R '' tubeInterior = {p : Sphere3 | ‖p.val.2‖<R.s} := by
  ext p
  constructor
  · rintro ⟨t,ht,rfl⟩
    change ‖t.1.val‖<1 at ht
    change ‖(tubeMap R t).val.2‖<R.s
    rw [tube_second_norm]
    simpa only [mul_one] using mul_lt_mul_of_pos_left ht R.s_pos
  · intro hp
    change ‖p.val.2‖<R.s at hp
    let x : Cap R.s := ⟨swapSphere p,hp.le⟩
    let t := capTo R.s R.s_pos R.s_lt x
    refine ⟨t,?_,?_⟩
    · change ‖R.s⁻¹ • p.val.2‖<1
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr R.s_pos.le),← div_eq_inv_mul]
      exact (div_lt_one R.s_pos).mpr hp
    · change swapSphere (capFrom R.s R.s_pos R.s_lt
        (capTo R.s R.s_pos R.s_lt x)).val=p
      rw [capFrom_to]
      exact Subtype.ext rfl

/-- An actual product-framed embedded tube in the Euclidean unit sphere. -/
def productTube (R : Radii) : FramedTubes Sphere3 Unit where
  tube := fun _ => tubeMap R
  continuous_tube := fun _ => tube_continuous R
  injective_tube := fun _ => tube_injective R
  component_of_eq := fun _ => Subsingleton.elim _ _
  interior_open := by
    intro i
    change IsOpen (tubeMap R '' tubeInterior)
    rw [tube_interior]
    exact isOpen_lt ((continuous_snd.comp continuous_subtype_val).norm) continuous_const

theorem product_removed (R : Radii) (p : Sphere3) :
    p ∈ (productTube R).removed ↔ ‖p.val.2‖<R.s := by
  rw [mem_removed]
  constructor
  · rintro ⟨i,t,ht,he⟩
    have hh : p ∈ tubeMap R '' tubeInterior := ⟨t,ht,he⟩
    rw [tube_interior] at hh
    exact hh
  · intro h
    have hh : p ∈ tubeMap R '' tubeInterior := by
      rw [tube_interior]
      exact h
    obtain ⟨t,ht,he⟩ := hh
    exact ⟨(),t,ht,he⟩

theorem exterior_criterion (R : Radii) (p : Sphere3) :
    p ∉ (productTube R).removed ↔ ‖p.val.1‖≤R.r := by
  rw [product_removed,not_lt]
  have he := p.property
  unfold sumSq at he
  have h₁ := norm_nonneg p.val.1
  have h₂ := norm_nonneg p.val.2
  have hR := R.sum_sq
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    have ha := mul_pos (sub_pos.mpr hn) (show 0<‖p.val.1‖+R.r by linarith [R.r_pos])
    have hb := mul_nonneg (sub_nonneg.mpr h)
      (show 0≤‖p.val.2‖+R.s by linarith [R.s_pos])
    nlinarith
  · intro h
    by_contra hn
    push_neg at hn
    have ha := mul_nonneg (sub_nonneg.mpr h)
      (show 0≤R.r+‖p.val.1‖ by linarith [R.r_pos])
    have hb := mul_pos (sub_pos.mpr hn)
      (show 0<R.s+‖p.val.2‖ by linarith [R.s_pos])
    nlinarith

def plusTube (R : Radii) : FramedTubes Sphere3 Unit :=
  reframe (productTube R) (fun _ => 1)

theorem plus_exterior_criterion (R : Radii) (p : Sphere3) :
    p ∉ (plusTube R).removed ↔ ‖p.val.1‖≤R.r := by
  rw [plusTube,reframe_removed]
  exact exterior_criterion R p

def capOfExterior (R : Radii) (L : FramedTubes Sphere3 Unit)
    (h : ∀ p : Sphere3,p∉L.removed ↔ ‖p.val.1‖≤R.r) : Exterior L ≃ₜ Cap R.r where
  toFun := fun p => ⟨p.val,(h _).mp p.property⟩
  invFun := fun p => ⟨p.val,(h _).mpr p.property⟩
  left_inv := by intro p; rfl
  right_inv := by intro p; rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def productExterior (R : Radii) : Exterior (productTube R) ≃ₜ Torus :=
  (capOfExterior R (productTube R) (exterior_criterion R)).trans
    (StereographicExterior.exteriorHomeo R.r R.r_pos R.r_lt)

def plusExterior (R : Radii) : Exterior (plusTube R) ≃ₜ Torus :=
  (capOfExterior R (plusTube R) (plus_exterior_criterion R)).trans
    (StereographicExterior.exteriorHomeo R.r R.r_pos R.r_lt)

theorem boundary_radius (R : Radii) (u : Circle) : normalRadius R.s u.val=R.r := by
  unfold normalRadius
  rw [norm_smul,Real.norm_of_nonneg R.s_pos.le,circleNorm,mul_one,
    show 1-R.s^2=R.r^2 by linarith [R.sum_sq],Real.sqrt_sq R.r_pos.le]

theorem tube_boundary (R : Radii) (u v : Circle) :
    ((productTube R).tube () (asDisk u,v)).val=(R.r • v.val,R.s • u.val) := by
  change (normalRadius R.s u.val • v.val,R.s • u.val)=_
  rw [boundary_radius]

theorem cap_boundary (R : Radii) (p : Cap R.r) (u v : Circle)
    (h : p.val.val=(R.r • v.val,R.s • u.val)) :
    StereographicExterior.exteriorHomeo R.r R.r_pos R.r_lt p=(asDisk v,u) := by
  apply Prod.ext
  · apply Subtype.ext
    change R.r⁻¹ • p.val.val.1=v.val
    rw [h,smul_smul,inv_mul_cancel₀ R.r_pos.ne',one_smul]
  · apply Subtype.ext
    change p.val.val.2/(‖p.val.val.2‖:ℂ)=u.val
    rw [h]
    change (R.s • u.val)/(‖R.s • u.val‖:ℂ)=u.val
    rw [norm_smul,Real.norm_of_nonneg R.s_pos.le,circleNorm,mul_one,Complex.real_smul]
    have hn : (R.s:ℂ) ≠ 0 := by exact_mod_cast R.s_pos.ne'
    field_simp [hn]

theorem product_boundary_coordinates (R : Radii) (u v : Circle) :
    productExterior R ((productTube R).originalAttach ((),(u,v)))=(asDisk v,u) := by
  apply cap_boundary R _ u v
  exact tube_boundary R u v

/-- The product longitude actually bounds this exterior disk. -/
def preferredDisk (R : Radii) (z : Disk) : Exterior (productTube R) :=
  (productExterior R).symm (z,1)

theorem preferredDisk_continuous (R : Radii) : Continuous (preferredDisk R) :=
  (productExterior R).symm.continuous.comp (continuous_id.prodMk continuous_const)

theorem preferredDisk_injective (R : Radii) : Function.Injective (preferredDisk R) := by
  intro z w h
  exact congrArg Prod.fst ((productExterior R).symm.injective h)

theorem preferredDisk_boundary (R : Radii) (v : Circle) :
    preferredDisk R (asDisk v)=(productTube R).originalAttach ((),(1,v)) := by
  apply (productExterior R).injective
  change productExterior R ((productExterior R).symm (asDisk v,1))=_
  rw [Homeomorph.apply_symm_apply,product_boundary_coordinates]

/-- The actual +1 tube's original normal coordinate is rotated once.
    Its natural surgery attachment is (v,v*u) in exterior coordinates. -/
theorem natural_plus_coordinates (R : Radii) (v u : Circle) :
    plusExterior R ((plusTube R).surgeryAttach ((),(v,u)))=(asDisk v,v*u) := by
  apply cap_boundary R _ (v*u) v
  change ((plusTube R).surgeryAttach ((),(v,u))).val.val=_
  have h := reframe_attach (productTube R) (fun _ : Unit => (1:ℤ)) () v u
  change ((plusTube R).surgeryAttach ((),(v,u))).val =
    (productTube R).tube () (asDisk (v^(1:ℤ)*u),v) at h
  rw [h,zpow_one]
  exact tube_boundary R (v*u) v

def invCircle : Circle ≃ₜ Circle where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv
  continuous_toFun := continuous_inv
  continuous_invFun := continuous_inv

def fillingChange : Torus ≃ₜ Torus :=
  (rotation 1).trans ((Homeomorph.refl Disk).prodCongr invCircle)

def boundaryChange (b : Boundary) : Boundary := (b.1*b.2,b.2⁻¹)

theorem boundaryChange_involutive (b : Boundary) :
    boundaryChange (boundaryChange b)=b := by
  apply Prod.ext
  · change b.1*b.2*b.2⁻¹=b.1
    rw [mul_assoc,mul_inv_cancel,mul_one]
  · exact inv_inv _

theorem fillingChange_boundary (b : Boundary) :
    fillingChange (fillingInclusion b)=fillingInclusion (boundaryChange b) := by
  apply Prod.ext
  · apply Subtype.ext
    change (rotation 1 (fillingInclusion b)).1.val=((b.1*b.2 : Circle):ℂ)
    rw [(rotation_coordinates 1 (fillingInclusion b)).1]
    change ((b.2^(1:ℤ) : Circle):ℂ)*b.1.val=((b.1*b.2 : Circle):ℂ)
    rw [zpow_one,Circle.coe_mul,mul_comm]
  · rfl

theorem plusOne_reparam (v u : Circle) :
    plusOne (boundaryChange (v,u))=(asDisk v,v*u) := by
  apply Prod.ext
  · apply Subtype.ext
    change ((v*u : Circle):ℂ)*((u⁻¹ : Circle):ℂ)=v.val
    rw [← Circle.coe_mul,mul_assoc,mul_inv_cancel,mul_one]
  · rfl

def portChange : Port Unit ≃ Boundary where
  toFun := fun b => boundaryChange b.2
  invFun := fun b => ((),boundaryChange b)
  left_inv := by intro b; exact Prod.ext (Subsingleton.elim _ _) (boundaryChange_involutive _)
  right_inv := boundaryChange_involutive

theorem exterior_seam (R : Radii) (b : Port Unit) :
    plusExterior R ((plusTube R).surgeryAttach b)=plusOne (portChange b) := by
  rcases b with ⟨⟨⟩,v,u⟩
  rw [natural_plus_coordinates]
  exact (plusOne_reparam v u).symm

theorem filling_seam (b : Port Unit) :
    (FramedUnknot.pieceHomeo.trans fillingChange) (pieceInclusion b)=
      fillingInclusion (portChange b) := fillingChange_boundary b.2

/-- Actual +1 surgery on this tube in S³, with the explicit extension
    of the change in filling coordinates. -/
def plusTubeFilling (R : Radii) : Filled (plusTube R) ≃ₜ Filling plusOne :=
  changeGluingBoth _ _ _ _ (plusExterior R)
    (FramedUnknot.pieceHomeo.trans fillingChange) portChange
    (exterior_seam R) filling_seam

def plusTubeSphere (R : Radii) : Filled (plusTube R) ≃ₜ Sphere3 :=
  (plusTubeFilling R).trans plusOneSphere

#print axioms radii
#print axioms productTube
#print axioms exterior_criterion
#print axioms plusExterior
#print axioms tube_boundary
#print axioms preferredDisk_continuous
#print axioms preferredDisk_injective
#print axioms preferredDisk_boundary
#print axioms natural_plus_coordinates
#print axioms fillingChange_boundary
#print axioms plusOne_reparam
#print axioms plusTubeFilling
#print axioms plusTubeSphere
end KnotGeometry.SphericalRedTube
