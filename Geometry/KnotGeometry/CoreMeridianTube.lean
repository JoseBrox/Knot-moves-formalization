import KnotGeometry.CoreTubeFilling

/-! A genuinely embedded second tube in the original solid torus:
pull an interior parallel tube back through the angular exchange
on the exterior of a smaller core tube. When the parallel tube's
core has constant disk coordinate, the pulled-back core is exactly
a meridian circle, with its normal tube carried by the exchange.
The simultaneous filling comparison is a separate module. -/
noncomputable section
namespace KnotGeometry.CoreMeridianTube
open Set FramedTubes CoreTubeFilling FramingCoordinates

variable (r : ℝ) (hr : 0<r) (hr' : r<1)

def strictSet : Set Torus := {x | r<‖x.1.val‖}
abbrev Strict := ↥(strictSet r)

theorem strict_open : IsOpen (strictSet r) :=
  isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst).norm

def strictToE (x : Strict r) : E r hr hr' :=
  ⟨x.val,fun hp => (not_lt_of_ge x.property.le) ((core_removed r hr hr' _).mp hp)⟩

theorem strictToE_continuous : Continuous (strictToE r hr hr') :=
  continuous_subtype_val.subtype_mk _

def strictMap (x : Strict r) : Strict r :=
  ⟨(angularExchange r hr hr' (strictToE r hr hr' x)).val,by
    change r<‖(angularExchange r hr hr' (strictToE r hr hr' x)).val.1.val‖
    rw [exchange_radius]
    exact x.property⟩

theorem strictMap_involutive (x : Strict r) :
    strictMap r hr hr' (strictMap r hr hr' x)=x := by
  apply Subtype.ext
  change (angularExchange r hr hr' (angularExchange r hr hr' (strictToE r hr hr' x))).val=x.val
  rw [exchange_involutive]
  rfl

theorem strictMap_continuous : Continuous (strictMap r hr hr') :=
  (continuous_subtype_val.comp ((exchange_continuous r hr hr').comp
    (strictToE_continuous r hr hr'))).subtype_mk _

def strictExchange : Strict r ≃ₜ Strict r where
  toFun := strictMap r hr hr'
  invFun := strictMap r hr hr'
  left_inv := strictMap_involutive r hr hr'
  right_inv := strictMap_involutive r hr hr'
  continuous_toFun := strictMap_continuous r hr hr'
  continuous_invFun := strictMap_continuous r hr hr'

variable (P : FramedTubes Torus Unit)
variable (hP : ∀ x : Torus,r<‖(P.tube () x).1.val‖)

def strictTube (x : Torus) : Strict r := ⟨P.tube () x,hP x⟩

theorem strictTube_continuous : Continuous (strictTube r P hP) :=
  (P.continuous_tube ()).subtype_mk _

theorem strictTube_injective : Function.Injective (strictTube r P hP) := by
  intro x y he
  exact P.injective_tube () (congrArg Subtype.val he)

theorem strictTube_open : IsOpen (strictTube r P hP '' tubeInterior) := by
  have he : strictTube r P hP '' tubeInterior =
      Subtype.val ⁻¹' (P.tube () '' tubeInterior) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y,hy,rfl⟩
    · rintro ⟨y,hy,he⟩
      exact ⟨y,hy,Subtype.ext he⟩
  rw [he]
  exact (P.interior_open ()).preimage continuous_subtype_val

def meridianMap (x : Torus) : Torus :=
  (strictExchange r hr hr' (strictTube r P hP x)).val

theorem meridianMap_continuous : Continuous (meridianMap r hr hr' P hP) :=
  continuous_subtype_val.comp ((strictExchange r hr hr').continuous.comp
    (strictTube_continuous r P hP))

theorem meridianMap_injective : Function.Injective (meridianMap r hr hr' P hP) :=
  Subtype.val_injective.comp ((strictExchange r hr hr').injective.comp
    (strictTube_injective r P hP))

theorem meridianMap_open : IsOpen (meridianMap r hr hr' P hP '' tubeInterior) := by
  have he : meridianMap r hr hr' P hP '' tubeInterior =
      Subtype.val '' (strictExchange r hr hr' '' (strictTube r P hP '' tubeInterior)) := by
    rw [Set.image_image,Set.image_image]
    rfl
  rw [he]
  exact (strict_open r).isOpenMap_subtype_val _
    ((strictExchange r hr hr').isOpenMap _ (strictTube_open r P hP))

def meridianTube : FramedTubes Torus Unit where
  tube := fun _ => meridianMap r hr hr' P hP
  continuous_tube := fun _ => meridianMap_continuous r hr hr' P hP
  injective_tube := fun _ => meridianMap_injective r hr hr' P hP
  component_of_eq := fun _ => Subsingleton.elim _ _
  interior_open := fun _ => meridianMap_open r hr hr' P hP

theorem meridian_radius (x : Torus) :
    ‖((meridianTube r hr hr' P hP).tube () x).1.val‖=‖(P.tube () x).1.val‖ :=
  exchange_radius r hr hr' (strictToE r hr hr' (strictTube r P hP x))

theorem meridian_outside (x : Torus) :
    r<‖((meridianTube r hr hr' P hP).tube () x).1.val‖ := by
  rw [meridian_radius]
  exact hP x

theorem core_radius_le (x : Torus) : ‖((coreTube r hr hr').tube () x).1.val‖≤r := by
  change ‖(scaledDisk r hr hr' x.1).val‖≤r
  rw [scaledDisk_norm]
  exact mul_le_of_le_one_right hr.le (diskNorm x.1)

theorem core_disjoint_meridian (x y : Torus) :
    (coreTube r hr hr').tube () x≠(meridianTube r hr hr' P hP).tube () y := by
  intro he
  have h := core_radius_le r hr hr' x
  rw [he] at h
  exact (not_le_of_gt (meridian_outside r hr hr' P hP y)) h

include hP in
theorem core_disjoint_parallel (x y : Torus) :
    (coreTube r hr hr').tube () x≠P.tube () y := by
  intro he
  have h := core_radius_le r hr hr' x
  rw [he] at h
  exact (not_le_of_gt (hP y)) h

def parallelE (x : Torus) : E r hr hr' := strictToE r hr hr' (strictTube r P hP x)

def meridianE (x : Torus) : E r hr hr' :=
  ⟨(meridianTube r hr hr' P hP).tube () x,
    fun hp => (not_lt_of_ge (meridian_outside r hr hr' P hP x).le)
      ((core_removed r hr hr' _).mp hp)⟩

theorem exchange_parallel (x : Torus) :
    angularExchange r hr hr' (parallelE r hr hr' P hP x)=meridianE r hr hr' P hP x := by
  apply Subtype.ext
  rfl

theorem exchange_meridian (x : Torus) :
    angularExchange r hr hr' (meridianE r hr hr' P hP x)=parallelE r hr hr' P hP x := by
  rw [← exchange_parallel,exchange_involutive]

/-- A fixed disk coordinate of the parallel core becomes a constant
longitude and a complete circular meridian in the original torus. -/
theorem meridian_core_coordinates (z : Disk)
    (hz : ∀ w : Circle,P.tube () (zeroDisk,w)=(z,w))
    (w : Circle) :
    ((meridianTube r hr hr' P hP).tube () (zeroDisk,w)).1.val=‖z.val‖ • w.val ∧
    ((meridianTube r hr hr' P hP).tube () (zeroDisk,w)).2=
      exteriorUnit r hr hr' (parallelE r hr hr' P hP (zeroDisk,1)) := by
  have he (v : Circle) : (parallelE r hr hr' P hP (zeroDisk,v)).val=(z,v) := hz v
  constructor
  · have hh := (exchange_coordinates r hr hr' (parallelE r hr hr' P hP (zeroDisk,w))).1
    change (meridianE r hr hr' P hP (zeroDisk,w)).val.1.val=_
    rw [← exchange_parallel]
    rw [hh,he]
  · change (meridianE r hr hr' P hP (zeroDisk,w)).val.2=_
    rw [← exchange_parallel,(exchange_coordinates r hr hr' _).2]
    apply Subtype.ext
    change (parallelE r hr hr' P hP (zeroDisk,w)).val.1.val /
        (‖(parallelE r hr hr' P hP (zeroDisk,w)).val.1.val‖:ℂ)=
      (parallelE r hr hr' P hP (zeroDisk,1)).val.1.val /
        (‖(parallelE r hr hr' P hP (zeroDisk,1)).val.1.val‖:ℂ)
    rw [he,he]

#print axioms strictExchange
#print axioms strictTube_open
#print axioms meridianMap_open
#print axioms meridianTube
#print axioms meridian_radius
#print axioms core_disjoint_meridian
#print axioms core_disjoint_parallel
#print axioms exchange_parallel
#print axioms exchange_meridian
#print axioms meridian_core_coordinates
end KnotGeometry.CoreMeridianTube
