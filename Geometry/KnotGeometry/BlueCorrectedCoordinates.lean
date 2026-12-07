import KnotGeometry.BlueCorrectedMeridian
import KnotGeometry.CoreFillingInnerCoordinates

/-! Read the actual nested blue tube in the original upper coordinates.
The closed blue tube is contained in the strict annulus; its image
under the first core surgery is exactly the angular exchange of its
whole parametrization. -/
noncomputable section
namespace KnotGeometry.BlueCorrectedCoordinates
open Set FramedTubes FramingCoordinates StereographicExterior PolygonCycle
open BlueSlideExterior BlueRadialAdmissible BlueDiskNeighborhood BlueCorrectedMeridian
open CoreTubeFilling CoreMeridianTube
open scoped Topology
set_option maxHeartbeats 2000000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

variable {E : Admissible} {R : Restriction E} (C : ClearSystem E R) (N : Corrected C)

def Qchart : RelativeChartMotion.Chart (X := Sphere3) (K := Torus) :=
  ⟨N.outer.tube (), N.outer.continuous_tube (), N.outer.injective_tube (),tubeInterior,N.outer.interior_open ()⟩

def bluePoint (t : Torus) : ↥(RelativeChartMotion.image (Qchart C N)) :=
  ⟨N.L.tube blueIndex t,by
    rcases t with ⟨z,w⟩
    exact ⟨(meridianDisk (N.radius z) (N.radius_pos z) (N.radius_lt z) w,N.longitude z),(N.exact_blue z w).symm⟩⟩

def blueCoord (t : Torus) : Torus := (RelativeChartMotion.chartHomeo (Qchart C N)).symm (bluePoint C N t)

theorem blueCoord_value (t : Torus) : N.outer.tube () (blueCoord C N t)=N.L.tube blueIndex t :=
  congrArg Subtype.val ((RelativeChartMotion.chartHomeo (Qchart C N)).apply_symm_apply (bluePoint C N t))

theorem blueCoord_continuous : Continuous (blueCoord C N) :=
  (RelativeChartMotion.chartHomeo (Qchart C N)).symm.continuous.comp ((N.L.continuous_tube blueIndex).subtype_mk _)

theorem blueCoord_injective : Function.Injective (blueCoord C N) := by
  intro t u h
  apply N.L.injective_tube blueIndex
  rw [← blueCoord_value C N t,← blueCoord_value C N u,h]

theorem blueCoord_open : IsOpen (blueCoord C N '' tubeInterior) := by
  have he : blueCoord C N '' tubeInterior = N.outer.tube () ⁻¹' (N.L.tube blueIndex '' tubeInterior) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,ht,(blueCoord_value C N t).symm⟩
    · rintro ⟨t,ht,hx⟩
      exact ⟨t,ht,N.outer.injective_tube () ((blueCoord_value C N t).trans hx)⟩
  rw [he]
  exact (N.L.interior_open blueIndex).preimage (N.outer.continuous_tube ())

def blueTube : FramedTubes Torus Unit where
  tube := fun _ => blueCoord C N
  continuous_tube := fun _ => blueCoord_continuous C N
  injective_tube := fun _ => blueCoord_injective C N
  component_of_eq := fun _ => Subsingleton.elim _ _
  interior_open := fun _ => blueCoord_open C N

theorem coord_exact (z : Disk) (w : Circle) :
    blueCoord C N (z,w)=(meridianDisk (N.radius z) (N.radius_pos z) (N.radius_lt z) w,N.longitude z) := by
  apply N.outer.injective_tube ()
  rw [blueCoord_value,N.exact_blue]

theorem inside (t : Torus) : ‖(blueCoord C N t).1.val‖<1 := by
  rcases t with ⟨z,w⟩
  rw [coord_exact,meridianDisk_norm]
  exact N.radius_lt z

theorem outside (t : Torus) : N.r<‖(blueCoord C N t).1.val‖ := by
  rcases t with ⟨z,w⟩
  rw [coord_exact,meridianDisk_norm]
  exact radius_outside C N z

def exchanged : FramedTubes Torus Unit :=
  meridianTube N.r N.pos N.lt_one (blueTube C N) (outside C N)

theorem exchanged_inside (t : Torus) : ‖((exchanged C N).tube () t).1.val‖<1 := by
  rw [exchanged,meridian_radius]
  exact inside C N t

theorem exchanged_outside (t : Torus) : N.r<‖((exchanged C N).tube () t).1.val‖ :=
  meridian_outside N.r N.pos N.lt_one (blueTube C N) (outside C N) t

theorem exchanged_inverse :
    meridianTube N.r N.pos N.lt_one (exchanged C N) (exchanged_outside C N)=blueTube C N := by
  apply IntrinsicFraming.tubes_eq_of_map
  funext i t
  cases i
  change (angularExchange N.r N.pos N.lt_one (meridianE N.r N.pos N.lt_one (blueTube C N) (outside C N) t)).val=_
  rw [exchange_meridian]
  rfl

/-- The local surgery model is now applied to the actual transported
blue parametrization, with no arbitrary reference parallel chosen. -/
def localFilling : Filled (DisjointPairFilling.pair
    (coreTube N.r N.pos N.lt_one)
    (meridianTube N.r N.pos N.lt_one (exchanged C N) (exchanged_outside C N))
    (core_disjoint_meridian N.r N.pos N.lt_one (exchanged C N) (exchanged_outside C N))) ≃ₜ Filled (exchanged C N) :=
  CoreMeridianCancellation.cancelToParallel N.r N.pos N.lt_one (exchanged C N) (exchanged_outside C N)

theorem local_boundary (b : Boundary) :
    ∃ p : Exterior (exchanged C N),p.val=fillingInclusion (swap b) ∧
      localFilling C N (Quot.mk _ (.inl (CoreMeridianCancellation.outerSource N.r N.pos N.lt_one
        (exchanged C N) (exchanged_outside C N) (exchanged_inside C N) b)))=Quot.mk _ (.inl p) :=
  CoreMeridianCancellation.cancel_outer_point N.r N.pos N.lt_one (exchanged C N) (exchanged_outside C N) (exchanged_inside C N) b

/-- The angular exchange is read on every normal section: the
exchanged tube is a product with the fixed longitude phase. -/
def crossSection (z : Disk) : Disk := diskOf (N.radius z • (N.longitude z).val) (by
  rw [norm_smul,Real.norm_of_nonneg (N.radius_pos z).le,circleNorm,mul_one]
  exact (N.radius_lt z).le)

theorem exchanged_product (z : Disk) (w : Circle) :
    (exchanged C N).tube () (z,w)=(crossSection C N z,BlueCorrectedMeridian.phase*w) := by
  have h := exchange_coordinates N.r N.pos N.lt_one (parallelE N.r N.pos N.lt_one (blueTube C N) (outside C N) (z,w))
  change ((exchanged C N).tube () (z,w)).1.val= _ ∧ ((exchanged C N).tube () (z,w)).2=_ at h
  have he : (parallelE N.r N.pos N.lt_one (blueTube C N) (outside C N) (z,w)).val=blueCoord C N (z,w) := rfl
  apply Prod.ext
  · apply Subtype.ext
    rw [h.1,he,coord_exact,meridianDisk_norm]
    rfl
  · rw [h.2]
    change SolidTorusExtension.unitFactor (blueCoord C N (z,w)).1.val _=BlueCorrectedMeridian.phase*w
    generalize_proofs hz
    have hv : (blueCoord C N (z,w)).1.val=N.radius z • (BlueCorrectedMeridian.phase*w).val := by rw [coord_exact]; rfl
    apply Subtype.ext
    change (blueCoord C N (z,w)).1.val/(‖(blueCoord C N (z,w)).1.val‖:ℂ)=(BlueCorrectedMeridian.phase*w).val
    rw [hv,norm_smul,Real.norm_of_nonneg (N.radius_pos z).le,circleNorm,mul_one,Complex.real_smul]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (N.radius_pos z).ne')

theorem crossSection_continuous : Continuous (crossSection C N) := by
  have h : crossSection C N=(fun z => ((exchanged C N).tube () (z,1)).1) := by funext z; rw [exchanged_product]
  rw [h]
  exact continuous_fst.comp (((exchanged C N).continuous_tube ()).comp (continuous_id.prodMk continuous_const))

theorem crossSection_injective : Function.Injective (crossSection C N) := by
  intro z y h
  have he : (exchanged C N).tube () (z,1)=(exchanged C N).tube () (y,1) := by rw [exchanged_product,exchanged_product,h]
  exact congrArg Prod.fst ((exchanged C N).injective_tube () he)

theorem crossSection_interior (z : Disk) : ‖(crossSection C N z).val‖<1 := by
  have h := exchanged_inside C N (z,1)
  rw [exchanged_product] at h
  exact h

theorem crossSection_open : IsOpen (crossSection C N '' {z : Disk | ‖z.val‖<1}) := by
  have he : crossSection C N '' {z : Disk | ‖z.val‖<1} = Prod.fst '' ((exchanged C N).tube () '' tubeInterior) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨(exchanged C N).tube () (z,1),⟨(z,1),hz,rfl⟩,?_⟩
      rw [exchanged_product]
    · rintro ⟨_,⟨⟨z,w⟩,hz,rfl⟩,rfl⟩
      rw [exchanged_product]
      exact ⟨z,hz,rfl⟩
  rw [he]
  exact isOpenMap_fst _ ((exchanged C N).interior_open ())

#print axioms coord_exact
#print axioms exchanged_product
#print axioms crossSection_continuous
#print axioms crossSection_injective
#print axioms crossSection_interior
#print axioms crossSection_open
#print axioms blueCoord_value
#print axioms blueCoord_continuous
#print axioms blueCoord_open
#print axioms blueTube
#print axioms outside
#print axioms exchanged_inside
#print axioms exchanged_inverse
#print axioms localFilling
#print axioms local_boundary
end KnotGeometry.BlueCorrectedCoordinates
