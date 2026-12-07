import KnotGeometry.BlueNestedPair
import KnotGeometry.CoreFillingInnerCoordinates

/-! Read the actual nested blue tube in the original upper coordinates.
The closed blue tube is contained in the strict annulus; its image
under the first core surgery is exactly the angular exchange of its
whole parametrization. -/
noncomputable section
namespace KnotGeometry.BlueNestedCoordinates
open Set FramedTubes FramingCoordinates StereographicExterior PolygonCycle
open BlueSlideExterior BlueRadialAdmissible BlueDiskNeighborhood BlueNestedPair
open CoreTubeFilling CoreMeridianTube
open scoped Topology
set_option maxHeartbeats 2000000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

variable {E : Admissible} {R : Restriction E} (C : ClearSystem E R) (N : Nested C)

def Qchart : RelativeChartMotion.Chart (X := Sphere3) (K := Torus) :=
  ⟨(Q C).tube (), (Q C).continuous_tube (), (Q C).injective_tube (),tubeInterior,(Q C).interior_open ()⟩

def bluePoint (t : Torus) : ↥(RelativeChartMotion.image (Qchart C)) :=
  ⟨N.L.tube blueIndex t,by
    obtain ⟨x,_,hx⟩ := N.blue_inside t
    exact ⟨x,hx⟩⟩

def blueCoord (t : Torus) : Torus := (RelativeChartMotion.chartHomeo (Qchart C)).symm (bluePoint C N t)

theorem blueCoord_value (t : Torus) : (Q C).tube () (blueCoord C N t)=N.L.tube blueIndex t :=
  congrArg Subtype.val ((RelativeChartMotion.chartHomeo (Qchart C)).apply_symm_apply (bluePoint C N t))

theorem blueCoord_continuous : Continuous (blueCoord C N) :=
  (RelativeChartMotion.chartHomeo (Qchart C)).symm.continuous.comp ((N.L.continuous_tube blueIndex).subtype_mk _)

theorem blueCoord_injective : Function.Injective (blueCoord C N) := by
  intro t u h
  apply N.L.injective_tube blueIndex
  rw [← blueCoord_value C N t,← blueCoord_value C N u,h]

theorem blueCoord_open : IsOpen (blueCoord C N '' tubeInterior) := by
  have he : blueCoord C N '' tubeInterior = (Q C).tube () ⁻¹' (N.L.tube blueIndex '' tubeInterior) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,ht,(blueCoord_value C N t).symm⟩
    · rintro ⟨t,ht,hx⟩
      exact ⟨t,ht,(Q C).injective_tube () ((blueCoord_value C N t).trans hx)⟩
  rw [he]
  exact (N.L.interior_open blueIndex).preimage ((Q C).continuous_tube ())

def blueTube : FramedTubes Torus Unit where
  tube := fun _ => blueCoord C N
  continuous_tube := fun _ => blueCoord_continuous C N
  injective_tube := fun _ => blueCoord_injective C N
  component_of_eq := fun _ => Subsingleton.elim _ _
  interior_open := fun _ => blueCoord_open C N

theorem inside (t : Torus) : ‖(blueCoord C N t).1.val‖<1 := by
  obtain ⟨x,hx,he⟩ := N.blue_inside t
  have h : x=blueCoord C N t := (Q C).injective_tube () (he.trans (blueCoord_value C N t).symm)
  exact h ▸ hx

/-- The boundary of the small upper tube is also excluded; the strict
inequality is essential for the full meridian exchange. -/
theorem outside (t : Torus) : N.r<‖(blueCoord C N t).1.val‖ := by
  by_contra! h
  let x := blueCoord C N t
  have hn : ‖N.r⁻¹ • x.1.val‖≤1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr N.pos.le),← div_eq_inv_mul]
    exact (div_le_one N.pos).mpr h
  let y : Torus := (diskOf (N.r⁻¹ • x.1.val) hn,x.2)
  have he : coreMap N.r N.pos N.lt_one y=x := by
    apply Prod.ext
    · apply Subtype.ext
      change N.r • (N.r⁻¹ • x.1.val)=x.1.val
      rw [smul_smul,mul_inv_cancel₀ N.pos.ne',one_smul]
    · rfl
  have hh : N.L.tube BlueDiskNeighborhood.upperIndex y=N.L.tube blueIndex t := by
    rw [N.upper_concentric,he,blueCoord_value]
  exact (by decide : BlueDiskNeighborhood.upperIndex≠blueIndex) (N.L.component_of_eq hh)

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

#print axioms blueCoord_value
#print axioms blueCoord_continuous
#print axioms blueCoord_open
#print axioms blueTube
#print axioms outside
#print axioms exchanged_inside
#print axioms exchanged_inverse
#print axioms localFilling
#print axioms local_boundary
end KnotGeometry.BlueNestedCoordinates
