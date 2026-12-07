import KnotGeometry.BlueProductCancellation
import KnotGeometry.PolarSectionExtension

/-! Unconditional actual upper/blue meridian-pair cancellation at
m=0. The planar extension is obtained from the scalar stereographic
profile of the actual transported tube, rather than assumed. The
surviving two framed tubes are exactly the restricted band-sum source
lower and red tubes; their independent B comparison remains separate. -/
noncomputable section
namespace KnotGeometry.BlueActualCancellation
open Set FramedTubes FramingCoordinates StereographicExterior PolygonCycle
open BlueSlideExterior BlueRadialAdmissible BlueDiskNeighborhood BlueCorrectedMeridian BlueCorrectedCoordinates BlueCorrectedAssembly BlueProductCancellation
open BlueNestedAssembly (J labels)
open PolarSectionExtension
set_option maxHeartbeats 2500000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

variable {E : Admissible} {R : Restriction E} (C : ClearSystem E R)

theorem center_eq (N : Corrected C) (D : SectionData C N) : center D.f=N.radius zeroDisk := by
  have he := D.radius_eq zeroDisk
  have hr : BluePolarTube.rad D.k zeroDisk=1 := by simp [BluePolarTube.rad,normalRadius,zeroDisk,diskOf]
  have hh : BluePolarTube.ht D.k zeroDisk=0 := by simp [BluePolarTube.ht,zeroDisk,diskOf]
  rw [hr,hh] at he
  exact he.symm

theorem diskExtension_exists (N : Corrected C) (D : SectionData C N) : Nonempty (DiskExtension C N) := by
  have hc := center_eq C N D
  have hpos : 0<center D.f := by rw [hc]; exact N.radius_pos zeroDisk
  have hlt : center D.f<1 := by rw [hc]; exact N.radius_lt zeroDisk
  have hP (z : Disk) : (crossSection C N z).val=D.f (BluePolarTube.rad D.k z,BluePolarTube.ht D.k z) •
      (D.w₀*Circle.exp (D.κ*BluePolarTube.ht D.k z)).val := by
    change N.radius z • (N.longitude z).val=_
    rw [D.radius_eq,D.longitude_eq]
  obtain ⟨a,ha,ha',s,hs,hs',H,hH,he⟩ := disk_extension D.f D.κ D.w₀ D.continuous_f D.η D.η_pos D.strict_f hpos hlt D.κ_pos D.k D.k_pos D.k_lt (crossSection C N) hP
  exact ⟨⟨a,ha,ha',s,hs,hs',H,hH,he⟩⟩

/-- The survivor system is defined directly from the actual cleared
band-sum source, independently of any cancellation witness. -/
def survivors : FramedTubes Sphere3 J where
  tube := fun j => C.L.tube (labels (.inr j))
  continuous_tube := fun j => C.L.continuous_tube _
  injective_tube := fun j => C.L.injective_tube _
  component_of_eq := fun h => Sum.inr.inj (labels.injective (C.L.component_of_eq h))
  interior_open := fun j => C.L.interior_open _

theorem retained_eq (N : Corrected C) : retained C N=survivors C := by
  apply FramedTubeRestriction.eq_of_tubes
  funext j t
  rcases j with ⟨⟩|⟨⟩
  · exact N.lower_exact t
  · exact N.red_exact t

/-- Actual A surgery is homeomorphic to surgery on the actual two
surviving parametrized tubes. No planar extension hypothesis remains. -/
theorem cancellation (C : ClearSystem E R) : Nonempty (Filled (BlueActualDetour.actual E.D) ≃ₜ Filled (survivors C)) := by
  obtain ⟨N,⟨D⟩⟩ := corrected_profile_exists C
  obtain ⟨A⟩ := diskExtension_exists C N D
  exact ⟨(actualCancellation C N A).trans (FramedTubeRestriction.filledEq (retained_eq C N))⟩

theorem actual_cancellation_exists : ∃ (E : Admissible) (R : Restriction E) (C : ClearSystem E R),
    Nonempty (Filled (BlueActualDetour.actual E.D) ≃ₜ Filled (survivors C)) := by
  obtain ⟨E,R,⟨C⟩⟩ := clear_exists
  exact ⟨E,R,C,cancellation C⟩

#print axioms center_eq
#print axioms diskExtension_exists
#print axioms retained_eq
#print axioms cancellation
#print axioms actual_cancellation_exists
end KnotGeometry.BlueActualCancellation
