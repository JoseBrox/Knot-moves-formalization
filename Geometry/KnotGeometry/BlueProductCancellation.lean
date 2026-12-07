import KnotGeometry.BlueCorrectedAssembly
import KnotGeometry.ProductParallelFilling

/-! Assemble the actual two-stage blue cancellation relative to both
retained framed tubes, conditional only on a planar disk-extension
witness for the explicit exchanged section. The remaining hypothesis
is about a concrete disk map, not a surgery equivalence or link type. -/
noncomputable section
namespace KnotGeometry.BlueProductCancellation
open Set FramedTubes FramingCoordinates StereographicExterior PolygonCycle
open BlueSlideExterior BlueRadialAdmissible BlueDiskNeighborhood BlueCorrectedMeridian BlueCorrectedCoordinates BlueCorrectedAssembly
open CoreTubeFilling LocalTubeCancellation
open BlueNestedAssembly (J)
open scoped Topology
set_option maxHeartbeats 2500000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

variable {E : Admissible} {R : Restriction E} (C : ClearSystem E R) (N : Corrected C)

/-- A boundary-fixed disk extension of any smaller radial restriction
of the actual section. This is the precise outstanding local geometric
witness; it is not assumed to exist. -/
structure DiskExtension where
  a : ℝ
  pos : 0<a
  lt_one : a<1
  s : ℝ
  spos : 0<s
  slt : s<1
  H : Disk ≃ₜ Disk
  fixed : ∀ w : Circle,H (asDisk w)=asDisk w
  section_exact : ∀ z,H (scaledDisk s spos slt z)=crossSection C N (scaledDisk a pos lt_one z)

variable (A : DiskExtension C N)

def parallelRestore : Filled (exchanged C N) ≃ₜ Torus :=
  ProductParallelFilling.filling (exchanged C N) (crossSection C N) BlueCorrectedMeridian.phase
    (exchanged_product C N) A.a A.pos A.lt_one A.s A.spos A.slt A.H A.section_exact

theorem parallel_boundary (b : Boundary) : parallelRestore C N A (boundaryAfter C N b)=fillingInclusion b := by
  change parallelRestore C N A (Quot.mk _ (.inl (innerAttach (exchanged C N) (exchanged_interior C N) (swap b))))=_
  unfold parallelRestore
  have h := ProductParallelFilling.filling_boundary (exchanged C N) (crossSection C N) BlueCorrectedMeridian.phase
    (exchanged_product C N) A.a A.pos A.lt_one A.s A.spos A.slt A.H A.fixed A.section_exact (swap b)
    (innerAttach (exchanged C N) (exchanged_interior C N) (swap b)) rfl
  exact h.trans (congrArg fillingInclusion (by rcases b with ⟨u,v⟩; rfl))

def restoredLocal : AfterLocal C N ≃ₜ Exterior (retained C N) :=
  (changeGluingBoth (outerAttach N.outer ((retained C N).removed) (outside_cut C N)) (boundaryAfter C N)
    (outerAttach N.outer ((retained C N).removed) (outside_cut C N)) fillingInclusion
    (Homeomorph.refl _) (parallelRestore C N A) (Equiv.refl Boundary) (fun _ => rfl) (parallel_boundary C N A)).trans
    (outerRestore N.outer ((retained C N).removed) (outside_cut C N) (retained C N).removed_open)

theorem restored_port (b : Port J) : restoredLocal C N A (afterPort C N b)=(retained C N).surgeryAttach b := by
  apply Subtype.ext
  rfl

/-- Actual A surgery is homeomorphic to surgery on exactly the two
retained framed tubes, with their original transported parametrizations,
provided the concrete planar extension witness is constructed. -/
def actualCancellation : Filled (BlueActualDetour.actual E.D) ≃ₜ Filled (retained C N) :=
  (actualReduction C N).trans
    (changeGluingBetween (afterPort C N) (retained C N).surgeryAttach pieceInclusion
      (restoredLocal C N A) (restored_port C N A))

#print axioms parallelRestore
#print axioms parallel_boundary
#print axioms restoredLocal
#print axioms restored_port
#print axioms actualCancellation
end KnotGeometry.BlueProductCancellation
