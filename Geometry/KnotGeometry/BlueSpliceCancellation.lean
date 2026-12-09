import KnotGeometry.BlueActualSpliceComparison

/-! Lift the full actual survivor comparison to the sphere. The framed
surgery equivalence transports the entire actual tube system and its
intrinsic coefficients, not merely the core sets. A comparison with
independently chosen target tube parametrizations is still necessary. -/
noncomputable section
namespace KnotGeometry.BlueSpliceCancellation
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open BlueActualDetour BlueRadialAdmissible BluePreferredSystem BlueNestedAssembly
open BlueBandSphereComparison BlueStandardBandCore BlueStandardSurvivor BlueStandardCancellation
open BlueSeparatedCore BlueRoundCoordinates SphereAmbientExtension IntrinsicFraming
open BlueSourceExhaustion BlueActualSpliceComparison BlueSpliceData
set_option maxHeartbeats 1500000

abbrev coreSet (L : FramedTubes Sphere3 J) (i : J) : Set Sphere3 :=
  range (fun w : Circle => L.tube i (zeroDisk,w))

theorem push_core (L : FramedTubes Sphere3 J) (H : Sphere3 ≃ₜ Sphere3) (i : J) :
    coreSet (L.push H) i=H '' coreSet L i := by
  change range (H ∘ fun w : Circle => L.tube i (zeroDisk,w))=_
  rw [range_comp]

theorem push_coefficient (L : FramedTubes Sphere3 J) (H : Sphere3 ≃ₜ Sphere3) (i : J) (n : ℤ)
    (h : HasCoefficient (single L i) n) : HasCoefficient (single (L.push H) i) n := by
  have he : single (L.push H) i=(single L i).push H := tubes_eq_of_map rfl
  rw [he]
  exact CoreExteriorFraming.coefficient_push _ _ _ h

theorem blueSphere_image (H : R3 ≃ₜ R3) (S : Set R3) :
    extend blueChart blueChart H '' (blueSphere '' S)=blueSphere '' (H '' S) :=
  extend_range _ _ _ _

/-- The actual standardized cancellation has a genuine ambient
comparison to both complete independent splice cores. -/
theorem sphere_comparison : ∃ H : Sphere3 ≃ₜ Sphere3,
    H '' (flatSphere '' standardBlack)=blueSphere '' component splice black ∧
    H '' (flatSphere '' trace 2)=blueSphere '' component splice red := by
  obtain ⟨F,hb,hr⟩ := BlueActualSpliceComparison.spatial_comparison
  let G := extend blueChart blueChart F
  refine ⟨separateSphere.trans G,?_,?_⟩
  · change (G ∘ separateSphere) '' (flatSphere '' standardBlack)=_
    rw [show (G ∘ separateSphere) '' (flatSphere '' standardBlack)=G '' (separateSphere '' (flatSphere '' standardBlack)) from
      (Set.image_image (G : Sphere3 → Sphere3) (separateSphere : Sphere3 → Sphere3) _).symm,
      separate_black,blueSphere_image,hb]
  · change (G ∘ separateSphere) '' (flatSphere '' trace 2)=_
    rw [show (G ∘ separateSphere) '' (flatSphere '' trace 2)=G '' (separateSphere '' (flatSphere '' trace 2)) from
      (Set.image_image (G : Sphere3 → Sphere3) (separateSphere : Sphere3 → Sphere3) _).symm,
      separate_red,blueSphere_image,hr]

/-- Actual A surgery is homeomorphic to surgery on a genuine framed
system on the independently certified splice, with the two intrinsic
coefficients. The output tubes are the transported actual tubes. -/
theorem actual_splice_cancellation_exists : ∃ (E : Admissible) (L : FramedTubes Sphere3 J),
    Nonempty (Filled (actual E.D) ≃ₜ Filled L) ∧
    coreSet L (.inl ())=blueSphere '' component splice black ∧
    coreSet L (.inr ())=blueSphere '' component splice red ∧
    HasCoefficient (single L (.inl ())) 0 ∧ HasCoefficient (single L (.inr ())) 1 := by
  obtain ⟨E,L,⟨F⟩,hb,hr,h0,h1⟩ := actual_standard_cancellation_exists
  obtain ⟨H,hH0,hH1⟩ := sphere_comparison
  refine ⟨E,L.push H,⟨F.trans (filledPush L H)⟩,?_,?_,push_coefficient L H _ _ h0,push_coefficient L H _ _ h1⟩
  · rw [push_core]
    change H '' coreSet L (.inl ())=_
    change coreSet L (.inl ())=flatSphere '' standardBlack at hb
    rw [hb,hH0]
  · rw [push_core]
    change H '' coreSet L (.inr ())=_
    change coreSet L (.inr ())=flatSphere '' trace 2 at hr
    rw [hr,hH1]

#print axioms push_core
#print axioms push_coefficient
#print axioms blueSphere_image
#print axioms sphere_comparison
#print axioms actual_splice_cancellation_exists
end KnotGeometry.BlueSpliceCancellation
