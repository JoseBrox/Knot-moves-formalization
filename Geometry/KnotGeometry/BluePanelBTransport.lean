import KnotGeometry.BlueSpliceCancellation
import KnotGeometry.BlueSpliceGraphMatching

/-! Compose the actual sphere-level framed splice cancellation with a
marked ambient comparison of the two independently defined polygons.
The final instantiation uses BlueMeshAmbient.spatial_comparison, whose
large generated dependencies are built separately. -/
noncomputable section
namespace KnotGeometry.BluePanelBTransport
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates Figure2Realizations
open BlueActualDetour BlueRadialAdmissible BluePreferredSystem BlueNestedAssembly
open BlueRoundCoordinates SphereAmbientExtension IntrinsicFraming
open BlueSourceExhaustion BlueActualSpliceComparison BlueSpliceCancellation BlueSpliceData
open BlueSpliceGraphMatching MarkedPolygonParameters
set_option maxHeartbeats 1500000

/-- The actual marked reparametrizations preserve component indices and
are homeomorphisms on each component. -/
theorem marked_component (L : Link) (k : Component L → ℕ)
    (D : ∀ c : Component L,Marking (L.get c) (k c)) (c : Component L) :
    range (fun q : Domain (k c) => linkMap L (param L k D ⟨c,q⟩))=component L c := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩; exact ⟨curve (D c) q,rfl⟩
  · rintro ⟨q,rfl⟩
    refine ⟨(curve (D c)).symm q,?_⟩
    change linkMap L ⟨c,curve (D c) ((curve (D c)).symm q)⟩=linkMap L ⟨c,q⟩
    rw [Homeomorph.apply_symm_apply]

variable (H : R3 ≃ₜ R3) (hH : ∀ x : K,H (linkMap splice (A x))=linkMap panelB (B x))

include hH in
theorem component_image (c : Fin 2) : H '' component splice c=component panelB c := by
  rw [← marked_component splice count spliceMark c,← marked_component panelB count panelMark c,← Set.range_comp]
  apply congrArg Set.range
  funext q
  exact hH ⟨c,q⟩

include hH in
/-- The actual cancellation and the independently marked polygon
comparison compose to transport both entire survivor tubes to B.
This does not assert that independently chosen B tubes have the same
peripheral parametrization. -/
theorem from_marked : ∃ (E : Admissible) (L : FramedTubes Sphere3 J),
    Nonempty (Filled (actual E.D) ≃ₜ Filled L) ∧
    coreSet L (.inl ())=blueSphere '' component panelB ⟨0,by decide +kernel⟩ ∧
    coreSet L (.inr ())=blueSphere '' component panelB ⟨1,by decide +kernel⟩ ∧
    HasCoefficient (single L (.inl ())) 0 ∧ HasCoefficient (single L (.inr ())) 1 := by
  obtain ⟨E,L,⟨F⟩,hb,hr,h0,h1⟩ := actual_splice_cancellation_exists
  let G := extend blueChart blueChart H
  refine ⟨E,L.push G,⟨F.trans (filledPush L G)⟩,?_,?_,
    push_coefficient L G _ _ h0,push_coefficient L G _ _ h1⟩
  · rw [push_core,hb,blueSphere_image,component_image H hH black]
  · rw [push_core,hr,blueSphere_image,component_image H hH red]

/-- The previously audited concrete marked mesh theorem has exactly
this hypothesis. Keep the composition check independent of its large
regenerated certificate modules. -/
theorem from_exists (h : ∃ H : R3 ≃ₜ R3,
    ∀ x : K,H (linkMap splice (A x))=linkMap panelB (B x)) :
    ∃ (E : Admissible) (L : FramedTubes Sphere3 J),
    Nonempty (Filled (actual E.D) ≃ₜ Filled L) ∧
    coreSet L (.inl ())=blueSphere '' component panelB ⟨0,by decide +kernel⟩ ∧
    coreSet L (.inr ())=blueSphere '' component panelB ⟨1,by decide +kernel⟩ ∧
    HasCoefficient (single L (.inl ())) 0 ∧ HasCoefficient (single L (.inr ())) 1 := by
  obtain ⟨H,hH⟩ := h
  exact from_marked H hH

#print axioms marked_component
#print axioms component_image
#print axioms from_marked
#print axioms from_exists
end KnotGeometry.BluePanelBTransport
