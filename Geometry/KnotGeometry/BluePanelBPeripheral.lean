import KnotGeometry.Figure2IndependentTubes
import KnotGeometry.PeripheralSlopeComparison

/-! Compare the actual transported B tubes with independent polygonal
reference tubes. The complete angular degree matrix is computed for
concentric restrictions inside the transported tubes. The black filling
slope is matched up to sign. For the red coefficient, the exact remaining
orientation condition is recorded; no annular product is asserted. -/
noncomputable section
namespace KnotGeometry.BluePanelBPeripheral
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates Figure2Realizations
open BlueActualDetour BlueRadialAdmissible BluePreferredSystem BlueNestedAssembly
open BlueRoundCoordinates IntrinsicFraming BlueSourceExhaustion
open Figure2IndependentTubes CoreExteriorFraming NestedPeripheralComparison GlobalFraming
set_option maxHeartbeats 1500000

/-- The independent B reference system has exactly the same core sets
as the two transported B components. -/
theorem independent_core_sets : ∃ (ρ : ℝ) (Q : FramedTubes R3 J) (M : FramedTubes Sphere3 J),0<ρ ∧
    (∀ i t,Q.tube i t=LinkReferenceTubes.eval idxB goodB i ρ t) ∧
    (∀ i,range (M.tube i)=blueSphere '' range (Q.tube i)) ∧
    (∀ i,coreSet (single M i)=blueSphere '' component panelB (idxB i)) ∧
    (∀ i,HasCoefficient (single M i) (coeffB i)) := by
  obtain ⟨ρ,Q,M,hρ,hq,hm,hcore,hc⟩ := independentB blueChart
  refine ⟨ρ,Q,M,hρ,hq,hm,?_,hc⟩
  intro i
  unfold coreSet
  have he : (fun w : Circle => (single M i).tube () (zeroDisk,w))=blueSphere ∘ LinkReferenceTubes.core idxB i := funext (hcore i)
  rw [he,Set.range_comp]
  apply congrArg (fun s : Set R3 => blueSphere '' s)
  ext p
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨(domainHomeo (panelB.get (idxB i)).n).symm w,rfl⟩
  · rintro ⟨w,rfl⟩
    refine ⟨domainHomeo (panelB.get (idxB i)).n w,?_⟩
    unfold LinkReferenceTubes.core
    rw [Homeomorph.symm_apply_apply]

/-- Concrete nested-tube peripheral comparison with both independent B
components. All signs and shear exponents are stated explicitly. -/
def Comparison (L M : FramedTubes Sphere3 J) : Prop :=
  ∀ i : J, ∃ hc : coreSet (single L i)=coreSet (single M i),
    ∃ r : ℝ, ∃ hr : 0<r, ∃ hr' : r<1,
      ∃ hfit : ∀ x : Torus,(single M i).tube () (CoreTubeFilling.coreMap r hr hr' x)∈(single L i).removed,
        ∃ a e : ℤ,(a=1 ∨ a= -1) ∧ (e=1 ∨ e= -1) ∧
          Nonempty (BoundaryCharacter (fun b => (transition (single L i) (single M i) hc r hr hr' hfit b).1) a ((a-e)*coeffB i)) ∧
          Nonempty (BoundaryCharacter (fun b => (transition (single L i) (single M i) hc r hr hr' hfit b).2) 0 e)

theorem comparison (L M : FramedTubes Sphere3 J)
    (hcore : ∀ i,coreSet (single L i)=coreSet (single M i))
    (hL : ∀ i,HasCoefficient (single L i) (coeffB i))
    (hM : ∀ i,HasCoefficient (single M i) (coeffB i)) : Comparison L M := by
  intro i
  obtain ⟨r,hr,hr',hfit⟩ := fit (single L i) (single M i) (hcore i)
  obtain ⟨a,e,ha,he,hu,hv⟩ := PeripheralSlopeComparison.degrees (single L i) (single M i) (hcore i) r hr hr' hfit (coeffB i) (coeffB i) (hL i) (hM i)
  exact ⟨hcore i,r,hr,hr',hfit,a,e,ha,he,by rwa [sub_mul],hv⟩

/-- Actual A surgery and a separately constructed B reference system,
with the actual degree matrices of their corresponding nested tubes.
The transported system L still defines the surgery quotient on the
right; the independent system M has not been substituted for L. -/
theorem from_marked (h : ∃ H : R3 ≃ₜ R3,
    ∀ x : BlueSpliceGraphMatching.K,H (linkMap BlueSpliceData.splice (BlueSpliceGraphMatching.A x))=
      linkMap panelB (BlueSpliceGraphMatching.B x)) :
    ∃ (E : Admissible) (L M : FramedTubes Sphere3 J),
      Nonempty (Filled (actual E.D) ≃ₜ Filled L) ∧
      (∀ i,coreSet (single L i)=blueSphere '' component panelB (idxB i)) ∧
      (∀ i,coreSet (single M i)=blueSphere '' component panelB (idxB i)) ∧
      (∀ i,HasCoefficient (single L i) (coeffB i)) ∧
      (∀ i,HasCoefficient (single M i) (coeffB i)) ∧
      Comparison L M := by
  obtain ⟨E,L,hF,hb,hr,h0,h1⟩ := BluePanelBTransport.from_exists h
  obtain ⟨ρ,Q,M,hρ,hq,hm,hmc,hmf⟩ := independent_core_sets
  have hlc (i : J) : coreSet (single L i)=blueSphere '' component panelB (idxB i) := by
    rcases i with i|i <;> cases i
    · exact hb
    · exact hr
  have hlf (i : J) : HasCoefficient (single L i) (coeffB i) := by
    rcases i with i|i <;> cases i
    · exact h0
    · exact h1
  exact ⟨E,L,M,hF,hlc,hmc,hlf,hmf,comparison L M (fun i => (hlc i).trans (hmc i).symm) hlf hmf⟩

#print axioms independent_core_sets
#print axioms comparison
#print axioms from_marked
end KnotGeometry.BluePanelBPeripheral
