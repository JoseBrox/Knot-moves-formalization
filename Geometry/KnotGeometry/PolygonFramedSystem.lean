import KnotGeometry.BluePreferredSystem
import KnotGeometry.CommonCoreDegrees

/-! Simultaneous independently parametrized polygon tubes with prescribed
intrinsic coefficients in a chosen stereographic chart. The raw reference
geometry is preserved as a set; each core parametrization is unchanged.
The meridional tests are actual flat polygon sections. -/
noncomputable section
namespace KnotGeometry.PolygonFramedSystem
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open PolygonSphereCharacter StereographicExterior IntrinsicFraming BluePreferredSystem
open scoped Topology
set_option maxHeartbeats 1500000

variable {I : Type*} [Fintype I] (H : R3 ≃ₜ Space)

def sphereSystem (Q : FramedTubes R3 I) : FramedTubes Sphere3 I where
  tube := fun i => embed H ∘ Q.tube i
  continuous_tube := fun i => (embed_continuous H).comp (Q.continuous_tube i)
  injective_tube := fun i => (embed_injective H).comp (Q.injective_tube i)
  component_of_eq := fun h => Q.component_of_eq (embed_injective H h)
  interior_open := by
    intro i
    change IsOpen ((embed H ∘ Q.tube i) '' tubeInterior)
    rw [Set.image_comp]
    exact embed_openMap H _ (Q.interior_open i)

variable {L : Link} (idx : I → Component L) (hi : Function.Injective idx)
variable (good : Good L) (hc : ∀ i,RectilinearFrames.check (L.get (idx i))=true)

def frames (i : I) := RectilinearFrames.frames _ (hc i)

variable (test : ∀ i : I, Edge (L.get (idx i)).n)
variable (flat : ∀ i,HorizontalMeridian.Flat (frames idx hc i) (test i))

include hi good flat in
/-- The tube system is independently selected from the polygon reference
charts, not obtained by transporting an already surgered source. -/
theorem prescribed (n : I → ℤ) (O : Set R3) (ho : IsOpen O)
    (hcore : ∀ i w, LinkReferenceTubes.core idx i w∈O) :
    ∃ (ρ : ℝ) (Q : FramedTubes R3 I) (M : FramedTubes Sphere3 I),0<ρ ∧
      (∀ i t,Q.tube i t=LinkReferenceTubes.eval idx hc i ρ t) ∧
      (∀ i t,Q.tube i t∈O) ∧
      (∀ i,range (M.tube i)=embed H '' range (Q.tube i)) ∧
      (∀ i w,M.tube i (zeroDisk,w)=embed H (LinkReferenceTubes.core idx i w)) ∧
      (∀ i,HasCoefficient (single M i) (n i)) := by
  obtain ⟨ρ,Q,hρ,hq,hcQ,hO⟩ := LinkReferenceTubes.reference_system idx hi good hc O ho hcore
  let S := sphereSystem H Q
  have hcoeff (i : I) : ∃ k : ℤ,HasCoefficient (single S i) k := by
    have he : Q.tube i=MiterTube.tube (frames idx hc i) ρ := funext (hq i)
    have hinj : Function.Injective (MiterTube.tube (frames idx hc i) ρ) := by rw [← he]; exact Q.injective_tube i
    have hopen : IsOpen (MiterTube.tube (frames idx hc i) ρ '' tubeInterior) := by rw [← he]; exact Q.interior_open i
    have hp := LinkReferenceTubes.polygon_injective idx good i
    obtain ⟨k,hk⟩ := PolygonPreferredFraming.reference_coefficient H (frames idx hc i) ρ hinj hopen (test i) (flat i) hp hρ
    refine ⟨k,?_⟩
    have heq : single S i=PolygonPreferredFraming.referenceTube H (frames idx hc i) ρ hinj hopen := by
      apply tubes_eq_of_map
      funext u t
      change embed H (Q.tube i t)=embed H (MiterTube.tube (frames idx hc i) ρ t)
      rw [he]
    rwa [heq]
  choose k hk using hcoeff
  let M := normalized S (fun i => n i-k i)
  refine ⟨ρ,Q,M,hρ,hq,hO,?_,?_,?_⟩
  · intro i
    rw [normalized_image]
    change range (embed H ∘ Q.tube i)=embed H '' range (Q.tube i)
    exact Set.range_comp _ _
  · intro i w
    rw [normalized_core]
    change embed H (Q.tube i (zeroDisk,w))=_
    rw [hcQ]
  · intro i
    have h := normalized_coefficient S (fun i => n i-k i) i (k i) (hk i)
    have he : k i+(n i-k i)=n i := by omega
    rwa [he] at h

include hi good flat in
theorem prescribed_exact (n : I → ℤ) (O : Set R3) (ho : IsOpen O)
    (hcore : ∀ i w, LinkReferenceTubes.core idx i w∈O) :
    ∃ (ρ : ℝ) (Q : FramedTubes R3 I) (M : FramedTubes Sphere3 I),0<ρ ∧
      (∀ i t,Q.tube i t=LinkReferenceTubes.eval idx hc i ρ t) ∧
      (∀ i t,Q.tube i t∈O) ∧
      (∀ i,range (M.tube i)=embed H '' range (Q.tube i)) ∧
      (∀ i w,M.tube i (zeroDisk,w)=embed H (LinkReferenceTubes.core idx i w)) ∧
      (∀ i,HasCoefficient (single M i) (n i)) ∧
      ∃ j : I → ℤ,∀ i t,M.tube i t=embed H (MiterTube.tube (frames idx hc i) ρ (adjust (j i) t)) := by
  obtain ⟨ρ,Q,hρ,hq,hcQ,hO⟩ := LinkReferenceTubes.reference_system idx hi good hc O ho hcore
  let S := sphereSystem H Q
  have hcoeff (i : I) : ∃ k : ℤ,HasCoefficient (single S i) k := by
    have he : Q.tube i=MiterTube.tube (frames idx hc i) ρ := funext (hq i)
    have hinj : Function.Injective (MiterTube.tube (frames idx hc i) ρ) := by rw [← he]; exact Q.injective_tube i
    have hopen : IsOpen (MiterTube.tube (frames idx hc i) ρ '' tubeInterior) := by rw [← he]; exact Q.interior_open i
    have hp := LinkReferenceTubes.polygon_injective idx good i
    obtain ⟨k,hk⟩ := PolygonPreferredFraming.reference_coefficient H (frames idx hc i) ρ hinj hopen (test i) (flat i) hp hρ
    refine ⟨k,?_⟩
    have heq : single S i=PolygonPreferredFraming.referenceTube H (frames idx hc i) ρ hinj hopen := by
      apply tubes_eq_of_map
      funext u t
      change embed H (Q.tube i t)=embed H (MiterTube.tube (frames idx hc i) ρ t)
      rw [he]
    rwa [heq]
  choose k hk using hcoeff
  let M := normalized S (fun i => n i-k i)
  refine ⟨ρ,Q,M,hρ,hq,hO,?_,?_,?_,fun i => n i-k i,?_⟩
  · intro i
    rw [normalized_image]
    change range (embed H ∘ Q.tube i)=embed H '' range (Q.tube i)
    exact Set.range_comp _ _
  · intro i w
    rw [normalized_core]
    change embed H (Q.tube i (zeroDisk,w))=_
    rw [hcQ]
  · intro i
    have h := normalized_coefficient S (fun i => n i-k i) i (k i) (hk i)
    have he : k i+(n i-k i)=n i := by omega
    rwa [he] at h
  · intro i t
    change embed H (Q.tube i (adjust (n i-k i) t))=_
    rw [hq]
    rfl

#print axioms prescribed_exact

#print axioms sphereSystem
#print axioms prescribed
end KnotGeometry.PolygonFramedSystem
