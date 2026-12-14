import KnotGeometry.PolygonFramedSystem
import KnotGeometry.BluePanelBTransport

/-! Independent polygonal B and D reference systems, with actual intrinsic
coefficients and fixed core parametrizations. For B use the same labels
as the two actual cancellation survivors. -/
noncomputable section
namespace KnotGeometry.Figure2IndependentTubes
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates Figure2Realizations
open PolygonFramedSystem PolygonSphereCharacter StereographicExterior IntrinsicFraming
open BluePreferredSystem BlueNestedAssembly BlueRoundCoordinates
open scoped Topology
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

def idxB : J → Component panelB
  | .inl _ => ⟨0,by decide +kernel⟩
  | .inr _ => ⟨1,by decide +kernel⟩

theorem idxB_injective : Function.Injective idxB := by
  rintro (i|i) (j|j) <;> cases i <;> cases j <;> decide +kernel

def coeffB : J → ℤ
  | .inl _ => 0
  | .inr _ => 1

def goodB (i : J) : RectilinearFrames.check (panelB.get (idxB i))=true :=
  Figure2ReferenceTubes.framesB (idxB i)

def testB (i : J) : Edge (panelB.get (idxB i)).n :=
  match i with
  | .inl () => ⟨0,by decide +kernel⟩
  | .inr () => ⟨3,by decide +kernel⟩

private theorem flatB_integer (i : J) :
    (RectilinearFrames.raw (panelB.get (idxB i)) (testB i)).dy=0 ∧
    ((panelB.get (idxB i)).at (next (testB i))).z=((panelB.get (idxB i)).at (testB i)).z ∧
    (RectilinearFrames.raw (panelB.get (idxB i)) (testB i)).a+
      (RectilinearFrames.raw (panelB.get (idxB i)) (testB i)).b=0 := by
  rcases i with i|i <;> cases i <;> decide +kernel

theorem flatB (i : J) : HorizontalMeridian.Flat (frames idxB goodB i) (testB i) := by
  obtain ⟨h0,h1,h2⟩ := flatB_integer i
  constructor
  · change ((RectilinearFrames.raw _ (testB i)).dy:ℝ)=0
    exact_mod_cast h0
  · change (((panelB.get (idxB i)).at (next (testB i))).z:ℝ)=((panelB.get (idxB i)).at (testB i)).z
    exact_mod_cast h1
  · change ((RectilinearFrames.raw _ (testB i)).a:ℝ)+((RectilinearFrames.raw _ (testB i)).b:ℝ)=0
    exact_mod_cast h2

/-- Independent full tubes for the two actual B polygons, not transported
A tubes. They have the prescribed coefficients 0 and +1. -/
theorem independentB (H : R3 ≃ₜ Space) :
    ∃ (ρ : ℝ) (Q : FramedTubes R3 J) (M : FramedTubes Sphere3 J),0<ρ ∧
      (∀ i t,Q.tube i t=LinkReferenceTubes.eval idxB goodB i ρ t) ∧
      (∀ i,range (M.tube i)=embed H '' range (Q.tube i)) ∧
      (∀ i w,M.tube i (zeroDisk,w)=embed H (LinkReferenceTubes.core idxB i w)) ∧
      (∀ i,HasCoefficient (single M i) (coeffB i)) := by
  obtain ⟨ρ,Q,M,hρ,hq,_,hm,hcore,hc⟩ := prescribed H idxB idxB_injective panelB_realized.good goodB testB flatB coeffB univ isOpen_univ (fun _ _ => mem_univ _)
  exact ⟨ρ,Q,M,hρ,hq,hm,hcore,hc⟩

def idxD (_ : Unit) : Component panelD := ⟨0,by decide +kernel⟩
def goodD (i : Unit) : RectilinearFrames.check (panelD.get (idxD i))=true := Figure2ReferenceTubes.framesD _
def testD (i : Unit) : Edge (panelD.get (idxD i)).n := by cases i; exact ⟨4,by decide +kernel⟩

private theorem flatD_integer (i : Unit) :
    (RectilinearFrames.raw (panelD.get (idxD i)) (testD i)).dy=0 ∧
    ((panelD.get (idxD i)).at (next (testD i))).z=((panelD.get (idxD i)).at (testD i)).z ∧
    (RectilinearFrames.raw (panelD.get (idxD i)) (testD i)).a+
      (RectilinearFrames.raw (panelD.get (idxD i)) (testD i)).b=0 := by
  cases i
  decide +kernel

theorem flatD (i : Unit) : HorizontalMeridian.Flat (frames idxD goodD i) (testD i) := by
  obtain ⟨h0,h1,h2⟩ := flatD_integer i
  constructor
  · change ((RectilinearFrames.raw _ (testD i)).dy:ℝ)=0
    exact_mod_cast h0
  · change (((panelD.get (idxD i)).at (next (testD i))).z:ℝ)=((panelD.get (idxD i)).at (testD i)).z
    exact_mod_cast h1
  · change ((RectilinearFrames.raw _ (testD i)).a:ℝ)+((RectilinearFrames.raw _ (testD i)).b:ℝ)=0
    exact_mod_cast h2

/-- Independently construct the actual D tube with intrinsic coefficient
-1. This is not yet a comparison to the physical red replacement. -/
theorem independentD (H : R3 ≃ₜ Space) :
    ∃ (ρ : ℝ) (Q : FramedTubes R3 Unit) (M : FramedTubes Sphere3 Unit),0<ρ ∧
      (∀ t,Q.tube () t=LinkReferenceTubes.eval idxD goodD () ρ t) ∧
      range (M.tube ())=embed H '' range (Q.tube ()) ∧
      (∀ w,M.tube () (zeroDisk,w)=embed H (LinkReferenceTubes.core idxD () w)) ∧
      HasCoefficient M (-1) := by
  obtain ⟨ρ,Q,M,hρ,hq,_,hm,hcore,hc⟩ := prescribed H idxD (fun _ _ _ => Subsingleton.elim _ _) panelD_realized.good goodD testD flatD (fun _ => -1) univ isOpen_univ (fun _ _ => mem_univ _)
  have he : single M ()=M := by apply tubes_eq_of_map; funext i; cases i; rfl
  exact ⟨ρ,Q,M,hρ,hq (),hm (),hcore (),he ▸ hc ()⟩

theorem independentB_exact (H : R3 ≃ₜ Space) :
    ∃ (ρ : ℝ) (Q : FramedTubes R3 J) (M : FramedTubes Sphere3 J),0<ρ ∧
      (∀ i t,Q.tube i t=LinkReferenceTubes.eval idxB goodB i ρ t) ∧
      (∀ i,range (M.tube i)=embed H '' range (Q.tube i)) ∧
      (∀ i w,M.tube i (zeroDisk,w)=embed H (LinkReferenceTubes.core idxB i w)) ∧
      (∀ i,HasCoefficient (single M i) (coeffB i)) ∧
      ∃ j : J → ℤ,∀ i t,M.tube i t=embed H (MiterTube.tube (frames idxB goodB i) ρ (adjust (j i) t)) := by
  obtain ⟨ρ,Q,M,hρ,hq,_,hm,hcore,hc,j,hj⟩ := prescribed_exact H idxB idxB_injective panelB_realized.good goodB testB flatB coeffB univ isOpen_univ (fun _ _ => mem_univ _)
  exact ⟨ρ,Q,M,hρ,hq,hm,hcore,hc,j,hj⟩

#print axioms independentB_exact

#print axioms idxB_injective
#print axioms flatB
#print axioms independentB
#print axioms flatD
#print axioms independentD
end KnotGeometry.Figure2IndependentTubes
