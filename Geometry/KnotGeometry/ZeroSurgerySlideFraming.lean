import KnotGeometry.ZeroSurgeryFraming

/-! Apply intrinsic character transport to an actual supported ambient
motion in the once-filled space, followed by radial restriction and
return to the original exterior. The only cross inputs are the two
initial vanishing longitude exponents. -/
noncomputable section
namespace KnotGeometry.ZeroSurgerySlideFraming
open Set FramedTubes FramingCoordinates IntrinsicFraming IntrinsicLongitude GlobalFraming
open StagedTubeSystem ZeroSurgeryFraming CoreTubeFilling
open BoundaryDegree (Interval lo hi)
open scoped Topology
set_option maxHeartbeats 2000000

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (U M : FramedTubes X Unit) (hd : ∀ (i : Unit) (x y : Torus),U.tube () x≠M.tube i y)
local instance : T2Space (Filled U) := ClosedSeam.filling_hausdorff U
local instance : CompactSpace (Filled U) := by
  letI : CompactSpace (Exterior U) := isCompact_iff_compactSpace.mp U.removed_open.isClosed_compl.isCompact
  exact inferInstance

variable (N : FramedTubes X Unit) (hN : ∀ (i : Unit) (x y : Torus),U.tube () x≠N.tube i y)
variable (H : Interval → Filled U ≃ₜ Filled U)
variable (hH : Continuous (fun p : Interval × Filled U => H p.1 p.2))
variable (h0 : ∀ x,H lo x=x)
variable (r : ℝ) (hr : 0<r) (hr' : r<1)

/- The actual new tube is related to the original by the ambient
motion and a radial restriction, with its complete parametrization. -/
variable (hex : ∀ t : Torus,(retained U N hN).tube () t=H hi ((retained U M hd).tube () (coreMap r hr hr' t)))

def scaleTime (r : ℝ) (hr : 0<r) (hr' : r<1) (t : Interval) : Interval :=
  ⟨1-t.val+t.val*r,by
    constructor
    · have h := mul_nonneg t.property.1 hr.le
      linarith [t.property.2]
    · have h := mul_le_mul_of_nonneg_left hr'.le t.property.1
      linarith⟩

theorem scaleTime_continuous : Continuous (scaleTime r hr hr') := by
  apply Continuous.subtype_mk
  fun_prop

theorem scaleTime_start : scaleTime r hr hr' lo=hi := by apply Subtype.ext; norm_num [scaleTime,lo,hi]

theorem scaleTime_end (x : Torus) : TubeBoundaryCharacter.shrink (scaleTime r hr hr' hi) x=coreMap r hr hr' x := by
  apply Prod.ext
  · apply Subtype.ext
    change (1-(1:ℝ)+1*r) • x.1.val=r • x.1.val
    congr 1 <;> ring
  · rfl

include hH h0 hex in
theorem upper_cross_after (F : Exterior U → Circle) (hF : Continuous F)
    (u : BoundaryCharacter (F ∘ peripheral U) 1 0)
    (d : BoundaryCharacter (F ∘ lowerInUpper U M hd ∘ fillingInclusion) 0 0) :
    Nonempty (BoundaryCharacter (F ∘ lowerInUpper U N hN ∘ fillingInclusion) 0 0) := by
  obtain ⟨G,hG,hGex⟩ := upper_extension U F hF u
  let J : Interval × Boundary → Circle := fun p => G (H p.1 ((retained U M hd).tube ()
    (TubeBoundaryCharacter.shrink (scaleTime r hr hr' p.1) (fillingInclusion p.2))))
  have hsc : Continuous (fun p : Interval × Boundary => TubeBoundaryCharacter.shrink (scaleTime r hr hr' p.1) (fillingInclusion p.2)) :=
    TubeBoundaryCharacter.shrink_continuous.comp (((scaleTime_continuous r hr hr').comp continuous_fst).prodMk (fillingInclusion_continuous.comp continuous_snd))
  have hJ : Continuous J := hG.comp (hH.comp (continuous_fst.prodMk (((retained U M hd).continuous_tube ()).comp hsc)))
  apply homotopy_boundary d J hJ
  · intro b
    change G (H lo ((retained U M hd).tube () (TubeBoundaryCharacter.shrink (scaleTime r hr hr' lo) (fillingInclusion b))))=F (lowerInUpper U M hd (fillingInclusion b))
    rw [scaleTime_start,show TubeBoundaryCharacter.shrink hi (fillingInclusion b)=fillingInclusion b from TubeBoundaryCharacter.shrink_one _,h0]
    exact hGex _
  · intro b
    change G (H hi ((retained U M hd).tube () (TubeBoundaryCharacter.shrink (scaleTime r hr hr' hi) (fillingInclusion b))))=F (lowerInUpper U N hN (fillingInclusion b))
    rw [scaleTime_end,← hex]
    exact hGex _

include hex in
theorem staged_tube_eq : retained U N hN=FilledTubeCollar.source ((retained U M hd).push (H hi)) r hr hr' := by
  apply tubes_eq_of_map
  funext i t
  cases i
  exact hex t

/- The actual transported lower framing is unchanged if the two
initial cross-longitude exponents vanish. No formula for knot diagram
writhe or linking symmetry is assumed. -/
include hH h0 hex in
theorem slide_coefficient (n : ℤ) (F : Exterior M → Circle) (hF : Continuous F)
    (c : BoundaryCharacter (F ∘ peripheral M) 1 n)
    (d : BoundaryCharacter (F ∘ upperInLower U M hd ∘ fillingInclusion) 0 0)
    (G : Exterior U → Circle) (hG : Continuous G)
    (u : BoundaryCharacter (G ∘ peripheral U) 1 0)
    (v : BoundaryCharacter (G ∘ lowerInUpper U M hd ∘ fillingInclusion) 0 0) : HasCoefficient N n := by
  obtain ⟨K,hK,⟨k⟩⟩ := extend_through U M hd F hF n c d
  have hcoeff : HasCoefficient (retained U M hd) n := ⟨K,hK,⟨k⟩⟩
  have hp := CoreExteriorFraming.coefficient_push (retained U M hd) (H hi) n hcoeff
  have hrp := CoreExteriorFraming.coefficient_restrict ((retained U M hd).push (H hi)) r hr hr' n hp
  rw [← staged_tube_eq U M hd N hN H r hr hr' hex] at hrp
  obtain ⟨L,hL,⟨l⟩⟩ := hrp
  obtain ⟨w⟩ := upper_cross_after U M hd N hN H hH h0 r hr hr' hex G hG u v
  exact restore_framing U N hN L hL n l G hG u w

#print axioms scaleTime_end
#print axioms upper_cross_after
#print axioms staged_tube_eq
#print axioms slide_coefficient
end KnotGeometry.ZeroSurgerySlideFraming
