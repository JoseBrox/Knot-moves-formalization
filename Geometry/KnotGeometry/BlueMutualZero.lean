import KnotGeometry.BlueMeridianCharacter
import KnotGeometry.BlueSurvivorFraming

/-! The two initial cross-longitude exponents of the actual upper and
lower components are zero. Both are proved from the local geometric
meridian law and the independently checked punctured-annulus sums.
Consequently the actual cancellation has both desired intrinsic
surviving coefficients, without a linking-number hypothesis. -/
noncomputable section
namespace KnotGeometry.BlueMutualZero
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open StereographicExterior IntrinsicFraming IntrinsicLongitude GlobalFraming
open BlueActualDetour BlueRadialAdmissible BlueSurvivorFraming BlueReferenceSystem
open BlueRoundCoordinates
open BlueSlideExterior (Restriction)
open ActualMixedCurtain ActualMixedGrid ActualMixedDegrees
open AnnularDegreeGrid CurtainCells PuncturedGridDegree MixedMeridianDegree
open CoreExteriorFraming ZeroSurgeryFraming BlueMeridianCharacter
open BoundaryDegree
open scoped Topology
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

/-- The degree accounting determines the longitude exponent of the
character on a whole cross tube, not just a selected boundary path. -/
theorem cross_boundary_zero {n : ℕ} (A : Model R3 n)
    (G : ↥(A.forbiddenᶜ) → Circle) (hG : Continuous G)
    (K : Torus → Circle) (hK : Continuous K)
    (hb : ∀ i s,G (horizontal A i 0 s)=K (zeroDisk,CurtainCells.longitude n (index n i).val s))
    (b : Circle → ℝ) (hb' : Continuous b) (ht : ∀ w,G (topCore A w)=unitExp (b w))
    (hzero : outerChange (grid A G hG) (n+1) 1=0) :
    Nonempty (BoundaryCharacter (K ∘ fillingInclusion) 0 0) := by
  obtain ⟨k,a,ha,he⟩ := torus_character K hK
  let f : Circle → Circle := fun w => K (zeroDisk,w)
  let a' : Circle → ℝ := fun w => a (zeroDisk,w)
  have hf : Continuous f := hK.comp (continuous_const.prodMk continuous_id)
  have ha' : Continuous a' := ha.comp (continuous_const.prodMk continuous_id)
  have hf' (w : Circle) : f w=w^k*unitExp (a' w) := he (zeroDisk,w)
  have htop (i : ℕ) (s : Interval) : G (horizontal A i 1 s)=unitExp (b (CurtainCells.longitude n (index n i).val s)) := by
    have h : horizontal A i 1 s=topCore A (CurtainCells.longitude n (index n i).val s) := Subtype.ext rfl
    rw [h,ht]
  have hdeg := outer_degree A G hG f hf k a' ha' hf' hb b hb' htop
  rw [hzero] at hdeg
  have hk : k=0 := by
    have h : (k:ℝ)=0 := (mul_eq_zero.mp hdeg.symm).resolve_right (by positivity)
    exact_mod_cast h
  refine ⟨⟨a ∘ fillingInclusion,ha.comp fillingInclusion_continuous,?_⟩⟩
  intro x
  have h := he (fillingInclusion x)
  rw [hk,zpow_zero,one_mul] at h
  simpa only [Function.comp_apply,zpow_zero,one_mul] using h

variable (E : Admissible)

/-- Actual initial upper longitude measured in the lower exterior. -/
theorem upper_in_lower_zero (F : Exterior (oldLower E) → Circle) (hF : Continuous F)
    (c : BoundaryCharacter (F ∘ peripheral (oldLower E)) 1 0) :
    Nonempty (BoundaryCharacter (F ∘ upperInLower (upper E.D) (oldLower E) (old_disjoint E) ∘ fillingInclusion) 0 0) := by
  let G := character E.D 1 F
  have hG : Continuous G := character_continuous E.D 1 F hF
  let K := F ∘ upperInLower (upper E.D) (oldLower E) (old_disjoint E)
  have hK : Continuous K := hF.comp (upperInLower_continuous _ _ _)
  have hLaw : MeridianLaw upperModel G (goodFrames 1) E.D.ρ := fun w => meridian_law E.D 1 F c w
  have hz := upper_outer_zero G hG E.D.ρ E.D.positive hLaw
  obtain ⟨b,hb,ht⟩ := upper_top_lift G hG
  apply cross_boundary_zero upperModel G hG K hK _ b hb ht hz
  intro i s
  let w := CurtainCells.longitude U.n (index U.n i).val s
  let x := upperInLower (upper E.D) (oldLower E) (old_disjoint E) (zeroDisk,w)
  change F (retract (L E.D 1) (fromPolygon E.D 1 (horizontal upperModel i 0 s)))=F x
  have he : fromPolygon E.D 1 (horizontal upperModel i 0 s)=exteriorIn (L E.D 1) x := by
    apply Subtype.ext
    change blueSphere (horizontal upperModel i 0 s).val=(upper E.D).tube () (zeroDisk,w)
    rw [show (upper E.D).tube () (zeroDisk,w)=(L E.D 0).tube () (zeroDisk,w) from rfl,core_value]
    apply congrArg blueSphere
    change ((polygonMap U ((domainHomeo U.n).symm w)).1,(polygonMap U ((domainHomeo U.n).symm w)).2.1,
      (polygonMap U ((domainHomeo U.n).symm w)).2.2+4*(0:ℝ))=polygonMap U ((domainHomeo U.n).symm w)
    simp
  rw [he,retract_outside]

/-- Actual initial lower longitude measured in the upper exterior. -/
theorem lower_in_upper_zero (F : Exterior (upper E.D) → Circle) (hF : Continuous F)
    (c : BoundaryCharacter (F ∘ peripheral (upper E.D)) 1 0) :
    Nonempty (BoundaryCharacter (F ∘ lowerInUpper (upper E.D) (oldLower E) (old_disjoint E) ∘ fillingInclusion) 0 0) := by
  let G := character E.D 0 F
  have hG : Continuous G := character_continuous E.D 0 F hF
  let K := F ∘ lowerInUpper (upper E.D) (oldLower E) (old_disjoint E)
  have hK : Continuous K := hF.comp (lowerInUpper_continuous _ _ _)
  have hLaw : MeridianLaw lowerModel G (goodFrames 0) E.D.ρ := fun w => meridian_law E.D 0 F c w
  have hz := lower_outer_zero G hG E.D.ρ E.D.positive hLaw
  obtain ⟨b,hb,ht⟩ := lower_top_lift G hG
  apply cross_boundary_zero lowerModel G hG K hK _ b hb ht hz
  intro i s
  let w := CurtainCells.longitude D.n (index D.n i).val s
  let x := lowerInUpper (upper E.D) (oldLower E) (old_disjoint E) (zeroDisk,w)
  change F (retract (L E.D 0) (fromPolygon E.D 0 (horizontal lowerModel i 0 s)))=F x
  have he : fromPolygon E.D 0 (horizontal lowerModel i 0 s)=exteriorIn (L E.D 0) x := by
    apply Subtype.ext
    change blueSphere (horizontal lowerModel i 0 s).val=(oldLower E).tube () (zeroDisk,w)
    rw [show (oldLower E).tube () (zeroDisk,w)=(L E.D 1).tube () (zeroDisk,w) from rfl,core_value]
    apply congrArg blueSphere
    change ((polygonMap D ((domainHomeo D.n).symm w)).1,(polygonMap D ((domainHomeo D.n).symm w)).2.1,
      (polygonMap D ((domainHomeo D.n).symm w)).2.2+4*(0:ℝ))=polygonMap D ((domainHomeo D.n).symm w)
    simp
  rw [he,retract_outside]

/-- Both actual cross-longitude inputs of the zero-surgery framing
transport are now established, for every admissible source. -/
theorem mutual_zero : MutualZero E := by
  obtain ⟨F,hF,⟨c⟩⟩ := E.D.coefficient (.inr 1)
  obtain ⟨G,hG,⟨u⟩⟩ := E.D.coefficient (.inr 0)
  exact ⟨F,G,hF,hG,⟨c⟩,upper_in_lower_zero E F hF c,⟨u⟩,lower_in_upper_zero E G hG u⟩

theorem lower_preferred (R : Restriction E) : HasCoefficient (newLower E R) 0 := lower_coefficient E R (mutual_zero E)

/-- Unconditional cancellation with both actual surviving numerical
framing coefficients. Identification with the independently realized
panel B is still a separate geometric obligation. -/
theorem actual_framed_cancellation_exists : ∃ (E : Admissible) (R : Restriction E) (C : BlueDiskNeighborhood.ClearSystem E R),
    Nonempty (Filled (actual E.D) ≃ₜ Filled (BlueActualCancellation.survivors C)) ∧
    HasCoefficient (BluePreferredSystem.single C.L BlueDiskNeighborhood.redIndex) 1 ∧
    HasCoefficient (BluePreferredSystem.single C.L BlueDiskNeighborhood.lowerIndex) 0 := by
  obtain ⟨E,R,C,h,hred,hlow⟩ := cancellation_framing_exists
  exact ⟨E,R,C,h,hred,hlow (mutual_zero E)⟩

#print axioms cross_boundary_zero
#print axioms upper_in_lower_zero
#print axioms lower_in_upper_zero
#print axioms mutual_zero
#print axioms lower_preferred
#print axioms actual_framed_cancellation_exists
end KnotGeometry.BlueMutualZero
