import KnotGeometry.CommonCoreDegrees

/-! Read the two angular degrees of the actual nested-tube transition.
The meridional and longitudinal signs are kept separate: numerical
coefficient equality alone does not establish orientation compatibility. -/
noncomputable section
namespace KnotGeometry.CommonCoreAngularDegrees
open Set FramedTubes FramingCoordinates CoreExteriorFraming IntrinsicFraming
open BoundaryDegree GlobalFraming IntrinsicLongitude NestedPeripheralComparison CommonCoreDegrees
open scoped Topology
set_option maxHeartbeats 1500000

/-- A circle map has an integer power and continuous real correction. -/
theorem circle_character (F : Circle → Circle) (hF : Continuous F) :
    ∃ k : ℤ, ∃ a : Circle → ℝ,Continuous a ∧ ∀ w,F w=w^k*unitExp (a w) := by
  obtain ⟨j,k,⟨c⟩⟩ := boundary_character_exists (F ∘ Prod.snd) (hF.comp continuous_snd)
  exact ⟨k,fun w => c.correction (1,w),c.continuous_correction.comp (continuous_const.prodMk continuous_id),
    fun w => by simpa only [Function.comp_apply,one_zpow,one_mul] using c.formula (1,w)⟩

theorem circle_degree_unique (F : Circle → Circle) (k l : ℤ) (a b : Circle → ℝ)
    (ha : Continuous a) (hb : Continuous b) (h : ∀ w,F w=w^k*unitExp (a w))
    (h' : ∀ w,F w=w^l*unitExp (b w)) : k=l := by
  let c : BoundaryCharacter (F ∘ Prod.snd) 0 k := ⟨a ∘ Prod.snd,ha.comp continuous_snd,by intro x; simpa only [Function.comp_apply,zpow_zero,one_mul] using h x.2⟩
  let d : BoundaryCharacter (F ∘ Prod.snd) 0 l := ⟨b ∘ Prod.snd,hb.comp continuous_snd,by intro x; simpa only [Function.comp_apply,zpow_zero,one_mul] using h' x.2⟩
  exact (character_unique c d).2

theorem circle_homeo_degree (H : Circle ≃ₜ Circle) :
    ∃ k : ℤ,(k=1 ∨ k= -1) ∧ ∃ a : Circle → ℝ,Continuous a ∧ ∀ w,H w=w^k*unitExp (a w) := by
  obtain ⟨k,a,ha,he⟩ := circle_character H H.continuous
  obtain ⟨l,b,hb,hf⟩ := circle_character H.symm H.symm.continuous
  have h (w : Circle) : w=w^(l*k)*unitExp ((k:ℝ)*b w+a (H.symm w)) := by
    have hh := he (H.symm w)
    rw [Homeomorph.apply_symm_apply,hf,mul_zpow,← zpow_mul,← unitExp_zpow, mul_assoc,← unitExp_add] at hh
    rw [← hf w] at hh
    exact hh
  have hu : l*k=1 := circle_degree_unique id (l*k) 1 (fun w => (k:ℝ)*b w+a (H.symm w)) (fun _ => 0)
    ((continuous_const.mul hb).add (ha.comp H.symm.continuous)) continuous_const h
    (fun w => by simp [unitExp])
  exact ⟨k,Int.isUnit_iff.mp (isUnit_of_mul_eq_one _ _ (by simpa only [mul_comm] using hu)),a,ha,he⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X]
variable (L Q : FramedTubes X Unit) (hcore : coreSet L=coreSet Q)
variable (r : ℝ) (hr : 0<r) (hr' : r<1)
variable (hfit : ∀ x : Torus,Q.tube () (CoreTubeFilling.coreMap r hr hr' x)∈L.removed)

/-- The actual core circle, with its independent parametrization. -/
def coreHomeo (L : FramedTubes X Unit) : Circle ≃ₜ ↥(coreSet L) := by
  let f (w : Circle) : ↥(coreSet L) := ⟨L.tube () (zeroDisk,w),⟨w,rfl⟩⟩
  have hf : Continuous f := ((L.continuous_tube ()).comp (continuous_const.prodMk continuous_id)).subtype_mk _
  exact (Equiv.ofBijective f ⟨fun _ _ h => congrArg Prod.snd (L.injective_tube () (congrArg Subtype.val h)),
    by rintro ⟨p,⟨w,rfl⟩⟩; exact ⟨w,rfl⟩⟩).toHomeomorphOfContinuousClosed hf hf.isClosedMap

def setHomeo {s t : Set X} (h : s=t) : s ≃ₜ t := by
  subst t
  exact Homeomorph.refl _

theorem setHomeo_value {s t : Set X} (h : s=t) (x : s) : (setHomeo h x).val=x.val := by
  subst t
  rfl

def coreCongr : ↥(coreSet Q) ≃ₜ ↥(coreSet L) := setHomeo hcore.symm

theorem coreCongr_value (x : ↥(coreSet Q)) : (coreCongr L Q hcore x).val=x.val := setHomeo_value hcore.symm x

def coreChange : Circle ≃ₜ Circle := (coreHomeo Q).trans ((coreCongr L Q hcore).trans (coreHomeo L).symm)

theorem coreChange_value (w : Circle) : L.tube () (zeroDisk,coreChange L Q hcore w)=Q.tube () (zeroDisk,w) := by
  change ((coreHomeo L) ((coreHomeo L).symm (coreCongr L Q hcore (coreHomeo Q w)))).val=_
  rw [Homeomorph.apply_symm_apply,coreCongr_value]
  rfl

/-- The entire nested solid torus in the outer coordinates. -/
def nestedCoord (x : Torus) : Torus :=
  (RelativeChartMotion.chartHomeo (chart L)).symm
    ⟨Q.tube () (CoreTubeFilling.coreMap r hr hr' x),by
      obtain ⟨i,t,ht,he⟩ := (mem_removed L _).mp (hfit x)
      cases i
      exact ⟨t,he⟩⟩

theorem nestedCoord_continuous : Continuous (nestedCoord L Q r hr hr' hfit) :=
  (RelativeChartMotion.chartHomeo (chart L)).symm.continuous.comp
    (((Q.continuous_tube ()).comp (CoreTubeFilling.coreMap_continuous r hr hr')).subtype_mk _)

theorem nestedCoord_value (x : Torus) : L.tube () (nestedCoord L Q r hr hr' hfit x)=Q.tube () (CoreTubeFilling.coreMap r hr hr' x) :=
  congrArg Subtype.val ((RelativeChartMotion.chartHomeo (chart L)).apply_symm_apply _)

theorem nestedCoord_core (w : Circle) : nestedCoord L Q r hr hr' hfit (zeroDisk,w)=(zeroDisk,coreChange L Q hcore w) := by
  apply L.injective_tube ()
  rw [nestedCoord_value,coreChange_value]
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    change r • (0:ℂ)=0
    simp
  · rfl

theorem transition_snd (b : Boundary) : (transition L Q hcore r hr hr' hfit b).2=(nestedCoord L Q r hr hr' hfit (fillingInclusion b)).2 := by
  rfl

/-- The longitudinal coordinate extends to the full inner solid torus.
Its degree on a meridian is zero and its core degree is a unit. -/
theorem longitude_degree : ∃ k : ℤ,(k=1 ∨ k= -1) ∧
    Nonempty (BoundaryCharacter (fun b => (transition L Q hcore r hr hr' hfit b).2) 0 k) := by
  obtain ⟨k,hk,a,ha,he⟩ := circle_homeo_degree (coreChange L Q hcore)
  let F (x : Torus) := (nestedCoord L Q r hr hr' hfit x).2
  have hF : Continuous F := continuous_snd.comp (nestedCoord_continuous L Q r hr hr' hfit)
  obtain ⟨c,hc,hc'⟩ := TubeBoundaryCharacter.tube_core_correction F hF
  refine ⟨k,hk,⟨⟨fun b => a b.2+c (fillingInclusion b),
    (ha.comp continuous_snd).add (hc.comp fillingInclusion_continuous),?_⟩⟩⟩
  intro b
  rw [transition_snd]
  change F (fillingInclusion b)=b.1^(0:ℤ)*b.2^k*unitExp (a b.2+c (fillingInclusion b))
  rw [hc',zpow_zero,one_mul,unitExp_add,← mul_assoc]
  change (nestedCoord L Q r hr hr' hfit (zeroDisk,b.2)).2*unitExp (c (fillingInclusion b))=_
  rw [nestedCoord_core L Q hcore,he]

#print axioms circle_homeo_degree
#print axioms coreChange_value
#print axioms nestedCoord_core
#print axioms longitude_degree
end KnotGeometry.CommonCoreAngularDegrees
