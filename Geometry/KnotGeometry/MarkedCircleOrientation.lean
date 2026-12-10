import KnotGeometry.MarkedCircleSubdivision
import KnotGeometry.CommonCoreAngularDegrees

/-! Increasing marked polygon subdivisions preserve the oriented longitude.
The normalized difference of lifted times is a continuous real phase on
the entire circle, including the cyclic seam. -/
noncomputable section
namespace KnotGeometry.MarkedCircleOrientation
open Set PolygonCycle PolygonRealization MarkedCircleSubdivision GlobalFraming

variable {k n : ℕ} (T : Times k n)

def phaseSample (i : Edge k) (t : Time) : ℝ :=
  2*Real.pi*(value T i t/period n-timeCoord i t/period k)

theorem phase_seam (i : Edge k) : phaseSample T i oneTime=phaseSample T (next i) zeroTime := by
  unfold phaseSample
  rw [value_end,value_start]
  unfold next
  split
  · simp [timeCoord,oneTime,zeroTime,Nat.cast_add]
  · rename_i h
    have he : i.val+1=k+1 := by omega
    have he' : (i.val:ℝ)+1=period k := by unfold period; exact_mod_cast he
    rw [he,T.last]
    simp [T.zero,timeCoord,oneTime,zeroTime,he',(period_pos k).ne',(period_pos n).ne']

def phase : Domain k → ℝ := Quot.lift (fun s : Sample k => phaseSample T s.1 s.2) (by
  intro x y h
  cases h with
  | join i => exact phase_seam T i)

theorem phase_continuous : Continuous (phase T) := by
  apply continuous_quot_lift
  have h₀ : Continuous (fun p : Sample k => T.times p.1.val) :=
    (continuous_of_discreteTopology : Continuous (fun i : Edge k => T.times i.val)).comp continuous_fst
  have h₁ : Continuous (fun p : Sample k => T.times (p.1.val+1)) :=
    (continuous_of_discreteTopology : Continuous (fun i : Edge k => T.times (i.val+1))).comp continuous_fst
  have hi : Continuous (fun p : Sample k => (p.1.val:ℝ)) :=
    (continuous_of_discreteTopology : Continuous (fun i : Edge k => (i.val:ℝ))).comp continuous_fst
  have ht : Continuous (fun p : Sample k => p.2.val) := continuous_subtype_val.comp continuous_snd
  unfold phaseSample value lerp timeCoord
  fun_prop

theorem phase_formula (q : Domain k) : domainHomeo n (reparam T q)=domainHomeo k q*unitExp (phase T q) := by
  obtain ⟨i,t,_,rfl⟩ := halfOpen q
  have he : toAddCircle n (reparam T (sample i t))=toTarget T (sample i t) := (ordinary n).apply_symm_apply _
  have hn : domainHomeo n (reparam T (sample i t))=unitExp (2*Real.pi/period n*value T i t) := by
    change AddCircle.homeomorphCircle (period_pos n).ne' (toAddCircle n (reparam T (sample i t)))=_
    rw [he,toTarget_sample,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
  have hk : domainHomeo k (sample i t)=unitExp (2*Real.pi/period k*timeCoord i t) := by
    change AddCircle.homeomorphCircle (period_pos k).ne' (timeCoord i t:AddCircle (period k))=_
    rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
  rw [hn,hk,← unitExp_add]
  congr 1
  change 2*Real.pi/period n*value T i t=2*Real.pi/period k*timeCoord i t+phaseSample T i t
  unfold phaseSample
  ring

/-- The transition between two increasing marked subdivisions has a
continuous real correction of degree +1, with no arbitrary sign. -/
theorem paired_degree {m : ℕ} (U : Times k m) :
    ∃ c : Circle → ℝ,Continuous c ∧ ∀ w,
      domainHomeo n (reparam T ((reparam U).symm ((domainHomeo m).symm w)))=w*unitExp (c w) := by
  let Q : Circle → Domain k := (reparam U).symm ∘ (domainHomeo m).symm
  have hQ : Continuous Q := (reparam U).symm.continuous.comp (domainHomeo m).symm.continuous
  refine ⟨(fun q => phase T q-phase U q) ∘ Q,((phase_continuous T).sub (phase_continuous U)).comp hQ,?_⟩
  intro w
  have hu : w=domainHomeo k (Q w)*unitExp (phase U (Q w)) := by
    rw [← phase_formula U]
    change w=domainHomeo m (reparam U ((reparam U).symm ((domainHomeo m).symm w)))
    rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
  change domainHomeo n (reparam T (Q w))=w*unitExp (phase T (Q w)-phase U (Q w))
  calc
    _ = domainHomeo k (Q w)*unitExp (phase T (Q w)) := phase_formula T _
    _ = (domainHomeo k (Q w)*unitExp (phase U (Q w)))*unitExp (phase T (Q w)-phase U (Q w)) := by
      rw [mul_assoc,← unitExp_add]
      congr 2
      ring
    _ = _ := congrArg (fun z : Circle => z*unitExp (phase T (Q w)-phase U (Q w))) hu.symm

#print axioms phase
#print axioms phase_continuous
#print axioms phase_formula
#print axioms paired_degree
end KnotGeometry.MarkedCircleOrientation
