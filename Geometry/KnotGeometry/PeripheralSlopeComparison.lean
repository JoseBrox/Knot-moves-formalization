import KnotGeometry.CommonCoreAngularDegrees

/-! The exact angular degree matrix of two nested tubes around the same
core, calculated using their intrinsic coefficients. The meridional
and longitudinal signs are independent until orientation compatibility
has been established. This is a homotopy-class calculation, not an
annulus or tubular-neighborhood uniqueness theorem. -/
noncomputable section
namespace KnotGeometry.PeripheralSlopeComparison
open Set FramedTubes FramingCoordinates CoreExteriorFraming IntrinsicFraming
open BoundaryDegree GlobalFraming IntrinsicLongitude NestedPeripheralComparison CommonCoreDegrees
open CommonCoreAngularDegrees
set_option maxHeartbeats 1500000

variable (L Q : FramedTubes Sphere3 Unit) (hcore : coreSet L=coreSet Q)
variable (r : ℝ) (hr : 0<r) (hr' : r<1)
variable (hfit : ∀ x : Torus,Q.tube () (CoreTubeFilling.coreMap r hr hr' x)∈L.removed)

abbrev T := transition L Q hcore r hr hr' hfit

/-- The actual angular transition has unit diagonal entries. The
remaining entry is exactly the difference of the two signed framings. -/
theorem degrees (f g : ℤ) (hf : HasCoefficient L f) (hg : HasCoefficient Q g) :
    ∃ a e : ℤ,(a=1 ∨ a= -1) ∧ (e=1 ∨ e= -1) ∧
      Nonempty (BoundaryCharacter (fun b => (T L Q hcore r hr hr' hfit b).1) a (a*g-e*f)) ∧
      Nonempty (BoundaryCharacter (fun b => (T L Q hcore r hr hr' hfit b).2) 0 e) := by
  obtain ⟨F,hF,⟨c⟩,k,hk,⟨d⟩⟩ := coefficient_comparison L Q hcore f g hf hg
  obtain ⟨e,he,⟨v⟩⟩ := longitude_degree L Q hcore r hr hr' hfit
  let P := T L Q hcore r hr hr' hfit
  have hP : Continuous P := transition_continuous L Q hcore r hr hr' hfit
  obtain ⟨a,b,⟨u⟩⟩ := boundary_character_exists (fun x => (P x).1) (continuous_fst.comp hP)
  obtain ⟨s,hs,h⟩ := compare_character L Q hcore r hr hr' hfit F hF
  let m := mulCharacter u (powerCharacter v f)
  have cm : BoundaryCharacter (fun x => F (boundaryMap L (P x))) a (b+e*f) := by
    have h' : ∀ x, F (boundaryMap L (P x))=((P x).1*((P x).2)^f)*unitExp (c.correction (P x)) := by
      intro x
      simpa only [Function.comp_apply,zpow_one] using c.formula (P x)
    have heq : a+0*f=a := by ring
    have mm : BoundaryCharacter (fun x => (P x).1*((P x).2)^f) a (b+e*f) := by
      simpa only [heq] using m
    exact phaseCharacter mm (c.correction ∘ P) (c.continuous_correction.comp hP) h'
  have cq : BoundaryCharacter (F ∘ sameComp L Q hcore ∘ boundaryMap Q) a (b+e*f) := phaseCharacter cm s hs h
  have h0 := (character_unique cq d).1
  have h1 := (character_unique cq d).2
  have hbe : b=k*g-e*f := by omega
  refine ⟨k,e,hk,he,?_,⟨v⟩⟩
  rw [← hbe,← h0]
  exact ⟨u⟩

/-- For coefficient zero the actual framed longitude has meridional
exponent zero in the other tube, regardless of either orientation sign. -/
theorem zero_slope (hf : HasCoefficient L 0) (hg : HasCoefficient Q 0) :
    ∃ a e : ℤ,(a=1 ∨ a= -1) ∧ (e=1 ∨ e= -1) ∧
      Nonempty (BoundaryCharacter (fun b => (T L Q hcore r hr hr' hfit b).1) a 0) ∧
      Nonempty (BoundaryCharacter (fun b => (T L Q hcore r hr hr' hfit b).2) 0 e) := by
  simpa only [mul_zero,sub_zero] using degrees L Q hcore r hr hr' hfit 0 0 hf hg

/-- The coefficient sign obstruction is explicit. If the two signs agree,
equal coefficients force zero meridional degree on the framed longitude. -/
theorem matching_longitude (n a e k : ℤ) (hf : HasCoefficient L n) (hg : HasCoefficient Q n)
    (u : BoundaryCharacter (fun b => (T L Q hcore r hr hr' hfit b).1) a k)
    (v : BoundaryCharacter (fun b => (T L Q hcore r hr hr' hfit b).2) 0 e)
    (hs : a=e) : k=0 := by
  obtain ⟨a',e',ha',he',⟨u'⟩,⟨v'⟩⟩ := degrees L Q hcore r hr hr' hfit n n hf hg
  have h1 := (character_unique u u').1
  have h2 := (character_unique u u').2
  have h3 := (character_unique v v').2
  rw [← h1,← h3,hs,sub_self] at h2
  exact h2

#print axioms degrees
#print axioms zero_slope
#print axioms matching_longitude
end KnotGeometry.PeripheralSlopeComparison
