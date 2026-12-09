import KnotGeometry.NestedPeripheralComparison

/-! Independent normalized characters on the same core complement
have the same integer degree on every peripheral slope, up to one
common sign. The comparison is made through actual concentric tube
restrictions and radial homotopies, not by an assumed linking invariant. -/
noncomputable section
namespace KnotGeometry.CommonCoreDegrees
open Set FramedTubes FramingCoordinates CoreExteriorFraming IntrinsicFraming
open BoundaryDegree GlobalFraming IntrinsicLongitude NestedPeripheralComparison
open scoped Topology
set_option maxHeartbeats 1500000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

/-- Integer powers multiply both actual boundary degrees. -/
def powerCharacter {F : Boundary → Circle} {a b : ℤ}
    (c : BoundaryCharacter F a b) (k : ℤ) :
    BoundaryCharacter (fun x => F x ^ k) (a*k) (b*k) where
  correction := fun x => (k:ℝ)*c.correction x
  continuous_correction := continuous_const.mul c.continuous_correction
  formula := by
    intro x
    rw [c.formula,mul_zpow,mul_zpow,← zpow_mul,← zpow_mul,unitExp_zpow]

def phaseCharacter {F G : Boundary → Circle} {a b : ℤ}
    (c : BoundaryCharacter F a b) (p : Boundary → ℝ) (hp : Continuous p)
    (h : ∀ x,G x=F x*unitExp (p x)) : BoundaryCharacter G a b where
  correction := fun x => c.correction x+p x
  continuous_correction := c.continuous_correction.add hp
  formula := by intro x; rw [h,c.formula,unitExp_add,mul_assoc]

variable (L Q : FramedTubes Sphere3 Unit)

/-- The meridional exponent determines the longitudinal exponent of
any continuous character on a knot complement in the sphere. -/
theorem proportional (F G : Comp L → Circle) (hF : Continuous F) (hG : Continuous G)
    (k l n : ℤ) (c : BoundaryCharacter (F ∘ boundaryMap L) k l)
    (d : BoundaryCharacter (G ∘ boundaryMap L) 1 n) : l=k*n := by
  let P (x : Exterior L) := F (exteriorIn L x)*(G (exteriorIn L x))^(-k)
  have hp : Continuous P := (hF.comp (exteriorIn_continuous L)).mul
    ((hG.comp (exteriorIn_continuous L)).zpow (-k))
  have hc : BoundaryCharacter (P ∘ peripheral L) 0 (l-k*n) := by
    have h := mulCharacter c (powerCharacter d (-k))
    have he : l+n*(-k)=l-k*n := by ring
    simpa only [one_mul,add_neg_cancel,he] using h
  exact sub_eq_zero.mp (sphere_exterior_zero L (restoredHomeo L) P hp (l-k*n) hc)

variable (hcore : coreSet L=coreSet Q)

/-- A character of degree (0,0) on one tube also has degree (0,0) on
any independent peripheral tube about the same core. -/
theorem zero_transfer (F : Comp L → Circle) (hF : Continuous F)
    (c : BoundaryCharacter (F ∘ boundaryMap L) 0 0) :
    Nonempty (BoundaryCharacter (F ∘ sameComp L Q hcore ∘ boundaryMap Q) 0 0) := by
  obtain ⟨r,hr,hr',hfit⟩ := fit L Q hcore
  let T := transition L Q hcore r hr hr' hfit
  obtain ⟨a,ha,he⟩ := compare_character L Q hcore r hr hr' hfit F hF
  refine ⟨⟨fun x => c.correction (T x)+a x,
    (c.continuous_correction.comp (transition_continuous L Q hcore r hr hr' hfit)).add ha,?_⟩⟩
  intro x
  change F (sameComp L Q hcore (boundaryMap Q x))=x.1^(0:ℤ)*x.2^(0:ℤ)*unitExp (c.correction (T x)+a x)
  rw [he,show F (boundaryMap L (T x))=unitExp (c.correction (T x)) from by simpa only [Function.comp_apply,zpow_zero,one_mul] using c.formula (T x),unitExp_add,zpow_zero,zpow_zero,one_mul,one_mul]

/-- The two normalized meridional characters can differ in sign under
comparison of independently oriented tubes, but the sign multiplies
both peripheral exponents. In particular there is no nonunit scaling. -/
theorem normalized_comparison (F : Comp L → Circle) (G : Comp Q → Circle)
    (hF : Continuous F) (hG : Continuous G) (f g : ℤ)
    (c : BoundaryCharacter (F ∘ boundaryMap L) 1 f)
    (d : BoundaryCharacter (G ∘ boundaryMap Q) 1 g) :
    ∃ k : ℤ, (k=1 ∨ k= -1) ∧
      Nonempty (BoundaryCharacter (F ∘ sameComp L Q hcore ∘ boundaryMap Q) k (k*g)) := by
  let gOnL : Comp L → Circle := G ∘ sameComp Q L hcore.symm
  let fOnQ : Comp Q → Circle := F ∘ sameComp L Q hcore
  have hGL : Continuous gOnL := hG.comp (sameComp_continuous Q L hcore.symm)
  have hFQ : Continuous fOnQ := hF.comp (sameComp_continuous L Q hcore)
  obtain ⟨a,b,⟨u⟩⟩ := boundary_character_exists (gOnL ∘ boundaryMap L) (hGL.comp (boundaryMap_continuous L))
  obtain ⟨k,l,⟨v⟩⟩ := boundary_character_exists (fOnQ ∘ boundaryMap Q) (hFQ.comp (boundaryMap_continuous Q))
  have hb : b=a*f := proportional L gOnL F hGL hF a b f u c
  have hl : l=k*g := proportional Q fOnQ G hFQ hG k l g v d
  let P (x : Comp L) := gOnL x*(F x)^(-a)
  have hP : Continuous P := hGL.mul (hF.zpow (-a))
  have hc : BoundaryCharacter (P ∘ boundaryMap L) 0 0 := by
    have h := mulCharacter u (powerCharacter c (-a))
    have hzero : b+f*(-a)=0 := by rw [hb]; ring
    simpa only [one_mul,add_neg_cancel,hzero] using h
  obtain ⟨w⟩ := zero_transfer L Q hcore P hP hc
  have hd : BoundaryCharacter (P ∘ sameComp L Q hcore ∘ boundaryMap Q)
      (1+k*(-a)) (g+l*(-a)) := by
    exact mulCharacter d (powerCharacter v (-a))
  have hk := (character_unique hd w).1
  have hka : k*a=1 := by linarith
  refine ⟨k,?_,?_⟩
  · have hkunit : IsUnit k := isUnit_of_mul_eq_one _ _ hka
    simpa only [Int.isUnit_iff] using hkunit
  · rw [← hl]
    exact ⟨v⟩

/-- Apply the preceding result to actual intrinsic coefficients, with
no assumptions on the relative size or shape of the two tubes. -/
theorem coefficient_comparison (f g : ℤ) (hf : HasCoefficient L f) (hg : HasCoefficient Q g) :
    ∃ F : Comp L → Circle,Continuous F ∧ Nonempty (BoundaryCharacter (F ∘ boundaryMap L) 1 f) ∧
      ∃ k : ℤ,(k=1 ∨ k= -1) ∧
        Nonempty (BoundaryCharacter (F ∘ sameComp L Q hcore ∘ boundaryMap Q) k (k*g)) := by
  obtain ⟨F,hF,⟨c⟩⟩ := whole_character L f hf
  obtain ⟨G,hG,⟨d⟩⟩ := whole_character Q g hg
  obtain ⟨k,hk,h⟩ := normalized_comparison L Q hcore F G hF hG f g c d
  exact ⟨F,hF,⟨c⟩,k,hk,h⟩

#print axioms powerCharacter
#print axioms proportional
#print axioms zero_transfer
#print axioms normalized_comparison
#print axioms coefficient_comparison
end KnotGeometry.CommonCoreDegrees
