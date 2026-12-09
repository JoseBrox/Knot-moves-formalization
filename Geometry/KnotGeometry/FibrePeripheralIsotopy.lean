import KnotGeometry.CirclePhaseIsotopy

/-! A triangular peripheral homeomorphism with zero longitude shear
 admits an actual isotopy to its diagonal sign map. No torus mapping
 class theorem is assumed. The construction interpolates genuine
 monotone lifts in every meridian fibre and on the longitude circle. -/
noncomputable section
namespace KnotGeometry.FibrePeripheralIsotopy
open GlobalFraming PeripheralBoundaryExtension CirclePhaseIsotopy PolarCollar
set_option maxHeartbeats 1500000

variable (F : Boundary ≃ₜ Boundary) (G : Circle ≃ₜ Circle)
variable (hG : ∀ b : Boundary,(F b).2=G b.2)
variable (a e : Bool) (p : Boundary → ℝ) (q : Circle → ℝ)
variable (hp : Continuous p) (hq : Continuous q)
variable (hF : ∀ b : Boundary,(F b).1=circleSign a b.1*unitExp (p b))
variable (hE : ∀ w : Circle,G w=circleSign e w*unitExp (q w))

include hG hF in
theorem fibre_injective (w : Circle) : Function.Injective (fun v : Circle => circleSign a v*unitExp (p (v,w))) := by
  intro u v h
  have he : F (u,w)=F (v,w) := Prod.ext (by rw [hF,hF]; exact h) (by rw [hG,hG])
  exact congrArg Prod.fst (F.injective he)

include hE in
theorem longitude_injective : Function.Injective (fun w : Circle => circleSign e w*unitExp (q w)) := by
  intro u v h
  apply G.injective
  rwa [hE,hE]

def move (t : I) (b : Boundary) : Boundary := (signedValue a (fun v => p (v,b.2)) t b.1,signedValue e q t b.2)

include hp hq in
theorem move_joint : Continuous (fun x : I × Boundary => move a e p q x.1 x.2) := by
  unfold move signedValue
  exact (((circleSign a).continuous.comp continuous_snd.fst).mul (unitExp_continuous.comp ((continuous_subtype_val.comp continuous_fst).mul (hp.comp continuous_snd)))).prodMk
    (((circleSign e).continuous.comp continuous_snd.snd).mul (unitExp_continuous.comp ((continuous_subtype_val.comp continuous_fst).mul (hq.comp continuous_snd.snd))))

include hG hp hq hF hE in
theorem move_bijective (t : I) : Function.Bijective (move a e p q t) := by
  have hEbij : Function.Bijective (signedValue e q t) := by
    let H := signed e q hq (longitude_injective G e q hE) t
    have h : (H : Circle → Circle)=signedValue e q t := funext (signed_value e q hq (longitude_injective G e q hE) t)
    rw [← h]
    exact H.bijective
  have hAbij (w : Circle) : Function.Bijective (signedValue a (fun v => p (v,w)) t) := by
    have hc : Continuous (fun v : Circle => p (v,w)) := hp.comp (continuous_id.prodMk continuous_const)
    have hi := fibre_injective F G hG a p hF w
    let H := signed a (fun v => p (v,w)) hc hi t
    have h : (H : Circle → Circle)=signedValue a (fun v => p (v,w)) t := funext (signed_value a (fun v => p (v,w)) hc hi t)
    rw [← h]
    exact H.bijective
  constructor
  · rintro ⟨u,v⟩ ⟨u',v'⟩ h
    have hv : v=v' := hEbij.1 (congrArg Prod.snd h)
    subst v'
    exact Prod.ext ((hAbij v).1 (congrArg Prod.fst h)) rfl
  · rintro ⟨u,v⟩
    obtain ⟨w,hw⟩ := hEbij.2 v
    obtain ⟨x,hx⟩ := (hAbij w).2 u
    exact ⟨(x,w),Prod.ext hx hw⟩

def motion (t : I) : Boundary ≃ₜ Boundary := by
  have hc : Continuous (move a e p q t) := (move_joint a e p q hp hq).comp (continuous_const.prodMk continuous_id)
  exact (Equiv.ofBijective _ (move_bijective F G hG a e p q hp hq hF hE t)).toHomeomorphOfContinuousClosed hc hc.isClosedMap

def isotopy : DiagonalIsotopy F where
  a := a
  e := e
  motion := motion F G hG a e p q hp hq hF hE
  joint := move_joint a e p q hp hq
  start := by intro b; change move a e p q ⟨0,by norm_num⟩ b=diagonal a e b; simp [move,signedValue,unitExp,diagonal,Prod.map]
  finish := by
    intro b
    change move a e p q ⟨1,by norm_num⟩ b=F b
    apply Prod.ext
    · simpa [move,signedValue] using (hF b).symm
    · simpa [move,signedValue,hG] using (hE b.2).symm

theorem sign_pow (a : Bool) (w : Circle) : circleSign a w=w^(if a then (-1:ℤ) else 1) := by
  cases a
  · simp [circleSign]
  · change SolidTorusExtension.conjugateCircle w=w^(-1:ℤ)
    rw [zpow_neg_one]
    apply Subtype.ext
    exact (Circle.coe_inv_eq_conj w).symm

include hG in
/-- The actual two-character data and the fibre-preserving homeomorphism
 suffice. In particular no shear is allowed in the meridional coordinate. -/
theorem from_character {k : ℤ} (hk : k=1 ∨ k= -1)
    (c : BoundaryCharacter (fun b => (F b).1) k 0) : Nonempty (DiagonalIsotopy F) := by
  obtain ⟨l,hl,b,hb,he⟩ := CommonCoreAngularDegrees.circle_homeo_degree G
  let a := decide (k= -1)
  let e := decide (l= -1)
  have ha : (if a then (-1:ℤ) else 1)=k := by rcases hk with h|h <;> simp [a,h]
  have he' : (if e then (-1:ℤ) else 1)=l := by rcases hl with h|h <;> simp [e,h]
  refine ⟨isotopy F G hG a e c.correction b c.continuous_correction hb ?_ ?_⟩
  · intro x
    rw [sign_pow,ha,c.formula,zpow_zero,mul_one]
  · intro w
    rw [sign_pow,he',he]

#print axioms move_bijective
#print axioms isotopy
#print axioms from_character
end KnotGeometry.FibrePeripheralIsotopy
